/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The spheres `S⁴`, `S³` and the suspended Hopf map

We use the models

* `S⁴ = {(z₀, z₁, t) ∈ ℂ² × ℝ : |z₀|² + |z₁|² + t² = 1}`,
* `S³ = {(w₀, w₁) ∈ ℂ² : |w₀|² + |w₁|² = 1}`,

and the suspension of the Hopf map (3.8),

`Eh(z₀, z₁, t) = (-2 z₀ z̄₁ / r, (|z₀|² - |z₁|²) / r + it)`, `r = (|z₀|² + |z₁|²)^{1/2}`,

extended continuously by `Eh(0, 0, ±1) = (0, ±i)`.

**Hypothesis.** `HopfSuspensionEssential` says that `Eh` is not null-homotopic. This is the
classical fact that the suspension of the Hopf map represents the non-zero element of
`π₄(S³) ≅ ℤ/2` (Hopf; Freudenthal's suspension theorem).
-/

@[expose] public section

noncomputable section

open Set Topology Complex Filter ComplexConjugate

namespace TwistingExp

/-- The model of `S⁴` in `ℂ × ℂ × ℝ`. -/
def S4 : Set (ℂ × ℂ × ℝ) := {p | normSq p.1 + normSq p.2.1 + p.2.2 ^ 2 = 1}

/-- The model of `S³` in `ℂ × ℂ`. -/
def S3 : Set (ℂ × ℂ) := {w | normSq w.1 + normSq w.2 = 1}

theorem norm_le_one_of_normSq_le {z : ℂ} (h : normSq z ≤ 1) : ‖z‖ ≤ 1 := by
  rw [normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg z]

instance : CompactSpace S4 := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact isClosed_eq (((continuous_normSq.comp continuous_fst).add
      (continuous_normSq.comp (continuous_fst.comp continuous_snd))).add
      ((continuous_snd.comp continuous_snd).pow 2)) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ × ℝ)) (r := 1)).subset fun p hp => ?_
    have hp : normSq p.1 + normSq p.2.1 + p.2.2 ^ 2 = 1 := hp
    have h1 := normSq_nonneg p.1
    have h2 := normSq_nonneg p.2.1
    have h3 := sq_nonneg p.2.2
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    refine max_le (norm_le_one_of_normSq_le (by linarith)) (max_le
      (norm_le_one_of_normSq_le (by linarith)) ?_)
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]; linarith

/-! ### Coordinates on `S⁴` -/

/-- The coordinate `z₀`. -/
def S4.z0 (p : S4) : ℂ := p.1.1
/-- The coordinate `z₁`. -/
def S4.z1 (p : S4) : ℂ := p.1.2.1
/-- The coordinate `t`. -/
def S4.t (p : S4) : ℝ := p.1.2.2

theorem S4.eq (p : S4) : normSq (S4.z0 p) + normSq (S4.z1 p) + S4.t p ^ 2 = 1 := p.2

theorem S4.continuous_z0 : Continuous S4.z0 := continuous_fst.comp continuous_subtype_val
theorem S4.continuous_z1 : Continuous S4.z1 :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
theorem S4.continuous_t : Continuous S4.t :=
  continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

/-! ### Normalisation into `S³` -/

/-- `‖w‖ = (|w₀|² + |w₁|²)^{1/2}`. -/
def nrm2 (w : ℂ × ℂ) : ℝ := Real.sqrt (normSq w.1 + normSq w.2)

theorem continuous_nrm2 : Continuous nrm2 :=
  Real.continuous_sqrt.comp ((continuous_normSq.comp continuous_fst).add
    (continuous_normSq.comp continuous_snd))

theorem nrm2_pos {w : ℂ × ℂ} (hw : w ≠ 0) : 0 < nrm2 w := by
  refine Real.sqrt_pos.2 ?_
  by_contra h
  push Not at h
  have h1 : normSq w.1 = 0 := le_antisymm (by linarith [normSq_nonneg w.2]) (normSq_nonneg _)
  have h2 : normSq w.2 = 0 := le_antisymm (by linarith [normSq_nonneg w.1]) (normSq_nonneg _)
  exact hw (Prod.ext (normSq_eq_zero.1 h1) (normSq_eq_zero.1 h2))

theorem nrm2_sq (w : ℂ × ℂ) : nrm2 w ^ 2 = normSq w.1 + normSq w.2 :=
  Real.sq_sqrt (add_nonneg (normSq_nonneg _) (normSq_nonneg _))

/-- `w / ‖w‖`. -/
def normalise (w : ℂ × ℂ) : ℂ × ℂ := ((nrm2 w : ℂ)⁻¹) • w

theorem normalise_mem {w : ℂ × ℂ} (hw : w ≠ 0) : normalise w ∈ S3 := by
  have hpos := nrm2_pos hw
  have hsq := nrm2_sq w
  change normSq ((nrm2 w : ℂ)⁻¹ * w.1) + normSq ((nrm2 w : ℂ)⁻¹ * w.2) = 1
  rw [normSq_mul, normSq_mul, ← mul_add, ← hsq, normSq_inv, normSq_ofReal]
  field_simp

theorem normalise_of_mem {w : ℂ × ℂ} (hw : w ∈ S3) : normalise w = w := by
  have : nrm2 w = 1 := by rw [nrm2, show normSq w.1 + normSq w.2 = 1 from hw, Real.sqrt_one]
  simp [normalise, this]

theorem im_normalise_snd (w : ℂ × ℂ) : (normalise w).2.im = (nrm2 w)⁻¹ * w.2.im := by
  simp [normalise, ← ofReal_inv]

/-- A nowhere-vanishing map into `ℂ²`, normalised, as a map into `S³`. -/
def normaliseMap {X : Type*} [TopologicalSpace X] (g : C(X, ℂ × ℂ)) (hg : ∀ x, g x ≠ 0) :
    C(X, S3) where
  toFun x := ⟨normalise (g x), normalise_mem (hg x)⟩
  continuous_toFun := by
    have hc : Continuous fun x => ((nrm2 (g x) : ℂ))⁻¹ :=
      (continuous_ofReal.comp (continuous_nrm2.comp g.continuous)).inv₀ fun x =>
        ofReal_ne_zero.2 (nrm2_pos (hg x)).ne'
    exact (hc.smul g.continuous).subtype_mk _

@[simp] theorem normaliseMap_apply {X : Type*} [TopologicalSpace X] (g : C(X, ℂ × ℂ))
    (hg : ∀ x, g x ≠ 0) (x : X) : (normaliseMap g hg x : ℂ × ℂ) = normalise (g x) := rfl

theorem ne_zero_of_mem_S3 {w : ℂ × ℂ} (hw : w ∈ S3) : w ≠ 0 := by
  rintro rfl
  have : normSq (0 : ℂ) + normSq (0 : ℂ) = 1 := hw
  simp at this

/-! ### The suspension of the Hopf map -/

/-- `q(z) / r(z)` with `r(z) = (|z₀|² + |z₁|²)^{1/2}`, continuous when `|q| ≤ C r²`. -/
theorem continuous_div_nrm2 {q : ℂ × ℂ → ℂ} (hq : Continuous q) {C : ℝ}
    (hb : ∀ z, ‖q z‖ ≤ C * nrm2 z ^ 2) : Continuous fun z => q z / (nrm2 z : ℂ) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : nrm2 z = 0
  · have hq0 : ∀ w, nrm2 w = 0 → q w = 0 := fun w hw => by
      have := hb w; rw [hw] at this; simpa using this
    rw [ContinuousAt, hz, ofReal_zero, div_zero]
    have hlim : Tendsto (fun w => |C| * nrm2 w) (𝓝 z) (𝓝 0) := by
      have := ((continuous_nrm2.tendsto z).const_mul |C|)
      rwa [hz, mul_zero] at this
    refine squeeze_zero_norm (fun w => ?_) hlim
    by_cases hw : nrm2 w = 0
    · rw [hw, ofReal_zero, div_zero, norm_zero]; positivity
    · have hpos : 0 < nrm2 w := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw)
      rw [norm_div, norm_real, Real.norm_of_nonneg hpos.le, div_le_iff₀ hpos]
      calc ‖q w‖ ≤ C * nrm2 w ^ 2 := hb w
        _ ≤ |C| * nrm2 w ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ = |C| * nrm2 w * nrm2 w := by ring
  · exact hq.continuousAt.div (continuous_ofReal.comp continuous_nrm2).continuousAt
      (ofReal_ne_zero.2 hz)

theorem norm_mul_conj_le (z w : ℂ) : ‖z * conj w‖ ≤ 1 * nrm2 (z, w) ^ 2 := by
  rw [nrm2_sq, one_mul, norm_mul, norm_conj]
  have h1 := normSq_eq_norm_sq z
  have h2 := normSq_eq_norm_sq w
  simp only
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

theorem norm_normSq_sub_le (z w : ℂ) :
    ‖((normSq z - normSq w : ℝ) : ℂ)‖ ≤ 1 * nrm2 (z, w) ^ 2 := by
  rw [nrm2_sq, one_mul, norm_real, Real.norm_eq_abs, abs_le]
  have := normSq_nonneg z; have := normSq_nonneg w
  simp only
  constructor <;> linarith

/-- The first coordinate `-2 z₀ z̄₁ / r` of `Eh`. -/
def EhFst (z : ℂ × ℂ) : ℂ := -2 * (z.1 * conj z.2) / (nrm2 z : ℂ)

/-- The second coordinate `(|z₀|² - |z₁|²) / r` of `Eh`, without the `it` term. -/
def EhSnd (z : ℂ × ℂ) : ℂ := ((normSq z.1 - normSq z.2 : ℝ) : ℂ) / (nrm2 z : ℂ)

theorem continuous_EhFst : Continuous EhFst := by
  have := continuous_div_nrm2 (q := fun z : ℂ × ℂ => -2 * (z.1 * conj z.2))
    (by fun_prop) (C := 2) fun z => by
      rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by simp]
      have := norm_mul_conj_le z.1 z.2
      simp only [one_mul] at this
      nlinarith [norm_nonneg (z.1 * conj z.2)]
  exact this

theorem continuous_EhSnd : Continuous EhSnd :=
  continuous_div_nrm2 (by fun_prop) fun z => norm_normSq_sub_le z.1 z.2

/-- The suspended Hopf map on `ℂ² × ℝ`. -/
def EhFun (p : ℂ × ℂ × ℝ) : ℂ × ℂ :=
  (EhFst (p.1, p.2.1), EhSnd (p.1, p.2.1) + (p.2.2 : ℂ) * I)

theorem EhFun_mem {p : ℂ × ℂ × ℝ} (hp : p ∈ S4) : EhFun p ∈ S3 := by
  have hp : normSq p.1 + normSq p.2.1 + p.2.2 ^ 2 = 1 := hp
  set r := nrm2 (p.1, p.2.1)
  have hr2 : r ^ 2 = normSq p.1 + normSq p.2.1 := nrm2_sq _
  change normSq (EhFst (p.1, p.2.1)) + normSq (EhSnd (p.1, p.2.1) + (p.2.2 : ℂ) * I) = 1
  by_cases hr : r = 0
  · have h0 : normSq p.1 + normSq p.2.1 = 0 := by rw [← hr2, hr]; ring
    simp only [EhFst, EhSnd]
    rw [show nrm2 (p.1, p.2.1) = r from rfl, hr, ofReal_zero, div_zero, div_zero, zero_add,
      map_zero, zero_add, normSq_mul, normSq_ofReal, normSq_I, mul_one]
    nlinarith
  · have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
    simp only [EhFst, EhSnd]
    rw [show nrm2 (p.1, p.2.1) = r from rfl, ← ofReal_div, normSq_div, normSq_mul, normSq_mul,
      normSq_conj, normSq_ofReal]
    rw [normSq_add_mul_I]
    simp only [normSq_neg, show normSq 2 = 4 by norm_num [normSq_apply]]
    field_simp
    nlinarith [hr2]

/-- **The suspension `Eh : S⁴ → S³` of the Hopf map**, formula (3.8). -/
def Eh : C(S4, S3) where
  toFun p := ⟨EhFun p, EhFun_mem p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · exact continuous_EhFst.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
    · exact (continuous_EhSnd.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).add
        ((continuous_ofReal.comp (continuous_snd.comp (continuous_snd.comp
          continuous_subtype_val))).mul continuous_const)

theorem Eh_apply (p : S4) : (Eh p : ℂ × ℂ) = EhFun p := rfl

/-- **[Hopf; Freudenthal]** The suspension of the Hopf map is essential: it represents the
non-zero element of `π₄(S³) ≅ ℤ/2`. -/
def HopfSuspensionEssential : Prop := ¬ Eh.Nullhomotopic

end TwistingExp
