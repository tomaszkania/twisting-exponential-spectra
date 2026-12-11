/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import TwistingExp.Matrices
public import TwistingExp.Spheres
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Klaja–Ransford element on `S⁴` (Section 3)

On `S⁴` define `a, b ∈ C(S⁴, M₂(ℂ))` by (3.1)

`a = (1 + it)⁻¹ [z₀ 0; z₁ 0]`,  `b = (1 + it)⁻¹ [z̄₀ z̄₁; 0 0]`,

and put `c = I - 2ab`, `d = I - 2ba`.

**Proposition 3.1.** `c` is invertible but `c ∉ Inv₀(C(S⁴, M₂(ℂ)))`, whereas
`d = exp G ∈ Inv₀`, with `G = diag(iθ, 0)` and `θ = π - 4 arctan t`.

The proof of `c ∉ Inv₀` follows the paper: the normalised second column `f` of `c` is homotopic
to the suspended Hopf map `Eh` (the two are never antipodal), and a path from `1` to `c` in the
invertibles would give a null-homotopy of `f`. The only topological input is the hypothesis
`HopfSuspensionEssential`.
-/

@[expose] public section

noncomputable section

open Set Topology Complex Filter ComplexConjugate

namespace TwistingExp

set_option synthInstance.maxHeartbeats 200000

namespace KR

/-! ### The entries -/

theorem one_add_I_mul_ne_zero (t : ℝ) : (1 + I * t : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- `(1 + it)⁻¹`. -/
def w : C(S4, ℂ) :=
  ⟨fun p => (1 + I * (S4.t p : ℂ))⁻¹, (continuous_const.add (continuous_const.mul
    (continuous_ofReal.comp S4.continuous_t))).inv₀ fun _ => one_add_I_mul_ne_zero _⟩

/-- `z₀`. -/
def z0 : C(S4, ℂ) := ⟨S4.z0, S4.continuous_z0⟩
/-- `z₁`. -/
def z1 : C(S4, ℂ) := ⟨S4.z1, S4.continuous_z1⟩
/-- `z̄₀`. -/
def cz0 : C(S4, ℂ) := ⟨fun p => conj (S4.z0 p), continuous_conj.comp S4.continuous_z0⟩
/-- `z̄₁`. -/
def cz1 : C(S4, ℂ) := ⟨fun p => conj (S4.z1 p), continuous_conj.comp S4.continuous_z1⟩

/-- `θ = π - 4 arctan t`. -/
def θ : C(S4, ℂ) :=
  ⟨fun p => ((Real.pi - 4 * Real.arctan (S4.t p) : ℝ) : ℂ),
    continuous_ofReal.comp (continuous_const.sub (continuous_const.mul
      (Real.continuous_arctan.comp S4.continuous_t)))⟩

/-- `φ = e^{iθ}`. -/
def φ : C(S4, ℂ) := ⟨fun p => exp (I * θ p), by fun_prop⟩

/-- The matrix of entries of `a`. -/
def aE : Matrix (Fin 2) (Fin 2) C(S4, ℂ) := !![w * z0, 0; w * z1, 0]
/-- The matrix of entries of `b`. -/
def bE : Matrix (Fin 2) (Fin 2) C(S4, ℂ) := !![w * cz0, w * cz1; 0, 0]
/-- The matrix of entries of `c = I - 2ab`. -/
def cE : Matrix (Fin 2) (Fin 2) C(S4, ℂ) := 1 - (2 : ℂ) • (aE * bE)
/-- The matrix of entries of `d = I - 2ba`. -/
def dE : Matrix (Fin 2) (Fin 2) C(S4, ℂ) := 1 - (2 : ℂ) • (bE * aE)

/-- `a ∈ C(S⁴, M₂(ℂ))`. -/
def a : C(S4, Mat 2) := ofMat 2 aE
/-- `b ∈ C(S⁴, M₂(ℂ))`. -/
def b : C(S4, Mat 2) := ofMat 2 bE
/-- `c = I - 2ab`. -/
def c : C(S4, Mat 2) := ofMat 2 cE
/-- `d = I - 2ba`. -/
def d : C(S4, Mat 2) := ofMat 2 dE

theorem c_eq : c = 1 - (2 : ℂ) • (a * b) := by
  rw [c, cE, a, b, ofMat_sub, ofMat_one, ofMat_smul, ofMat_mul]
theorem d_eq : d = 1 - (2 : ℂ) • (b * a) := by
  rw [d, dE, a, b, ofMat_sub, ofMat_one, ofMat_smul, ofMat_mul]

/-! ### The scalar identity `1 - 2(1 - t²)/(1 + it)² = e^{i(π - 4 arctan t)}` -/

theorem exp_I_arctan (t : ℝ) :
    (1 + I * t : ℂ) = (Real.sqrt (1 + t ^ 2) : ℂ) * exp (Real.arctan t * I) := by
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  apply Complex.ext <;> simp <;> field_simp

theorem exp_neg_I_arctan (t : ℝ) :
    (1 - I * t : ℂ) = (Real.sqrt (1 + t ^ 2) : ℂ) * exp (-(Real.arctan t * I)) := by
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [← neg_mul, exp_mul_I, ← ofReal_neg, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
  apply Complex.ext <;> simp <;> field_simp

theorem key_identity (t : ℝ) :
    1 - 2 * ((1 - t ^ 2 : ℝ) : ℂ) * ((1 + I * t)⁻¹) ^ 2 =
      exp (I * ((Real.pi : ℂ) - 4 * (Real.arctan t : ℂ))) := by
  have h0 := one_add_I_mul_ne_zero t
  have hs : (Real.sqrt (1 + t ^ 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have step : 1 - 2 * ((1 - t ^ 2 : ℝ) : ℂ) * ((1 + I * t)⁻¹) ^ 2 =
      -((1 - I * t) ^ 2 / (1 + I * t) ^ 2) := by
    field_simp
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [step, exp_I_arctan, exp_neg_I_arctan]
  set e := exp (Real.arctan t * I)
  have he : e ≠ 0 := exp_ne_zero _
  have hinv : exp (-(Real.arctan t * I)) = e⁻¹ := exp_neg _
  rw [hinv]
  have hrhs : exp (I * ((Real.pi : ℂ) - 4 * (Real.arctan t : ℂ))) = -(e ^ 4)⁻¹ := by
    have : I * ((Real.pi : ℂ) - 4 * (Real.arctan t : ℂ)) =
        Real.pi * I + (-(4 * (Real.arctan t * I))) := by ring
    rw [this, exp_add, exp_pi_mul_I, exp_neg, ← exp_nat_mul]
    · push_cast; ring
  rw [hrhs]
  field_simp

/-! ### The entries of `c` and `d` -/

theorem w_sq_mul (p : S4) : w p * w p = ((1 + I * S4.t p)⁻¹) ^ 2 := by
  simp [w, sq]

theorem dE_eq : dE = !![φ, 0; 0, 1] := by
  ext i j p
  fin_cases i <;> fin_cases j <;> simp [dE, aE, bE, φ, θ, z0, z1, cz0, cz1]
  have hS := S4.eq p
  rw [← key_identity]
  have h1 : conj (S4.z0 p) * (S4.z0 p : ℂ) = (normSq (S4.z0 p) : ℂ) := by
    rw [mul_comm]; exact mul_conj _
  have h2 : conj (S4.z1 p) * (S4.z1 p : ℂ) = (normSq (S4.z1 p) : ℂ) := by
    rw [mul_comm]; exact mul_conj _
  have h3 : ((1 - S4.t p ^ 2 : ℝ) : ℂ) = (normSq (S4.z0 p) : ℂ) + (normSq (S4.z1 p) : ℂ) := by
    rw [← ofReal_add]; congr 1; linarith
  rw [show w p = (1 + I * S4.t p)⁻¹ from rfl]
  linear_combination (-2 * ((1 + I * S4.t p)⁻¹) ^ 2) * h1 +
    (-2 * ((1 + I * S4.t p)⁻¹) ^ 2) * h2 + (2 * ((1 + I * S4.t p)⁻¹) ^ 2) * h3

/-! ### `d ∈ Inv₀` -/

theorem isUnit_toMat_diag {e : ℂ} (he : e ≠ 0) : IsUnit (toMat 2 !![e, 0; 0, 1]) := by
  refine IsUnit.map (toMat 2) ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  simpa using he

/-- **Proposition 3.1**, second part: `d ∈ Inv₀(C(S⁴, M₂(ℂ)))`. -/
theorem d_mem : d ∈ Inv0 C(S4, Mat 2) := by
  rw [mem_inv0_continuousMap_iff]
  have hc : Continuous fun q : unitInterval × S4 => toMat 2 !![exp (q.1 * (I * θ q.2)), 0; 0, 1] := by
    refine (continuous_toMat 2).comp (continuous_matrix fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  refine ⟨⟨_, hc⟩, fun x => ?_, fun x => ?_, fun q => isUnit_toMat_diag (exp_ne_zero _)⟩
  · change toMat 2 !![exp (((0 : unitInterval) : ℝ) * (I * θ x)), 0; 0, 1] = 1
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
    simp only [ofReal_zero, zero_mul, exp_zero]
    rw [← Matrix.one_fin_two]; exact map_one (toMat 2)
  · change toMat 2 !![exp (((1 : unitInterval) : ℝ) * (I * θ x)), 0; 0, 1] = d x
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]
    simp only [ofReal_one, one_mul]
    rw [d, dE_eq, ofMat_apply]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [φ]

theorem isUnit_c : IsUnit c := by
  have hd := Inv0.isUnit d_mem
  rw [ContinuousMap.isUnit_iff_forall_isUnit] at hd ⊢
  intro p
  set A := aE.map (evalAt p)
  set B := bE.map (evalAt p)
  have hc : c p = toMat 2 (1 - A * ((2 : ℂ) • B)) := by
    rw [c, ofMat_apply, cE, Matrix.map_sub, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_smul (⇑(evalAt p)) (2 : ℂ) (fun _ => rfl), Matrix.map_mul, mul_smul_comm]
    exact fun _ _ => map_sub _ _ _
  have hd' : d p = toMat 2 (1 - ((2 : ℂ) • B) * A) := by
    rw [d, ofMat_apply, dE, Matrix.map_sub, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_smul (⇑(evalAt p)) (2 : ℂ) (fun _ => rfl), Matrix.map_mul, smul_mul_assoc]
    exact fun _ _ => map_sub _ _ _
  have h := hd p
  rw [hd'] at h
  rw [hc]
  exact (isUnit_one_sub_mul_swap (isUnit_of_isUnit_toMat h)).map (toMat 2)

/-! ### The normalised second column `f` of `c` -/

/-- The second column of a `2 × 2` matrix, as a vector in `ℂ²`. -/
def col (T : Mat 2) : ℂ × ℂ := (T (Pi.single 1 1) 0, T (Pi.single 1 1) 1)

theorem continuous_col : Continuous col := by
  have h : Continuous fun T : Mat 2 => T (Pi.single 1 1) :=
    (ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) (Pi.single 1 1)).continuous
  exact ((continuous_apply 0).comp h).prodMk ((continuous_apply 1).comp h)

theorem col_ne_zero {T : Mat 2} (h : IsUnit T) : col T ≠ 0 := by
  obtain ⟨u, rfl⟩ := h
  intro h0
  have hv : (u : Mat 2) (Pi.single 1 1) = 0 := by
    ext i; fin_cases i
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.snd h0
  have h1 := congrArg (fun T : Mat 2 => T (Pi.single 1 1)) u.inv_mul
  change (↑u⁻¹ : Mat 2) ((u : Mat 2) (Pi.single 1 1)) = (1 : Mat 2) (Pi.single 1 1) at h1
  rw [hv, map_zero] at h1
  have := congrFun h1 1
  simp at this

theorem col_one : col 1 = (0, 1) := by simp [col]

/-- The second column `pc` of `c`. -/
def pc : C(S4, ℂ × ℂ) := ⟨fun p => col (c p), continuous_col.comp c.continuous⟩

theorem pc_ne_zero (p : S4) : pc p ≠ 0 :=
  col_ne_zero ((ContinuousMap.isUnit_iff_forall_isUnit c).1 isUnit_c p)

/-- `f = pc / ‖pc‖ : S⁴ → S³`. -/
def f : C(S4, S3) := normaliseMap pc pc_ne_zero

/-- Formula (3.5) for the second column of `c`. -/
theorem pc_apply (p : S4) : pc p = (-2 * (w p * S4.z0 p * (w p * conj (S4.z1 p))),
    1 - 2 * (w p * S4.z1 p * (w p * conj (S4.z1 p)))) := by
  simp [pc, col, c, cE, aE, bE, z0, z1, cz1]

theorem normSq_one_add_I_mul (t : ℝ) : normSq (1 + I * t) = 1 + t ^ 2 := by
  simp [normSq_apply]; ring

theorem inv_re' (t : ℝ) : ((1 + I * t)⁻¹ : ℂ).re = 1 / (1 + t ^ 2) := by
  rw [inv_re, normSq_one_add_I_mul]; simp

theorem inv_im' (t : ℝ) : ((1 + I * t)⁻¹ : ℂ).im = -t / (1 + t ^ 2) := by
  rw [inv_im, normSq_one_add_I_mul]; simp

theorem im_inv_sq (t : ℝ) :
    ((1 + I * t)⁻¹ * (1 + I * t)⁻¹ : ℂ).im = -2 * t / (1 + t ^ 2) ^ 2 := by
  rw [mul_im, inv_re', inv_im']
  have : (0 : ℝ) < 1 + t ^ 2 := by positivity
  field_simp
  ring

theorem pc_snd (p : S4) : (pc p).2 =
    1 - ((2 * normSq (S4.z1 p) : ℝ) : ℂ) * ((1 + I * S4.t p)⁻¹ * (1 + I * S4.t p)⁻¹) := by
  rw [pc_apply]
  have hz : S4.z1 p * conj (S4.z1 p) = (normSq (S4.z1 p) : ℂ) := mul_conj _
  have hw : w p = (1 + I * S4.t p)⁻¹ := rfl
  simp only
  rw [hw]
  push_cast
  rw [← hz]
  ring

theorem pc_snd_im (p : S4) :
    (pc p).2.im = 4 * S4.t p * normSq (S4.z1 p) / (1 + S4.t p ^ 2) ^ 2 := by
  rw [pc_snd, sub_im, one_im, im_ofReal_mul, im_inv_sq]
  ring

/-- **(3.6)**: `Im f₂` has the sign of `t`. -/
theorem t_mul_im_f_nonneg (p : S4) : 0 ≤ S4.t p * (f p : ℂ × ℂ).2.im := by
  change 0 ≤ S4.t p * (normalise (pc p)).2.im
  rw [im_normalise_snd, pc_snd_im]
  have h : S4.t p * ((nrm2 (pc p))⁻¹ * (4 * S4.t p * normSq (S4.z1 p) / (1 + S4.t p ^ 2) ^ 2)) =
      (nrm2 (pc p))⁻¹ * (4 * S4.t p ^ 2 * normSq (S4.z1 p) / (1 + S4.t p ^ 2) ^ 2) := by ring
  rw [h]
  have := Real.sqrt_nonneg (normSq (pc p).1 + normSq (pc p).2)
  have := normSq_nonneg (S4.z1 p)
  unfold nrm2
  positivity

/-- `Im (Eh p)₂ = t`. -/
theorem im_Eh_snd (p : S4) : (Eh p : ℂ × ℂ).2.im = S4.t p := by
  rw [Eh_apply]
  simp [EhFun, EhSnd, S4.t]

/-- **(3.7)**: on the equator `t = 0`, `f = Eh`. -/
theorem f_eq_Eh_of_t_eq_zero {p : S4} (ht : S4.t p = 0) : (f p : ℂ × ℂ) = Eh p := by
  have hS := S4.eq p
  rw [ht] at hS
  have hn : normSq (S4.z0 p) + normSq (S4.z1 p) = 1 := by linarith
  have hw : w p = 1 := by simp [w, ht]
  have hpc : pc p = (-2 * (S4.z0 p * conj (S4.z1 p)), 1 - 2 * (normSq (S4.z1 p) : ℂ)) := by
    rw [pc_apply, hw]
    ext <;> simp [mul_conj]
  have hmem : pc p ∈ S3 := by
    change normSq (pc p).1 + normSq (pc p).2 = 1
    rw [hpc]
    simp only
    rw [show (1 : ℂ) - 2 * (normSq (S4.z1 p) : ℂ) = ((1 - 2 * normSq (S4.z1 p) : ℝ) : ℂ) by
      push_cast; ring, normSq_ofReal, normSq_mul, normSq_mul, normSq_neg, normSq_conj]
    rw [show normSq (2 : ℂ) = 4 by norm_num [normSq_apply]]
    have : normSq (S4.z0 p) = 1 - normSq (S4.z1 p) := by linarith
    rw [this]; ring
  have hr : nrm2 (S4.z0 p, S4.z1 p) = 1 := by
    rw [nrm2]; simp only; rw [hn, Real.sqrt_one]
  change normalise (pc p) = EhFun p
  rw [normalise_of_mem hmem, hpc]
  simp only [EhFun, EhFst, EhSnd]
  change _ = (-2 * (S4.z0 p * conj (S4.z1 p)) / (nrm2 (S4.z0 p, S4.z1 p) : ℂ),
    ((normSq (S4.z0 p) - normSq (S4.z1 p) : ℝ) : ℂ) / (nrm2 (S4.z0 p, S4.z1 p) : ℂ) +
      (S4.t p : ℂ) * I)
  rw [hr, ht]
  refine Prod.ext (by simp) ?_
  simp only [ofReal_one, div_one, ofReal_zero, zero_mul, add_zero]
  have : normSq (S4.z0 p) = 1 - normSq (S4.z1 p) := by linarith
  rw [this]; push_cast; ring

/-- `f` and `Eh` are never antipodal, so `(1 - s) f + s Eh ≠ 0`. -/
theorem homotopy_ne_zero (s : unitInterval) (p : S4) :
    ((1 - s : ℝ) : ℂ) • (f p : ℂ × ℂ) + ((s : ℝ) : ℂ) • (Eh p : ℂ × ℂ) ≠ 0 := by
  intro h0
  have him := congrArg (fun v : ℂ × ℂ => v.2.im) h0
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_im, im_ofReal_mul, Prod.snd_zero,
    zero_im, im_Eh_snd] at him
  have h1 := t_mul_im_f_nonneg p
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have key : (1 - (s : ℝ)) * (S4.t p * (f p : ℂ × ℂ).2.im) + s * S4.t p ^ 2 = 0 := by
    have := congrArg (fun x => S4.t p * x) him
    simp only [mul_zero] at this
    linear_combination this
  have ha : 0 ≤ (1 - (s : ℝ)) * (S4.t p * (f p : ℂ × ℂ).2.im) :=
    mul_nonneg (by linarith) h1
  have hb : 0 ≤ (s : ℝ) * S4.t p ^ 2 := by positivity
  have hst : (s : ℝ) * S4.t p ^ 2 = 0 := by linarith
  have hfne := ne_zero_of_mem_S3 (f p).2
  rcases mul_eq_zero.1 hst with hs | ht
  · apply hfne
    rw [hs] at h0
    simpa using h0
  · have ht' : S4.t p = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 ht
    rw [← f_eq_Eh_of_t_eq_zero ht', ← add_smul] at h0
    apply hfne
    simpa using h0

/-- The map `(s, p) ↦ (1 - s) f(p) + s Eh(p)`. -/
def segMap : C(unitInterval × S4, ℂ × ℂ) where
  toFun q := ((1 - q.1 : ℝ) : ℂ) • (f q.2 : ℂ × ℂ) + ((q.1 : ℝ) : ℂ) • (Eh q.2 : ℂ × ℂ)
  continuous_toFun := by
    have hf : Continuous fun q : unitInterval × S4 => (f q.2 : ℂ × ℂ) :=
      continuous_subtype_val.comp (f.continuous.comp continuous_snd)
    have he : Continuous fun q : unitInterval × S4 => (Eh q.2 : ℂ × ℂ) :=
      continuous_subtype_val.comp (Eh.continuous.comp continuous_snd)
    have hs : Continuous fun q : unitInterval × S4 => ((q.1 : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have hs1 : Continuous fun q : unitInterval × S4 => ((1 - (q.1 : ℝ) : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    exact (hs1.smul hf).add (hs.smul he)

/-- **`f ≃ Eh`.** -/
def homotopyFEh : ContinuousMap.Homotopy f Eh where
  toContinuousMap := normaliseMap segMap fun q => homotopy_ne_zero q.1 q.2
  map_zero_left p := by
    apply Subtype.ext
    change normalise (((1 - 0 : ℝ) : ℂ) • (f p : ℂ × ℂ) + ((0 : ℝ) : ℂ) • (Eh p : ℂ × ℂ)) = _
    simp only [sub_zero, ofReal_one, one_smul, ofReal_zero, zero_smul, add_zero]
    exact normalise_of_mem (f p).2
  map_one_left p := by
    apply Subtype.ext
    change normalise (((1 - 1 : ℝ) : ℂ) • (f p : ℂ × ℂ) + ((1 : ℝ) : ℂ) • (Eh p : ℂ × ℂ)) = _
    simp only [sub_self, ofReal_zero, zero_smul, ofReal_one, one_smul, zero_add]
    exact normalise_of_mem (Eh p).2

/-- **Proposition 3.1**, first part: `c ∉ Inv₀(C(S⁴, M₂(ℂ)))`. -/
theorem c_not_mem (hH : HopfSuspensionEssential) : c ∉ Inv0 C(S4, Mat 2) := by
  intro hc
  obtain ⟨H, h0, h1, hU⟩ := (mem_inv0_continuousMap_iff c).1 hc
  let g : C(unitInterval × S4, ℂ × ℂ) := ⟨fun q => col (H q), continuous_col.comp H.continuous⟩
  have hg : ∀ q, g q ≠ 0 := fun q => col_ne_zero (hU q)
  have hmem01 : ((0 : ℂ), (1 : ℂ)) ∈ S3 := by
    change normSq 0 + normSq 1 = 1; simp
  let G : ContinuousMap.Homotopy (ContinuousMap.const S4 (⟨(0, 1), hmem01⟩ : S3)) f :=
    { toContinuousMap := normaliseMap g hg
      map_zero_left := fun p => by
        apply Subtype.ext
        change normalise (col (H (0, p))) = (0, 1)
        rw [h0, col_one]
        exact normalise_of_mem hmem01
      map_one_left := fun p => by
        apply Subtype.ext
        change normalise (col (H (1, p))) = normalise (pc p)
        rw [h1]
        rfl }
  apply hH
  have h1 : ContinuousMap.Homotopic f Eh := ⟨homotopyFEh⟩
  have h2 : ContinuousMap.Homotopic (ContinuousMap.const S4 (⟨(0, 1), hmem01⟩ : S3)) f := ⟨G⟩
  exact ⟨_, h1.symm.trans h2.symm⟩

/-- **Proposition 3.1.** `c` is invertible, `c ∉ Inv₀`, and `d ∈ Inv₀`. -/
theorem prop_3_1 (hH : HopfSuspensionEssential) :
    IsUnit c ∧ c ∉ Inv0 C(S4, Mat 2) ∧ d ∈ Inv0 C(S4, Mat 2) :=
  ⟨isUnit_c, c_not_mem hH, d_mem⟩

end KR



end TwistingExp
