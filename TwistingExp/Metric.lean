/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import TwistingExp.Motakis
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Motakis' metric and prescribed Lipschitz families (Theorem 4.1)

Motakis' construction starts from a countable, uniformly dense, `ℚ_ℂ`-linear subspace
`A ⊆ C(K)` (`ℚ_ℂ = ℚ + iℚ`), condition (M), and an enumeration `(φᵢ)` of its unit ball, and
replaces the metric of `K` by (4.3)

`ρ(x, y) = ∑ₙ 2⁻ⁿ max {|g(x) - g(y)| : g ∈ Uₙ}`,
`Uₙ = {ϑᵏ φ_{i₁} ⋯ φ_{iₖ} : k ≥ 1, 0 ≤ ϑ ≤ n/(n+1), 1 ≤ i₁, …, iₖ ≤ n}`  (4.2).

**Hypothesis.** `MotakisTheorem K` says that every such choice yields a Motakis realisation over
`(K, ρ)` [Motakis, J. Amer. Math. Soc. 37 (2024)].

**Theorem 4.1 (prescribed-family form).** For every countable `P ⊆ C(K)` the data can be
chosen so that every member of `P` is `ρ`-Lipschitz: take `A = span_{ℚ_ℂ}(D ∪ P ∪ {1})` with
`D` countable dense. This is the paper's addition to Motakis' construction, and it is proved here
(`theorem_4_1`). Below `φ` is indexed from `0` and `Uₙ` uses `φ₀, …, φ_{n-1}`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Complex

namespace TwistingExp

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Condition (M): closed under `αf + βg` with `α, β ∈ ℚ + iℚ`. -/
def IsQiLinear (A : Set C(K, ℂ)) : Prop :=
  ∀ f ∈ A, ∀ g ∈ A, ∀ p q r s : ℚ,
    ((p : ℂ) + (q : ℂ) * I) • f + ((r : ℂ) + (s : ℂ) * I) • g ∈ A

/-- The sets `Uₙ` of (4.2). -/
def Uset (φ : ℕ → C(K, ℂ)) (n : ℕ) : Set C(K, ℂ) :=
  {g | ∃ (k : ℕ) (ϑ : ℝ) (i : Fin (k + 1) → ℕ), 0 ≤ ϑ ∧ ϑ ≤ n / (n + 1) ∧ (∀ j, i j < n) ∧
    g = ((ϑ ^ (k + 1) : ℝ) : ℂ) • ∏ j, φ (i j)}

/-- `max {|g(x) - g(y)| : g ∈ Uₙ}`. -/
def osc (φ : ℕ → C(K, ℂ)) (n : ℕ) (x y : K) : ℝ := sSup ((fun g => ‖g x - g y‖) '' Uset φ n)

/-- **Motakis' metric** (4.3). -/
def motakisRho (φ : ℕ → C(K, ℂ)) (x y : K) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * osc φ (n + 1) x y

/-- **[Motakis]** Motakis' theorem, for the auxiliary data in condition (M). -/
def MotakisTheorem (K : Type) [TopologicalSpace K] [CompactSpace K] : Prop :=
  ∀ (A : Set C(K, ℂ)), A.Countable → Dense A → IsQiLinear A →
    ∀ φ : ℕ → C(K, ℂ), range φ = {f ∈ A | ‖f‖ ≤ 1} →
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
        Nonempty (MotakisRealisation K (motakisRho φ) X)

/-! ### The Lipschitz estimate -/

section Estimate

variable {φ : ℕ → C(K, ℂ)} (hφ : ∀ i, ‖φ i‖ ≤ 1)
include hφ

theorem norm_le_one_of_mem_Uset {n : ℕ} {g : C(K, ℂ)} (hg : g ∈ Uset φ n) : ‖g‖ ≤ 1 := by
  obtain ⟨k, ϑ, i, h0, h1, -, rfl⟩ := hg
  have hϑ : ϑ ≤ 1 := h1.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
  have hp : ‖∏ j, φ (i j)‖ ≤ 1 := by
    refine (Finset.norm_prod_le' _ Finset.univ_nonempty _).trans ?_
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hφ _
  calc ϑ ^ (k + 1) * ‖∏ j, φ (i j)‖ ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ h0 hϑ) hp (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem bddAbove_osc (n : ℕ) (x y : K) :
    BddAbove ((fun g => ‖g x - g y‖) '' Uset φ n) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have h := norm_le_one_of_mem_Uset hφ hg
  calc ‖g x - g y‖ ≤ ‖g x‖ + ‖g y‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add ((g.norm_coe_le_norm x).trans h) ((g.norm_coe_le_norm y).trans h)
    _ = 2 := by norm_num

omit hφ [CompactSpace K] in
theorem osc_nonneg (n : ℕ) (x y : K) : 0 ≤ osc φ n x y :=
  Real.sSup_nonneg (by rintro _ ⟨g, -, rfl⟩; exact norm_nonneg _)

theorem osc_le_two (n : ℕ) (x y : K) : osc φ n x y ≤ 2 := by
  by_cases hne : (Uset φ n).Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    have h := norm_le_one_of_mem_Uset hφ hg
    calc ‖g x - g y‖ ≤ ‖g x‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add ((g.norm_coe_le_norm x).trans h) ((g.norm_coe_le_norm y).trans h)
      _ = 2 := by norm_num
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [osc, hne]

theorem summable_rho (x y : K) :
    Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * osc φ (n + 1) x y := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (osc_nonneg _ x y))
    (fun n => mul_le_mul_of_nonneg_left (osc_le_two hφ _ x y) (by positivity)) ?_
  exact (summable_geometric_two.comp_injective (add_left_injective 1)).mul_right 2 |>.congr
    fun n => by simp [mul_comm]

omit hφ [CompactSpace K] in
/-- A word of length one: `(n/(n+1)) φⱼ ∈ U_n` for `j < n`. -/
theorem smul_mem_Uset {j n : ℕ} (hj : j < n) :
    (((n / (n + 1) : ℝ)) : ℂ) • φ j ∈ Uset φ n :=
  ⟨0, n / (n + 1), fun _ => j, by positivity, le_rfl, fun _ => hj, by simp⟩

/-- **The estimate behind Theorem 4.1(i).** -/
theorem norm_sub_le_rho (j : ℕ) (x y : K) :
    ‖φ j x - φ j y‖ ≤ 2 ^ (j + 1) * ((j + 2) / (j + 1)) * motakisRho φ x y := by
  have hmem := smul_mem_Uset (φ := φ) (Nat.lt_succ_self j)
  have h1 : ((j + 1 : ℕ) / ((j + 1 : ℕ) + 1) : ℝ) * ‖φ j x - φ j y‖ ≤ osc φ (j + 1) x y := by
    refine le_csSup (bddAbove_osc hφ _ x y) ⟨_, hmem, ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
  have h2 : (1 / 2 : ℝ) ^ (j + 1) * osc φ (j + 1) x y ≤ motakisRho φ x y := by
    have := (summable_rho hφ x y).sum_le_tsum {j}
      (fun n _ => mul_nonneg (by positivity) (osc_nonneg _ x y))
    rw [Finset.sum_singleton] at this
    exact this
  have hpos : (0 : ℝ) < (j + 1 : ℕ) / ((j + 1 : ℕ) + 1) := by positivity
  push_cast at h1 hpos
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  have h3 : ‖φ j x - φ j y‖ ≤ (j + 2) / (j + 1) * osc φ (j + 1) x y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  calc ‖φ j x - φ j y‖ ≤ (j + 2) / (j + 1) * osc φ (j + 1) x y := h3
    _ = 2 ^ (j + 1) * ((j + 2) / (j + 1)) * ((1 / 2 : ℝ) ^ (j + 1) * osc φ (j + 1) x y) := by
        have : (2 : ℝ) ^ (j + 1) * (1 / 2) ^ (j + 1) = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-(((j : ℝ) + 2) / (j + 1) * osc φ (j + 1) x y)) * this
    _ ≤ 2 ^ (j + 1) * ((j + 2) / (j + 1)) * motakisRho φ x y :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

end Estimate

/-! ### Theorem 4.1 -/

section Theorem41

variable {K : Type} [MetricSpace K] [CompactSpace K]

/-- The `ℚ`-span of `S ∪ iS` is closed under multiplication by `i`. -/
theorem I_smul_mem_span {S : Set C(K, ℂ)} {f : C(K, ℂ)}
    (hf : f ∈ Submodule.span ℚ (S ∪ (fun g => I • g) '' S)) :
    I • f ∈ Submodule.span ℚ (S ∪ (fun g => I • g) '' S) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)
    · rw [smul_smul, I_mul_I, neg_one_smul]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inl hy))
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul q x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ q hx

/-- **Theorem 4.1 (Motakis; prescribed-family form).** For every countable `P ⊆ C(K)`, Motakis'
data can be chosen so that every member of `P` is Lipschitz for the resulting metric. -/
theorem theorem_4_1 (hM : MotakisTheorem K) {P : Set C(K, ℂ)} (hP : P.Countable) :
    ∃ ρ : K → K → ℝ, (∀ f ∈ P, IsLip ρ f) ∧
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
        Nonempty (MotakisRealisation K ρ X) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense C(K, ℂ)
  set S := D ∪ P ∪ {1}
  set S' := S ∪ (fun g => I • g) '' S
  have hS'c : S'.Countable := by
    have hS : S.Countable := (hDc.union hP).union (countable_singleton _)
    exact hS.union (hS.image _)
  set A : Set C(K, ℂ) := (Submodule.span ℚ S' : Set C(K, ℂ))
  have hAc : A.Countable := by
    obtain ⟨v, hv⟩ := hS'c.exists_eq_range ⟨1, Or.inl (Or.inr rfl)⟩
    change (Submodule.span ℚ S' : Set C(K, ℂ)).Countable
    rw [hv]
    have : Countable (Submodule.span ℚ (range v)) := inferInstance
    exact Set.countable_coe_iff.1 this
  have hAd : Dense A := hDd.mono fun f hf => Submodule.subset_span (Or.inl (Or.inl (Or.inl hf)))
  have hcast : ∀ (r : ℚ) (f : C(K, ℂ)), (r : ℂ) • f = r • f := fun r f =>
    Rat.cast_smul_eq_qsmul ℂ r f
  have hAQ : IsQiLinear A := by
    intro f hf g hg p q r s
    have key : ∀ (p q : ℚ) {f : C(K, ℂ)}, f ∈ A → ((p : ℂ) + (q : ℂ) * I) • f ∈ A := by
      intro p q f hf
      rw [add_smul, mul_smul, hcast, hcast]
      exact Submodule.add_mem _ (Submodule.smul_mem _ p hf)
        (Submodule.smul_mem _ q (I_smul_mem_span hf))
    exact Submodule.add_mem _ (key p q hf) (key r s hg)
  set U := {f ∈ A | ‖f‖ ≤ 1}
  have hUc : U.Countable := hAc.mono fun f hf => hf.1
  obtain ⟨φ, hφ⟩ := hUc.exists_eq_range ⟨0, Submodule.zero_mem _, by simp⟩
  obtain ⟨X, i1, i2, i3, hR⟩ := hM A hAc hAd hAQ φ hφ.symm
  have hφ1 : ∀ i, ‖φ i‖ ≤ 1 := fun i => by
    have : φ i ∈ U := hφ ▸ mem_range_self i
    exact this.2
  refine ⟨motakisRho φ, fun f hf => ?_, X, i1, i2, i3, hR⟩
  have hfA : f ∈ A := Submodule.subset_span (Or.inl (Or.inl (Or.inr hf)))
  obtain ⟨q, hq⟩ := exists_nat_gt ‖f‖
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (norm_nonneg f) hq
  have hgA : ((q : ℚ)⁻¹ • f) ∈ U := by
    refine ⟨Submodule.smul_mem _ _ hfA, ?_⟩
    rw [← hcast, norm_smul]
    push_cast
    rw [norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hq0, mul_one]
    exact hq.le
  rw [hφ] at hgA
  obtain ⟨j, hj⟩ := hgA
  have hf' : f = (q : ℂ) • φ j := by
    rw [hj, ← hcast, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast hq0.ne'), one_smul]
  refine ⟨q * (2 ^ (j + 1) * ((j + 2) / (j + 1))), fun x y => ?_⟩
  rw [hf']
  simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, Complex.norm_natCast]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_rho hφ1 j x y) hq0.le

end Theorem41

end TwistingExp
