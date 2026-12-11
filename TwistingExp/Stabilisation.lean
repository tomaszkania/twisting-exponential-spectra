/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import TwistingExp.Inv0
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The torsion question and first stabilisation (Section 7)

* `lemma_7_1`: if `u = 1 - ab` is invertible and `v = 1 - ba ∈ Inv₀(A)`, then
  `diag(u, 1) ∈ Inv₀(M₂(A))`; that is, the Jacobson part `J(A)` of the index group lies in the
  kernel of the first stabilisation map `s_A : I(A) → I(M₂(A))`;
* `prop_7_3`: exponential-spectral commutativity away from zero fails in `A` iff `J(A)`
  contains a non-identity element;
* `corollary_7_4`: if `ker s_A` is trivial, the exponential spectrum is commutative away from
  zero;
* `lemma_7_5` (Murphy) and `corollary_7_6`: if `a` or `b` is a limit of invertibles, then
  `ε(ab) \ {0} = ε(ba) \ {0}`; hence this holds for all `a, b` when `Inv(A)` is dense.

Membership of `[u] ∈ I(A)` in the kernel of `s_A` is phrased as `diag(u, 1) ∈ Inv₀(M₂(A))`,
and `[u] ≠ 1` as `u ∉ Inv₀(A)`.
-/

@[expose] public section

noncomputable section

open Set Topology Matrix

namespace TwistingExp

section TopRing

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]

/-- `M₂(A)`. -/
abbrev M2 (A : Type*) [Ring A] := Matrix (Fin 2) (Fin 2) A

omit [Ring A] [IsTopologicalRing A] in
theorem continuous_mat2 {Y : Type*} [TopologicalSpace Y] {p q r s : Y → A} (hp : Continuous p)
    (hq : Continuous q) (hr : Continuous r) (hs : Continuous s) :
    Continuous fun y => !![p y, q y; r y, s y] := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simpa

section Real

variable [Module ℝ A] [ContinuousSMul ℝ A]

omit [IsTopologicalRing A] in
/-- Unipotent upper triangular matrices lie in `Inv₀(M₂(A))`. -/
theorem upper_mem (x : A) : !![1, x; 0, 1] ∈ Inv0 (M2 A) := by
  have hc : Continuous fun t : ℝ => !![(1 : A), t • x; 0, 1] :=
    continuous_mat2 continuous_const (continuous_id.smul continuous_const) continuous_const
      continuous_const
  refine Inv0.subset_of_isPreconnected (isPreconnected_Icc.image _ hc.continuousOn)
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [Matrix.one_fin_two]⟩ ?_
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  rintro _ ⟨t, -, rfl⟩
  refine ⟨⟨_, !![(1 : A), -(t • x); 0, 1], ?_, ?_⟩, rfl⟩ <;>
    simp [Matrix.one_fin_two]

omit [IsTopologicalRing A] in
/-- Unipotent lower triangular matrices lie in `Inv₀(M₂(A))`. -/
theorem lower_mem (x : A) : !![1, 0; x, 1] ∈ Inv0 (M2 A) := by
  have hc : Continuous fun t : ℝ => !![(1 : A), 0; t • x, 1] :=
    continuous_mat2 continuous_const continuous_const (continuous_id.smul continuous_const)
      continuous_const
  refine Inv0.subset_of_isPreconnected (isPreconnected_Icc.image _ hc.continuousOn)
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [Matrix.one_fin_two]⟩ ?_
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  rintro _ ⟨t, -, rfl⟩
  refine ⟨⟨_, !![(1 : A), 0; -(t • x), 1], ?_, ?_⟩, rfl⟩ <;>
    simp [Matrix.one_fin_two]

end Real

omit [IsTopologicalRing A] in
/-- `v ↦ diag(1, v)` preserves the identity component. -/
theorem diag_one_mem {v : A} (hv : v ∈ Inv0 A) : !![1, 0; 0, v] ∈ Inv0 (M2 A) := by
  refine Inv0.map_mem (g := fun v : A => !![1, 0; 0, v])
    (continuous_mat2 continuous_const continuous_const continuous_const continuous_id)
    (fun w hw => ?_) (by simp [Matrix.one_fin_two]) hv
  obtain ⟨u, rfl⟩ := hw
  refine ⟨⟨_, !![(1 : A), 0; 0, ↑u⁻¹], ?_, ?_⟩, rfl⟩ <;>
    simp [Matrix.one_fin_two]

/-- **Lemma 7.1.** If `u = 1 - ab` is invertible and `v = 1 - ba ∈ Inv₀(A)`, then
`diag(u, 1) ∈ Inv₀(M₂(A))`. -/
theorem lemma_7_1 [Module ℝ A] [ContinuousSMul ℝ A] {a b : A} (hu : IsUnit (1 - a * b)) (hv : 1 - b * a ∈ Inv0 A) :
    !![1 - a * b, 0; 0, 1] ∈ Inv0 (M2 A) := by
  obtain ⟨v, hv'⟩ := Inv0.isUnit hv
  obtain ⟨u, hu'⟩ := hu
  -- `[1 a; 0 v] = [1 av⁻¹; 0 1] diag(1, v)`
  have h1 : !![1, a; 0, 1 - b * a] ∈ Inv0 (M2 A) := by
    have : !![1, a; 0, 1 - b * a] = !![1, a * ↑v⁻¹; 0, 1] * !![1, 0; 0, 1 - b * a] := by
      rw [← hv']
      simp [mul_assoc]
    rw [this]
    exact Inv0.mul_mem (upper_mem _) (diag_one_mem hv)
  -- (7.1): `[1 0; b 1][1 a; 0 v] = [1 a; b 1]`
  have h2 : !![1, a; b, 1] ∈ Inv0 (M2 A) := by
    have : !![1, a; b, 1] = !![1, 0; b, 1] * !![1, a; 0, 1 - b * a] := by
      simp
    rw [this]
    exact Inv0.mul_mem (lower_mem _) h1
  -- (7.2): `[1 -a; 0 1][1 a; b 1] = [u 0; b 1]`
  have h3 : !![1 - a * b, 0; b, 1] ∈ Inv0 (M2 A) := by
    have : !![1 - a * b, 0; b, 1] = !![1, -a; 0, 1] * !![1, a; b, 1] := by
      simp [sub_eq_add_neg]
    rw [this]
    exact Inv0.mul_mem (upper_mem _) h2
  have : !![1 - a * b, 0; 0, 1] = !![1, 0; -(b * ↑u⁻¹), 1] * !![1 - a * b, 0; b, 1] := by
    rw [← hu']
    simp [mul_assoc]
  rw [this]
  exact Inv0.mul_mem (lower_mem _) h3

/-- The Jacobson part `J(A)`: classes `[1 - ab]` with `1 - ab` invertible and
`1 - ba ∈ Inv₀(A)`. -/
def JacobsonPart (A : Type*) [Ring A] [TopologicalSpace A] : Set A :=
  {u | ∃ a b : A, u = 1 - a * b ∧ IsUnit (1 - a * b) ∧ 1 - b * a ∈ Inv0 A}

/-- **Proposition 7.3, first part.** `J(A) ⊆ ker s_A`. -/
theorem jacobsonPart_subset_ker [Module ℝ A] [ContinuousSMul ℝ A] {u : A} (hu : u ∈ JacobsonPart A) :
    !![u, 0; 0, 1] ∈ Inv0 (M2 A) := by
  obtain ⟨a, b, rfl, h1, h2⟩ := hu
  exact lemma_7_1 h1 h2

section Complex

variable [Algebra ℂ A] [ContinuousSMul ℂ A]

/-- **Proposition 7.3.** Exponential-spectral commutativity away from zero fails in `A` iff
`J(A)` contains a non-identity element. -/
theorem prop_7_3 :
    (∃ a b : A, expSpectrum A (a * b) \ {0} ≠ expSpectrum A (b * a) \ {0}) ↔
      ∃ u ∈ JacobsonPart A, u ∉ Inv0 A := by
  constructor
  · rintro ⟨a, b, hne⟩
    -- a witness `λ ≠ 0` in one set but not the other
    have key : ∀ a b : A, ∀ z : ℂ, z ≠ 0 → z ∈ expSpectrum A (a * b) →
        z ∉ expSpectrum A (b * a) → ∃ u ∈ JacobsonPart A, u ∉ Inv0 A := by
      intro a b z hz h1 h2
      have h2' : algebraMap ℂ A z - b * a ∈ Inv0 A := not_not.1 h2
      set a' := z⁻¹ • a
      have hba : 1 - b * a' = z⁻¹ • (algebraMap ℂ A z - b * a) := by
        rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hz, one_smul,
          mul_smul_comm]
      have hab : 1 - a' * b = z⁻¹ • (algebraMap ℂ A z - a * b) := by
        rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hz, one_smul,
          smul_mul_assoc]
      have hv : 1 - b * a' ∈ Inv0 A := by
        rw [hba, Inv0.smul_mem_iff (inv_ne_zero hz)]; exact h2'
      refine ⟨1 - a' * b, ⟨a', b, rfl, isUnit_one_sub_mul_swap (Inv0.isUnit hv), hv⟩, ?_⟩
      rw [hab, Inv0.smul_mem_iff (inv_ne_zero hz)]
      exact h1
    by_contra hcon
    push Not at hcon
    apply hne
    ext z
    simp only [mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨h1, hz⟩
      refine ⟨?_, hz⟩
      by_contra h2
      obtain ⟨u, hu, hu'⟩ := key a b z hz h1 h2
      exact hu' (hcon u hu)
    · rintro ⟨h1, hz⟩
      refine ⟨?_, hz⟩
      by_contra h2
      obtain ⟨u, hu, hu'⟩ := key b a z hz h1 h2
      exact hu' (hcon u hu)
  · rintro ⟨u, ⟨a, b, rfl, -, hv⟩, hu⟩
    refine ⟨a, b, fun h => ?_⟩
    have h1 : (1 : ℂ) ∈ expSpectrum A (a * b) \ {0} := by
      refine ⟨?_, by norm_num⟩
      change algebraMap ℂ A 1 - a * b ∉ Inv0 A
      rwa [map_one]
    rw [h] at h1
    apply h1.1
    rwa [map_one]

/-- **Corollary 7.4.** If `ker s_A` is trivial, i.e. `diag(u, 1) ∈ Inv₀(M₂(A))` forces
`u ∈ Inv₀(A)` for invertible `u`, then the exponential spectrum is commutative away from
zero. -/
theorem corollary_7_4 [ContinuousSMul ℝ A]
    (hs : ∀ u : A, IsUnit u → !![u, 0; 0, 1] ∈ Inv0 (M2 A) → u ∈ Inv0 A) (a b : A) :
    expSpectrum A (a * b) \ {0} = expSpectrum A (b * a) \ {0} := by
  by_contra h
  obtain ⟨u, hu, hu'⟩ := prop_7_3.1 ⟨a, b, h⟩
  obtain ⟨a', b', rfl, h1, h2⟩ := hu
  exact hu' (hs _ h1 (lemma_7_1 h1 h2))

end Complex

end TopRing

/-! ### Murphy's approximation lemma -/

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem isUnit_algebraMap_sub_iff {a b : A} {z : ℂ} (hz : z ≠ 0) :
    IsUnit (algebraMap ℂ A z - a * b) ↔ IsUnit (algebraMap ℂ A z - b * a) := by
  have key : ∀ a b : A, IsUnit (algebraMap ℂ A z - a * b) → IsUnit (algebraMap ℂ A z - b * a) := by
    intro a b h
    have e1 : algebraMap ℂ A z - a * b = z • (1 - (z⁻¹ • a) * b) := by
      rw [smul_sub, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hz, one_smul,
        Algebra.algebraMap_eq_smul_one]
    have e2 : algebraMap ℂ A z - b * a = z • (1 - b * (z⁻¹ • a)) := by
      rw [smul_sub, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz, one_smul,
        Algebra.algebraMap_eq_smul_one]
    rw [e1] at h
    rw [e2]
    have hu : IsUnit (1 - (z⁻¹ • a) * b) := by
      have := h.smul (isUnit_iff_ne_zero.2 (inv_ne_zero hz)).unit
      simpa [smul_smul, inv_mul_cancel₀ hz] using this
    exact (isUnit_one_sub_mul_swap hu).smul (isUnit_iff_ne_zero.2 hz).unit
  exact ⟨key a b, key b a⟩

/-- Near an invertible `u`, points of the segment `[u, u']` are invertible. -/
theorem exists_segment_subset {u : A} (hu : IsUnit u) :
    ∃ r > 0, ∀ u', ‖u' - u‖ < r → segment ℝ u u' ⊆ {a | IsUnit a} := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Inv0.isOpen_units (A := A)) u hu
  refine ⟨r, hr, fun u' hu' => ((convex_ball u r).segment_subset (Metric.mem_ball_self hr)
    (by rwa [Metric.mem_ball, dist_eq_norm])).trans hball⟩

/-- **Lemma 7.5 (Murphy).** If `a ∈ cl Inv(A)`, then `ε(ab) \ {0} = ε(ba) \ {0}` for every
`b`. -/
theorem lemma_7_5_left {a : A} (ha : a ∈ closure {x : A | IsUnit x}) (b : A) :
    expSpectrum A (a * b) \ {0} = expSpectrum A (b * a) \ {0} := by
  ext z
  simp only [mem_sdiff, mem_singleton_iff, expSpectrum, mem_ofPred_eq]
  refine and_congr_left fun hz => not_congr ?_
  by_cases hU : IsUnit (algebraMap ℂ A z - a * b)
  · have hV := (isUnit_algebraMap_sub_iff hz).1 hU
    obtain ⟨r, hr, hseg⟩ := exists_segment_subset hU
    obtain ⟨s, hs, hseg'⟩ := exists_segment_subset hV
    set δ := min r s / (‖b‖ + 1)
    have hδ : 0 < δ := div_pos (lt_min hr hs) (by positivity)
    obtain ⟨a', ⟨w, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 ha δ hδ
    have hb : ‖((w : A) - a)‖ * ‖b‖ < min r s := by
      rw [← dist_eq_norm, dist_comm]
      calc dist a w * ‖b‖ ≤ δ * ‖b‖ := mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)
        _ < δ * (‖b‖ + 1) := by nlinarith
        _ = min r s := div_mul_cancel₀ _ (by positivity)
    have hb' : ‖a - (w : A)‖ * ‖b‖ < min r s := by rw [norm_sub_rev]; exact hb
    have h1 : ‖(algebraMap ℂ A z - (w : A) * b) - (algebraMap ℂ A z - a * b)‖ < r := by
      rw [sub_sub_sub_cancel_left, ← sub_mul]
      exact (norm_mul_le _ _).trans_lt (hb'.trans_le (min_le_left _ _))
    have h2 : ‖(algebraMap ℂ A z - b * (w : A)) - (algebraMap ℂ A z - b * a)‖ < s := by
      rw [sub_sub_sub_cancel_left, ← mul_sub]
      refine (norm_mul_le _ _).trans_lt ?_
      rw [mul_comm]
      exact hb'.trans_le (min_le_right _ _)
    rw [Inv0.mem_iff_of_segment_subset (hseg _ h1),
      Inv0.mem_iff_of_segment_subset (hseg' _ h2)]
    have : algebraMap ℂ A z - b * (w : A) = ↑w⁻¹ * (algebraMap ℂ A z - (w : A) * b) * w := by
      have hc : (↑w⁻¹ : A) * algebraMap ℂ A z * w = algebraMap ℂ A z := by
        rw [← Algebra.commutes z (↑w⁻¹ : A), mul_assoc, w.inv_mul, mul_one]
      have hb2 : (↑w⁻¹ : A) * ((w : A) * b) * w = b * w := by
        rw [← mul_assoc, w.inv_mul, one_mul]
      rw [mul_sub, sub_mul, hc, hb2]
    rw [this, Inv0.conj_mem_iff]
  · have hV : ¬ IsUnit (algebraMap ℂ A z - b * a) := fun h =>
      hU ((isUnit_algebraMap_sub_iff hz).2 h)
    exact ⟨fun h => absurd (Inv0.isUnit h) hU, fun h => absurd (Inv0.isUnit h) hV⟩

/-- **Lemma 7.5 (Murphy).** If `a` or `b` belongs to the closure of `Inv(A)`, then
`ε(ab) \ {0} = ε(ba) \ {0}`. -/
theorem lemma_7_5 {a b : A} (h : a ∈ closure {x : A | IsUnit x} ∨ b ∈ closure {x : A | IsUnit x}) :
    expSpectrum A (a * b) \ {0} = expSpectrum A (b * a) \ {0} := by
  rcases h with ha | hb
  · exact lemma_7_5_left ha b
  · exact (lemma_7_5_left hb a).symm

/-- **Corollary 7.6.** If `Inv(A)` is dense, the exponential spectrum is commutative away from
zero. (By Rieffel's Proposition 3.1 this is the case when `ltsr(A) = 1`.) -/
theorem corollary_7_6 (hd : Dense {x : A | IsUnit x}) (a b : A) :
    expSpectrum A (a * b) \ {0} = expSpectrum A (b * a) \ {0} :=
  lemma_7_5 (Or.inl (hd a))

end Banach

end TwistingExp
