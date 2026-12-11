/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.LocallyConvex.Basic

/-!
# The identity component of the invertible group and the exponential spectrum

For a topological ring `A`, `Inv0 A` is the connected component of `1` in the set of units, and
for an `ℂ`-algebra `A` the **exponential spectrum** of `a ∈ A` is

`ε_A(a) = {λ ∈ ℂ : λ1 - a ∉ Inv₀(A)}`.

This file collects the elementary facts of Section 2:

* `Inv0.mul_mem`, `Inv0.image_subset`, `Inv0.map_mem` (Lemma 2.2(i));
* `Inv0.algebraMap_mem` and `Inv0.smul_mem_iff` (Lemma 2.4);
* `isUnit_one_sub_mul_swap` (Jacobson's inverse formula, Lemma 2.5);
* `Inv0.exp_mem`: `exp a ∈ Inv₀(A)`, and products of exponentials (one half of Lemma 2.1);
* `Inv0.mem_iff_of_segment_subset`: points joined by a segment of invertibles lie in the same
  component (used in Murphy's argument, Lemma 7.5);
* `Inv0.exists_path` (Banach algebras): every element of `Inv₀(A)` is joined to `1` by a path of
  invertibles.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TwistingExp

variable (A : Type*) [Ring A] [TopologicalSpace A]

/-- `Inv₀(A)`, the connected component of `1` in the set of invertible elements. -/
def Inv0 : Set A := connectedComponentIn {a : A | IsUnit a} 1

/-- The **exponential spectrum** `ε_A(a) = {λ : λ1 - a ∉ Inv₀(A)}`. -/
def expSpectrum [Algebra ℂ A] (a : A) : Set ℂ := {z | algebraMap ℂ A z - a ∉ Inv0 A}

variable {A}

namespace Inv0

theorem one_mem : (1 : A) ∈ Inv0 A := mem_connectedComponentIn (isUnit_one : IsUnit (1 : A))

theorem isUnit {a : A} (h : a ∈ Inv0 A) : IsUnit a := connectedComponentIn_subset _ _ h

theorem isPreconnected : IsPreconnected (Inv0 A) := isPreconnected_connectedComponentIn

/-- A preconnected set of invertibles containing `1` lies in `Inv₀(A)`. -/
theorem subset_of_isPreconnected {S : Set A} (hS : IsPreconnected S) (h1 : (1 : A) ∈ S)
    (hU : ∀ x ∈ S, IsUnit x) : S ⊆ Inv0 A :=
  hS.subset_connectedComponentIn h1 hU

/-- **Lemma 2.2(i)**, in the form used: a map that is continuous on `Inv₀(A)`, sends units to
units and `1` to `1`, maps `Inv₀(A)` into `Inv₀(B)`. -/
theorem image_subset {B : Type*} [Ring B] [TopologicalSpace B] {g : A → B}
    (hg : ContinuousOn g (Inv0 A)) (hU : ∀ a ∈ Inv0 A, IsUnit (g a)) (h1 : g 1 = 1) :
    g '' Inv0 A ⊆ Inv0 B :=
  subset_of_isPreconnected (isPreconnected.image g hg) ⟨1, one_mem, h1⟩
    (by rintro _ ⟨a, ha, rfl⟩; exact hU a ha)

theorem map_mem {B : Type*} [Ring B] [TopologicalSpace B] {g : A → B} (hg : Continuous g)
    (hU : ∀ a, IsUnit a → IsUnit (g a)) (h1 : g 1 = 1) {a : A} (ha : a ∈ Inv0 A) :
    g a ∈ Inv0 B :=
  image_subset hg.continuousOn (fun a ha => hU a (isUnit ha)) h1 ⟨a, ha, rfl⟩

/-- **Lemma 2.2(i).** Continuous unital ring homomorphisms preserve the identity component. -/
theorem map_ringHom_mem {B : Type*} [Ring B] [TopologicalSpace B] (θ : A →+* B)
    (hθ : Continuous θ) {a : A} (ha : a ∈ Inv0 A) : θ a ∈ Inv0 B :=
  map_mem hθ (fun _ h => h.map θ) (map_one θ) ha

/-- If `θ(x) ∉ Inv₀(B)`, then `x ∉ Inv₀(A)`. -/
theorem not_mem_of_map {B : Type*} [Ring B] [TopologicalSpace B] (θ : A →+* B)
    (hθ : Continuous θ) {a : A} (ha : θ a ∉ Inv0 B) : a ∉ Inv0 A := fun h =>
  ha (map_ringHom_mem θ hθ h)

/-- Points joined by a preconnected set of invertibles lie in the same component. -/
theorem mem_iff_of_isPreconnected {S : Set A} (hS : IsPreconnected S)
    (hU : ∀ x ∈ S, IsUnit x) {u v : A} (hu : u ∈ S) (hv : v ∈ S) : u ∈ Inv0 A ↔ v ∈ Inv0 A := by
  have key : ∀ {u v : A}, u ∈ S → v ∈ S → u ∈ Inv0 A → v ∈ Inv0 A := by
    intro u v hu hv h
    rw [Inv0, connectedComponentIn_eq h]
    exact hS.subset_connectedComponentIn hu (show S ⊆ {a : A | IsUnit a} from hU) hv
  exact ⟨key hu hv, key hv hu⟩

variable [IsTopologicalRing A]

theorem mul_mem {u v : A} (hu : u ∈ Inv0 A) (hv : v ∈ Inv0 A) : u * v ∈ Inv0 A := by
  have hS : IsPreconnected ((fun x => u * x) '' Inv0 A) :=
    isPreconnected.image _ (continuous_const.mul continuous_id).continuousOn
  have hT := IsPreconnected.union (s := Inv0 A) (t := (fun x => u * x) '' Inv0 A) u hu
    ⟨1, one_mem, mul_one u⟩ (isPreconnected (A := A)) hS
  refine subset_of_isPreconnected hT (Or.inl one_mem) ?_ (Or.inr ⟨v, hv, rfl⟩)
  rintro x (hx | ⟨y, hy, rfl⟩)
  · exact isUnit hx
  · exact (isUnit hu).mul (isUnit hy)

theorem prod_mem {l : List A} (hl : ∀ x ∈ l, x ∈ Inv0 A) : l.prod ∈ Inv0 A := by
  induction l with
  | nil => exact one_mem
  | cons x l ih =>
    rw [List.prod_cons]
    exact mul_mem (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))

/-- Conjugation by an invertible element preserves `Inv₀(A)`. -/
theorem conj_mem (w : Aˣ) {u : A} (hu : u ∈ Inv0 A) : (w : A) * u * ↑w⁻¹ ∈ Inv0 A :=
  map_mem ((continuous_const.mul continuous_id).mul continuous_const)
    (fun a ha => ((w.isUnit.mul ha).mul w⁻¹.isUnit)) (by simp) hu

/-- For an invertible `w`, `u ∈ Inv₀(A) ↔ w⁻¹ u w ∈ Inv₀(A)`. -/
theorem conj_mem_iff (w : Aˣ) {u : A} : (↑w⁻¹ : A) * u * w ∈ Inv0 A ↔ u ∈ Inv0 A := by
  constructor
  · intro h
    have := conj_mem w h
    simpa [mul_assoc] using this
  · intro h
    simpa using conj_mem w⁻¹ h

/-- **Segments.** If the segment `[u, v]` consists of invertibles, then `u` and `v` lie in the
same component. -/
theorem mem_iff_of_segment_subset [Module ℝ A] [ContinuousSMul ℝ A] {u v : A}
    (h : segment ℝ u v ⊆ {a | IsUnit a}) : u ∈ Inv0 A ↔ v ∈ Inv0 A :=
  mem_iff_of_isPreconnected (convex_segment u v).isPreconnected h (left_mem_segment ℝ u v)
    (right_mem_segment ℝ u v)

section Complex

variable [Algebra ℂ A] [ContinuousSMul ℂ A]

omit [IsTopologicalRing A] in
/-- **Lemma 2.4.** Non-zero scalars lie in `Inv₀(A)`. -/
theorem algebraMap_mem {z : ℂ} (hz : z ≠ 0) : algebraMap ℂ A z ∈ Inv0 A := by
  have hconn : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0
  have hc : Continuous fun w : ℂ => algebraMap ℂ A w := by
    simp_rw [Algebra.algebraMap_eq_smul_one]; exact continuous_id.smul continuous_const
  refine subset_of_isPreconnected (hconn.isPreconnected.image _ hc.continuousOn)
    ⟨1, by simp, map_one _⟩ ?_ ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (isUnit_iff_ne_zero.2 hw).map (algebraMap ℂ A)

/-- **Lemma 2.4.** For `λ ≠ 0` and invertible `u`, `u ∈ Inv₀(A) ↔ λu ∈ Inv₀(A)`. -/
theorem smul_mem_iff {z : ℂ} (hz : z ≠ 0) {u : A} : z • u ∈ Inv0 A ↔ u ∈ Inv0 A := by
  have key : ∀ {w : ℂ}, w ≠ 0 → ∀ {u : A}, u ∈ Inv0 A → w • u ∈ Inv0 A := fun hw u hu => by
    rw [Algebra.smul_def]; exact mul_mem (algebraMap_mem hw) hu
  refine ⟨fun h => ?_, key hz⟩
  have := key (inv_ne_zero hz) h
  rwa [smul_smul, inv_mul_cancel₀ hz, one_smul] at this

end Complex

end Inv0

/-- **Lemma 2.5 (Jacobson).** `1 - ab` is invertible iff `1 - ba` is; if `u = (1 - ab)⁻¹` then
`(1 - ba)⁻¹ = 1 + bua`. -/
theorem jacobson_inverse {R : Type*} [Ring R] {a b u : R} (h₁ : u * (1 - a * b) = 1)
    (h₂ : (1 - a * b) * u = 1) :
    (1 - b * a) * (1 + b * u * a) = 1 ∧ (1 + b * u * a) * (1 - b * a) = 1 := by
  constructor
  · have : (1 - b * a) * (1 + b * u * a) = 1 + b * ((1 - a * b) * u) * a - b * a := by noncomm_ring
    rw [this, h₂]; noncomm_ring
  · have : (1 + b * u * a) * (1 - b * a) = 1 + b * (u * (1 - a * b)) * a - b * a := by noncomm_ring
    rw [this, h₁]; noncomm_ring

theorem isUnit_one_sub_mul_swap {R : Type*} [Ring R] {a b : R} (h : IsUnit (1 - a * b)) :
    IsUnit (1 - b * a) := by
  obtain ⟨u, hu⟩ := h
  have h₁ : (↑u⁻¹ : R) * (1 - a * b) = 1 := by rw [← hu]; exact u.inv_mul
  have h₂ : (1 - a * b) * (↑u⁻¹ : R) = 1 := by rw [← hu]; exact u.mul_inv
  obtain ⟨k₁, k₂⟩ := jacobson_inverse h₁ h₂
  exact ⟨⟨_, _, k₁, k₂⟩, rfl⟩

theorem isUnit_one_sub_mul_comm {R : Type*} [Ring R] {a b : R} :
    IsUnit (1 - a * b) ↔ IsUnit (1 - b * a) :=
  ⟨isUnit_one_sub_mul_swap, isUnit_one_sub_mul_swap⟩

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

namespace Inv0

/-- **Lemma 2.1 (one inclusion).** `exp a ∈ Inv₀(A)`. -/
theorem exp_mem (a : A) : NormedSpace.exp a ∈ Inv0 A := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hc : Continuous fun t : ℝ => NormedSpace.exp ((t : ℂ) • a) :=
    NormedSpace.exp_continuous.comp ((Complex.continuous_ofReal.smul continuous_const))
  refine subset_of_isPreconnected (isPreconnected_Icc.image _ hc.continuousOn)
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [NormedSpace.exp_zero]⟩ ?_
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  rintro _ ⟨t, -, rfl⟩
  exact NormedSpace.isUnit_exp _

/-- **Lemma 2.1 (one inclusion).** Finite products of exponentials lie in `Inv₀(A)`. -/
theorem prod_exp_mem (l : List A) : (l.map NormedSpace.exp).prod ∈ Inv0 A :=
  prod_mem fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact exp_mem a

omit [NormedAlgebra ℂ A] in
theorem isOpen_units : IsOpen {a : A | IsUnit a} := Units.isOpen

/-- In a Banach algebra `Inv₀(A)` is open. -/
theorem isOpen : IsOpen (Inv0 A) := isOpen_units.connectedComponentIn

/-- In a Banach algebra every element of `Inv₀(A)` is joined to `1` by a path of invertibles. -/
theorem exists_path {u : A} (hu : u ∈ Inv0 A) :
    ∃ γ : Path (1 : A) u, ∀ t, IsUnit (γ t) := by
  have hconn : IsConnected (Inv0 A) := isConnected_connectedComponentIn_iff.2 isUnit_one
  have hpc := (isOpen.isConnected_iff_isPathConnected).1 hconn
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 1 one_mem u hu
  exact ⟨γ, fun t => isUnit (hγ t)⟩

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- Conversely, a path of invertibles from `1` ends in `Inv₀(A)`. -/
theorem mem_of_path {u : A} (γ : Path (1 : A) u) (hγ : ∀ t, IsUnit (γ t)) : u ∈ Inv0 A := by
  refine subset_of_isPreconnected (isPreconnected_range γ.continuous) ⟨0, γ.source⟩ ?_
    ⟨1, γ.target⟩
  rintro _ ⟨t, rfl⟩; exact hγ t

end Inv0

end Banach

end TwistingExp
