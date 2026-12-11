/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import TwistingExp.Inv0
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.CompactOpen

/-!
# Lemma 2.3: the identity component of `C(K, B)`

For a compact Hausdorff space `K` and a Banach algebra `B`, a function `f ∈ C(K, B)` lies in
`Inv₀(C(K, B))` if and only if `f : K → Inv(B)` is homotopic, through maps into `Inv(B)`, to the
constant map `1`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TwistingExp

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- **Lemma 2.3.** `f ∈ Inv₀(C(K, B))` iff `f` is homotopic to `1` through invertibles. -/
theorem mem_inv0_continuousMap_iff (f : C(K, B)) :
    f ∈ Inv0 C(K, B) ↔ ∃ H : C(I × K, B), (∀ x, H (0, x) = 1) ∧ (∀ x, H (1, x) = f x) ∧
      ∀ p, IsUnit (H p) := by
  constructor
  · intro hf
    obtain ⟨γ, hγ⟩ := Inv0.exists_path hf
    let Γ : C(I, C(K, B)) := ⟨γ, γ.continuous⟩
    have hc : Continuous fun p : I × K => γ p.1 p.2 :=
      ContinuousMap.continuous_uncurry_of_continuous Γ
    refine ⟨⟨fun p => γ p.1 p.2, hc⟩, fun x => ?_, fun x => ?_, fun p => ?_⟩
    · change γ 0 x = 1
      rw [γ.source]; rfl
    · change γ 1 x = f x
      rw [γ.target]
    exact ((γ p.1).isUnit_iff_forall_isUnit.1 (hγ p.1)) p.2
  · rintro ⟨H, h0, h1, hU⟩
    let γ : Path (1 : C(K, B)) f :=
      { toContinuousMap := H.curry
        source' := by ext x; simp [ContinuousMap.curry_apply, h0]
        target' := by ext x; simp [ContinuousMap.curry_apply, h1] }
    refine Inv0.mem_of_path γ fun t => ?_
    rw [ContinuousMap.isUnit_iff_forall_isUnit]
    exact fun x => hU (t, x)

end TwistingExp
