/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import TwistingExp.Inv0
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Block operators on `X ⊕ X`

`B(X ⊕ X) ≅ M₂(B(X))`: `ent T = (πᵢ T ιⱼ)ᵢⱼ` and `blk M` are mutually inverse algebra
isomorphisms. Here `X ⊕ X` is the product `X × X` with the maximum norm.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TwistingExp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

open ContinuousLinearMap

/-- The coordinate projections `π₀, π₁ : X ⊕ X → X`. -/
def proj (i : Fin 2) : (X × X) →L[ℂ] X := ![fst ℂ X X, snd ℂ X X] i

/-- The coordinate embeddings `ι₀, ι₁ : X → X ⊕ X`. -/
def inj (j : Fin 2) : X →L[ℂ] (X × X) := ![inl ℂ X X, inr ℂ X X] j

/-- The block operator with entries `M i j`. -/
def blk (M : Matrix (Fin 2) (Fin 2) (X →L[ℂ] X)) : (X × X) →L[ℂ] (X × X) :=
  ((M 0 0).comp (fst ℂ X X) + (M 0 1).comp (snd ℂ X X)).prod
    ((M 1 0).comp (fst ℂ X X) + (M 1 1).comp (snd ℂ X X))

/-- The matrix entries `πᵢ T ιⱼ`. -/
def ent (T : (X × X) →L[ℂ] (X × X)) : Matrix (Fin 2) (Fin 2) (X →L[ℂ] X) :=
  fun i j => (proj i).comp (T.comp (inj j))

@[simp] theorem blk_apply (M : Matrix (Fin 2) (Fin 2) (X →L[ℂ] X)) (x : X × X) :
    blk M x = (M 0 0 x.1 + M 0 1 x.2, M 1 0 x.1 + M 1 1 x.2) := rfl

theorem ent_apply (T : (X × X) →L[ℂ] (X × X)) (i j : Fin 2) (x : X) :
    ent T i j x = proj i (T (inj j x)) := rfl

@[simp] theorem ent_blk (M : Matrix (Fin 2) (Fin 2) (X →L[ℂ] X)) : ent (blk M) = M := by
  ext i j x
  fin_cases i <;> fin_cases j <;> simp [ent_apply, proj, inj]

theorem apply_eq_add (T : (X × X) →L[ℂ] (X × X)) (y : X × X) :
    T y = T (y.1, 0) + T (0, y.2) := by
  rw [← map_add]; simp

@[simp] theorem blk_ent (T : (X × X) →L[ℂ] (X × X)) : blk (ent T) = T := by
  refine ContinuousLinearMap.ext fun y => ?_
  rw [apply_eq_add T y]
  simp only [blk_apply, ent_apply, proj, inj]
  simp
  rfl

theorem blk_injective : Function.Injective (blk (X := X)) := fun M N h => by
  rw [← ent_blk M, h, ent_blk]

theorem ent_mul (T S : (X × X) →L[ℂ] (X × X)) : ent (T * S) = ent T * ent S := by
  ext i j x
  rw [ent_apply, Matrix.mul_apply, Fin.sum_univ_two]
  change proj i (T (S (inj j x))) = _
  rw [apply_eq_add T (S (inj j x))]
  fin_cases i <;> simp [ent_apply, proj, inj]

theorem ent_one : ent (1 : (X × X) →L[ℂ] (X × X)) = 1 := by
  ext i j x
  fin_cases i <;> fin_cases j <;> simp [ent_apply, proj, inj]

theorem ent_add (T S : (X × X) →L[ℂ] (X × X)) : ent (T + S) = ent T + ent S := by
  ext i j x; fin_cases i <;> simp [ent_apply, proj, inj]

theorem ent_smul (z : ℂ) (T : (X × X) →L[ℂ] (X × X)) : ent (z • T) = z • ent T := by
  ext i j x; fin_cases i <;> simp [ent_apply, proj, inj]

theorem blk_mul (M N : Matrix (Fin 2) (Fin 2) (X →L[ℂ] X)) : blk (M * N) = blk M * blk N := by
  conv_lhs => rw [← ent_blk M, ← ent_blk N, ← ent_mul, blk_ent]

theorem blk_one : blk (1 : Matrix (Fin 2) (Fin 2) (X →L[ℂ] X)) = 1 := by
  rw [← ent_one, blk_ent]

theorem blk_add (M N : Matrix (Fin 2) (Fin 2) (X →L[ℂ] X)) : blk (M + N) = blk M + blk N := by
  conv_lhs => rw [← ent_blk M, ← ent_blk N, ← ent_add, blk_ent]

theorem blk_smul (z : ℂ) (M : Matrix (Fin 2) (Fin 2) (X →L[ℂ] X)) : blk (z • M) = z • blk M := by
  conv_lhs => rw [← ent_blk M, ← ent_smul, blk_ent]

theorem blk_neg (M : Matrix (Fin 2) (Fin 2) (X →L[ℂ] X)) : blk (-M) = -blk M := by
  refine ContinuousLinearMap.ext fun y => ?_
  simp only [blk_apply, Matrix.neg_apply, neg_apply]
  simp only [Prod.neg_mk, neg_add]

theorem blk_sub (M N : Matrix (Fin 2) (Fin 2) (X →L[ℂ] X)) : blk (M - N) = blk M - blk N := by
  rw [sub_eq_add_neg, blk_add, blk_neg, sub_eq_add_neg]

theorem ent_sub (T S : (X × X) →L[ℂ] (X × X)) : ent (T - S) = ent T - ent S := by
  rw [← blk_ent T, ← blk_ent S, ← blk_sub, ent_blk, ent_blk, ent_blk]

/-- `ent : B(X ⊕ X) → M₂(B(X))` as a ring homomorphism. -/
def entHom : ((X × X) →L[ℂ] (X × X)) →+* Matrix (Fin 2) (Fin 2) (X →L[ℂ] X) where
  toFun := ent
  map_one' := ent_one
  map_mul' := ent_mul
  map_zero' := by rw [← blk_ent 0]; ext i j x; fin_cases i <;> fin_cases j <;> simp [ent_apply]
  map_add' := ent_add

theorem continuous_ent_apply (i j : Fin 2) :
    Continuous fun T : (X × X) →L[ℂ] (X × X) => ent T i j := by
  have h1 : Continuous fun T : (X × X) →L[ℂ] (X × X) => T.comp (inj j) :=
    ((ContinuousLinearMap.compL ℂ X (X × X) (X × X)).flip (inj j)).continuous
  exact ((ContinuousLinearMap.compL ℂ X (X × X) X) (proj i)).continuous.comp h1

theorem continuous_blk_diag : Continuous fun U : X →L[ℂ] X => blk !![U, 0; 0, 1] := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun U V => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  have : (blk !![U, 0; 0, 1] - blk !![V, 0; 0, 1]) y = ((U - V) y.1, 0) := by
    change blk !![U, 0; 0, 1] y - blk !![V, 0; 0, 1] y = _
    simp only [blk_apply]
    simp
  rw [this, Prod.norm_def, norm_zero]
  refine max_le (((U - V).le_opNorm _).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (norm_fst_le y) (norm_nonneg _)

/-- `U ↦ diag(U, I)` preserves `Inv₀`. -/
theorem blk_diag_mem {U : X →L[ℂ] X} (hU : U ∈ Inv0 (X →L[ℂ] X)) :
    blk !![U, 0; 0, 1] ∈ Inv0 ((X × X) →L[ℂ] (X × X)) := by
  refine Inv0.map_mem continuous_blk_diag (fun V hV => ?_) ?_ hU
  · obtain ⟨u, rfl⟩ := hV
    refine ⟨⟨blk !![(u : X →L[ℂ] X), 0; 0, 1], blk !![(↑u⁻¹ : X →L[ℂ] X), 0; 0, 1], ?_, ?_⟩, rfl⟩
    · rw [← blk_mul, ← blk_one]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [← blk_mul, ← blk_one]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [← blk_one]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

end TwistingExp
