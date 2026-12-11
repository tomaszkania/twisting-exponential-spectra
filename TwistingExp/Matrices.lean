/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import TwistingExp.ContinuousFunctions
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Matrix-valued functions

`Mat n = (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)` is the Banach algebra `Mₙ(ℂ)`. For a compact space `K`,
`ofMat : Mₙ(C(K)) → C(K, Mₙ(ℂ))` is the canonical algebra homomorphism
`(fᵢⱼ) ↦ (x ↦ (fᵢⱼ(x)))`, so `C(K, Mₙ(ℂ))` plays the role of `Mₙ(C(K)) ≅ C(K, Mₙ(ℂ))`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TwistingExp

/-- `Mₙ(ℂ)`, as the Banach algebra of operators on `ℂⁿ`. -/
abbrev Mat (n : ℕ) : Type := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)

/-- The algebra isomorphism `Mₙ(ℂ) → Mat n`, `M ↦ (v ↦ Mv)`. -/
def toMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Mat n :=
  AlgHom.ofLinearMap
    ((LinearMap.toContinuousLinearMap : ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ] _).toLinearMap ∘ₗ
      (Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] _).toLinearMap)
    (by ext; simp) (fun M N => by ext; simp [Matrix.toLin'_mul])

@[simp] theorem toMat_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    toMat n M v = M.mulVec v := rfl

/-- `toMat` as an algebra isomorphism. -/
def toMatEquiv (n : ℕ) : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Mat n :=
  AlgEquiv.ofLinearEquiv ((Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] _).trans
    LinearMap.toContinuousLinearMap) (by ext; simp) (fun M N => by ext; simp [Matrix.toLin'_mul])

theorem toMatEquiv_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : toMatEquiv n M = toMat n M :=
  rfl

theorem isUnit_of_isUnit_toMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnit (toMat n M)) :
    IsUnit M := by
  have := h.map (toMatEquiv n).symm
  rwa [← toMatEquiv_apply, AlgEquiv.symm_apply_apply] at this

theorem continuous_toMat (n : ℕ) : Continuous (toMat n) :=
  LinearMap.continuous_of_finiteDimensional (toMat n).toLinearMap

/-- Evaluation `C(K, ℂ) → ℂ` at `x`, as a ring homomorphism. -/
def evalAt {K : Type*} [TopologicalSpace K] (x : K) : C(K, ℂ) →+* ℂ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem evalAt_apply {K : Type*} [TopologicalSpace K] (x : K) (f : C(K, ℂ)) :
    evalAt x f = f x := rfl

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- `(fᵢⱼ) ↦ (x ↦ (fᵢⱼ(x)))`, the algebra homomorphism `Mₙ(C(K)) → C(K, Mₙ(ℂ))`. -/
def ofMat (n : ℕ) : Matrix (Fin n) (Fin n) C(K, ℂ) →ₐ[ℂ] C(K, Mat n) where
  toFun M := ⟨fun x => toMat n (M.map (evalAt x)), (continuous_toMat n).comp
    (continuous_matrix fun i j => (M i j).continuous)⟩
  map_one' := by
    ext x : 1
    simp only [ContinuousMap.coe_mk, ContinuousMap.one_apply]
    rw [Matrix.map_one _ (map_zero _) (map_one _), map_one]
  map_mul' M N := by
    ext x : 1
    simp only [ContinuousMap.coe_mk, ContinuousMap.mul_apply]
    rw [Matrix.map_mul, map_mul]
  map_zero' := by
    ext x : 1
    simp only [ContinuousMap.coe_mk, ContinuousMap.zero_apply]
    rw [Matrix.map_zero _ (map_zero _), map_zero]
  map_add' M N := by
    ext x : 1
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw [Matrix.map_add _ (map_add _) M N, map_add]
  commutes' z := by
    ext x : 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have h : (z • (1 : Matrix (Fin n) (Fin n) C(K, ℂ))).map (evalAt x) = z • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    change toMat n ((z • (1 : Matrix (Fin n) (Fin n) C(K, ℂ))).map (evalAt x)) = _
    rw [h, map_smul, map_one]
    rfl

@[simp] theorem ofMat_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) C(K, ℂ)) (x : K) :
    ofMat n M x = toMat n (M.map (evalAt x)) := rfl

theorem ofMat_mul (n : ℕ) (M N : Matrix (Fin n) (Fin n) C(K, ℂ)) :
    ofMat n (M * N) = ofMat n M * ofMat n N := (ofMat n).map_mul M N

theorem ofMat_one (n : ℕ) : ofMat (K := K) n 1 = 1 := (ofMat n).map_one

theorem ofMat_sub (n : ℕ) (M N : Matrix (Fin n) (Fin n) C(K, ℂ)) :
    ofMat n (M - N) = ofMat n M - ofMat n N := (ofMat n).toLinearMap.map_sub M N

theorem ofMat_add (n : ℕ) (M N : Matrix (Fin n) (Fin n) C(K, ℂ)) :
    ofMat n (M + N) = ofMat n M + ofMat n N := (ofMat n).toLinearMap.map_add M N

theorem ofMat_smul (n : ℕ) (z : ℂ) (M : Matrix (Fin n) (Fin n) C(K, ℂ)) :
    ofMat n (z • M) = z • ofMat n M := (ofMat n).toLinearMap.map_smul z M

end TwistingExp
