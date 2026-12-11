/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import TwistingExp.KlajaRansford
public import TwistingExp.Motakis
public import TwistingExp.Blocks

/-!
# The operator-algebra counterexample (Theorem 5.1)

Let `X` be a Motakis realisation over `S⁴` for a metric `ρ` in which the entries of `a`, `b`
and `θ` are Lipschitz, and put `E = X ⊕ X`, `S = â`, `T = b̂`. Then

`1/2 ∈ ε_{B(E)}(ST)` and `1/2 ∉ ε_{B(E)}(TS)`.

The Calkin image of `I - 2ST` is identified with `c` through the continuous unital ring
homomorphism `Θ : B(E) → C(S⁴, M₂(ℂ))`, `Θ(T) = (χ(πᵢ T ιⱼ))ᵢⱼ`; this realises
`Q(E) ≅ M₂(Q(X)) ≅ M₂(C(S⁴)) ≅ C(S⁴, M₂(ℂ))`. On the other side,
`I - 2TS = diag(e^{iθ̂}, I) ∈ Inv₀(B(E))`.
-/

@[expose] public section

noncomputable section

open Set Topology Complex

namespace TwistingExp

open KR

variable {ρ : S4 → S4 → ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] (R : MotakisRealisation S4 ρ X)

/-- `Θ : B(X ⊕ X) → C(S⁴, M₂(ℂ))`, `T ↦ (χ(πᵢ T ιⱼ))ᵢⱼ`. -/
def Θ : ((X × X) →L[ℂ] (X × X)) →+* C(S4, Mat 2) :=
  (ofMat 2).toRingHom.comp ((R.calkin.toAlgHom.toRingHom.mapMatrix).comp entHom)

theorem Θ_apply (T : (X × X) →L[ℂ] (X × X)) :
    Θ R T = ofMat 2 ((ent T).map R.calkin) := rfl

theorem continuous_Θ : Continuous (Θ R) := by
  have hF : Continuous fun q : ((X × X) →L[ℂ] (X × X)) × S4 =>
      toMat 2 (Matrix.of fun i j => R.calkin (ent q.1 i j) q.2) := by
    refine (continuous_toMat 2).comp (continuous_matrix fun i j => ?_)
    exact continuous_eval.comp
      (((R.calkin.continuous.comp (continuous_ent_apply i j)).comp continuous_fst).prodMk
        continuous_snd)
  have : (Θ R : ((X × X) →L[ℂ] (X × X)) → C(S4, Mat 2)) =
      fun T => ContinuousMap.curry ⟨_, hF⟩ T := by
    funext T; ext x : 1; rfl
  rw [this]
  exact (ContinuousMap.curry ⟨_, hF⟩).continuous

theorem Θ_blk_hat (M : Matrix (Fin 2) (Fin 2) (lipSub ρ)) :
    Θ R (blk (M.map R.hatHom)) = ofMat 2 (M.map (↑)) := by
  rw [Θ_apply, ent_blk, Matrix.map_map]
  congr 1
  exact Matrix.ext fun i j => R.calkin_hatHom (M i j)

/-! ### The lifted entries -/

variable (hP : ∀ f ∈ ({w * z0, w * z1, w * cz0, w * cz1, θ} : Set C(S4, ℂ)), IsLip ρ f)
include hP

/-- The entries of `a`, as Lipschitz functions. -/
def aL : Matrix (Fin 2) (Fin 2) (lipSub ρ) :=
  !![⟨w * z0, hP _ (by simp)⟩, 0; ⟨w * z1, hP _ (by simp)⟩, 0]

/-- The entries of `b`, as Lipschitz functions. -/
def bL : Matrix (Fin 2) (Fin 2) (lipSub ρ) :=
  !![⟨w * cz0, hP _ (by simp)⟩, ⟨w * cz1, hP _ (by simp)⟩; 0, 0]

theorem aL_coe : (aL hP).map (↑) = aE := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem bL_coe : (bL hP).map (↑) = bE := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `S = â`. -/
def Sop : (X × X) →L[ℂ] (X × X) := blk ((aL hP).map R.hatHom)
/-- `T = b̂`. -/
def Top : (X × X) →L[ℂ] (X × X) := blk ((bL hP).map R.hatHom)

theorem Θ_Sop : Θ R (Sop R hP) = a := by rw [Sop, Θ_blk_hat, aL_coe]; rfl
theorem Θ_Top : Θ R (Top R hP) = b := by rw [Top, Θ_blk_hat, bL_coe]; rfl

omit hP in
theorem c_eq' : c = 1 - (a * b + a * b) := by
  rw [c, cE, two_smul, ofMat_sub, ofMat_one, ofMat_add, ofMat_mul]; rfl

/-- `I - 2ST ∉ Inv₀(B(E))` (5.2). -/
theorem one_sub_two_ST_not_mem (hH : HopfSuspensionEssential) :
    1 - (Sop R hP * Top R hP + Sop R hP * Top R hP) ∉ Inv0 ((X × X) →L[ℂ] (X × X)) := by
  intro h
  have := Inv0.map_mem (B := C(S4, Mat 2)) (continuous_Θ R) (fun _ hu => hu.map (Θ R))
    (map_one (Θ R)) h
  rw [map_sub, map_one, map_add, map_mul, Θ_Sop, Θ_Top, ← c_eq'] at this
  exact c_not_mem hH this

/-- The entries of `I - 2ba`, as Lipschitz functions. -/
def dL : Matrix (Fin 2) (Fin 2) (lipSub ρ) := 1 - (bL hP * aL hP + bL hP * aL hP)

theorem dL_coe : (dL hP).map (↑) = dE := by
  have hf : ∀ M : Matrix (Fin 2) (Fin 2) (lipSub ρ),
      M.map (↑) = ((lipSub ρ).val.toRingHom.mapMatrix M) := fun M => rfl
  rw [dL, hf, map_sub, map_one, map_add, map_mul, ← hf, ← hf, aL_coe, bL_coe, dE, two_smul]

/-- `φ = e^{iθ}`, as a Lipschitz function: it is the `(1,1)`-entry of `I - 2ba`. -/
def φL : lipSub ρ := dL hP 0 0

theorem φL_coe : (φL hP : C(S4, ℂ)) = φ := by
  have := congrFun (congrFun (dL_coe hP) 0) 0
  rw [dE_eq] at this
  exact this

theorem dL_eq : dL hP = !![φL hP, 0; 0, 1] := by
  have h := dL_coe hP
  rw [dE_eq] at h
  ext i j : 1
  have := congrFun (congrFun h i) j
  fin_cases i <;> fin_cases j
  · rfl
  all_goals
    apply Subtype.ext
    simpa using this

theorem isLip_Iθ : IsLip ρ (I • θ) :=
  mem_lipSub.1 (Subalgebra.smul_mem _ (show θ ∈ lipSub ρ from hP _ (by simp)) I)

theorem hat_φL_mem : R.hatHom (φL hP) ∈ Inv0 (X →L[ℂ] X) := by
  have hφ : IsLip ρ φ := by rw [← φL_coe hP]; exact (φL hP).2
  have : R.hatHom (φL hP) = NormedSpace.exp (R.hat (I • θ) (isLip_Iθ hP)) := by
    rw [R.exp_hat (isLip_Iθ hP) hφ (fun x => rfl), MotakisRealisation.hatHom_apply]
    congr 1
    exact φL_coe hP
  rw [this]
  exact Inv0.exp_mem _

/-- `I - 2TS = diag(e^{iθ̂}, I) ∈ Inv₀(B(E))`. -/
theorem one_sub_two_TS_mem :
    1 - (Top R hP * Sop R hP + Top R hP * Sop R hP) ∈ Inv0 ((X × X) →L[ℂ] (X × X)) := by
  have h1 : 1 - (Top R hP * Sop R hP + Top R hP * Sop R hP) = blk ((dL hP).map R.hatHom) := by
    have hf : ∀ M : Matrix (Fin 2) (Fin 2) (lipSub ρ),
        M.map R.hatHom = (R.hatHom.toRingHom.mapMatrix M) := fun M => rfl
    rw [hf, dL, map_sub, map_one, map_add, map_mul, ← hf, ← hf, blk_sub, blk_one, blk_add,
      blk_mul]
    rfl
  have h2 : (dL hP).map R.hatHom = !![R.hatHom (φL hP), 0; 0, 1] := by
    rw [dL_eq]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  rw [h1, h2]
  exact blk_diag_mem (hat_φL_mem R hP)

omit hP in
theorem algebraMap_half_sub {A : Type*} [Ring A] [Algebra ℂ A] (u : A) :
    algebraMap ℂ A (1 / 2) - u = (1 / 2 : ℂ) • (1 - (u + u)) := by
  rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_add, ← add_smul]
  norm_num

/-- **Theorem 5.1.** `1/2 ∈ ε_{B(E)}(ST)` and `1/2 ∉ ε_{B(E)}(TS)`. -/
theorem separation (hH : HopfSuspensionEssential) :
    (1 / 2 : ℂ) ∈ expSpectrum ((X × X) →L[ℂ] (X × X)) (Sop R hP * Top R hP) ∧
      (1 / 2 : ℂ) ∉ expSpectrum ((X × X) →L[ℂ] (X × X)) (Top R hP * Sop R hP) := by
  constructor
  · change algebraMap ℂ _ (1 / 2) - Sop R hP * Top R hP ∉ _
    rw [algebraMap_half_sub, Inv0.smul_mem_iff (by norm_num)]
    exact one_sub_two_ST_not_mem R hP hH
  · change ¬ (algebraMap ℂ _ (1 / 2) - Top R hP * Sop R hP ∉ _)
    rw [not_not, algebraMap_half_sub, Inv0.smul_mem_iff (by norm_num)]
    exact one_sub_two_TS_mem R hP

end TwistingExp
