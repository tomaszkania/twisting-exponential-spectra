/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import TwistingExp.Inv0
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Motakis realisations (Section 4)

For a compact space `K` and a function `ρ : K → K → ℝ` (the compatible metric produced by the
construction), a **Motakis realisation** over `(K, ρ)` is a Banach space `X` with the structure
listed in Theorem 4.1 (ii)–(iv):

* a Schauder basis `(eₙ)` with coordinate functionals `(e*ₙ)`;
* a map `κ : ℕ → K` such that every `ρ`-Lipschitz `f` has a bounded diagonal lift `f̂`,
  `f̂ eₙ = f(κ n) eₙ` (4.1);
* the Calkin map `χ = Ψ⁻¹ ∘ q : B(X) → C(K)`, a continuous unital algebra homomorphism, onto,
  with kernel `K(X)`, and with `χ(f̂) = f`;
* every operator is a diagonal operator plus a compact one.

Motakis' theorem, which produces such realisations, enters as a hypothesis (see
`TwistingExp.MotakisTheorem` in `Metric.lean`).

Here we derive the consequences used later: the lift is a unital algebra homomorphism on the
Lipschitz algebra (`hatHom`), and `exp(f̂) = (e^f)^` on diagonal lifts (the diagonal part of
Lemma 4.5).
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace TwistingExp

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- `f` is Lipschitz with respect to `ρ`. -/
def IsLip (ρ : K → K → ℝ) (f : C(K, ℂ)) : Prop := ∃ L : ℝ, ∀ x y, ‖f x - f y‖ ≤ L * ρ x y

omit [CompactSpace K] in
theorem IsLip.nonneg {ρ : K → K → ℝ} {f : C(K, ℂ)} {L : ℝ} (h : ∀ x y, ‖f x - f y‖ ≤ L * ρ x y)
    (x y : K) : 0 ≤ L * ρ x y := (norm_nonneg _).trans (h x y)

/-- The algebra `Lip(K, ρ)` of `ρ`-Lipschitz functions. -/
def lipSub (ρ : K → K → ℝ) : Subalgebra ℂ C(K, ℂ) where
  carrier := {f | IsLip ρ f}
  mul_mem' := by
    rintro f g ⟨L, hL⟩ ⟨M, hM⟩
    refine ⟨‖f‖ * M + ‖g‖ * L, fun x y => ?_⟩
    have h : (f * g) x - (f * g) y = f x * (g x - g y) + (f x - f y) * g y := by
      simp only [ContinuousMap.mul_apply]; ring
    rw [h]
    calc ‖f x * (g x - g y) + (f x - f y) * g y‖
        ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ‖f‖ * (M * ρ x y) + (L * ρ x y) * ‖g‖ :=
          add_le_add (mul_le_mul (f.norm_coe_le_norm x) (hM x y) (norm_nonneg _) (norm_nonneg f))
            (mul_le_mul (hL x y) (g.norm_coe_le_norm y) (norm_nonneg _) (IsLip.nonneg hL x y))
      _ = (‖f‖ * M + ‖g‖ * L) * ρ x y := by ring
  add_mem' := by
    rintro f g ⟨L, hL⟩ ⟨M, hM⟩
    refine ⟨L + M, fun x y => ?_⟩
    have h : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by
      simp only [ContinuousMap.add_apply]; ring
    rw [h, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hL x y) (hM x y))
  algebraMap_mem' z := ⟨0, fun x y => by simp⟩

theorem mem_lipSub {ρ : K → K → ℝ} {f : C(K, ℂ)} : f ∈ lipSub ρ ↔ IsLip ρ f := Iff.rfl

/-- An operator diagonal with respect to `(eₙ)`. -/
def IsDiagonal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (e : ℕ → X)
    (D : X →L[ℂ] X) : Prop :=
  ∀ n, ∃ μ : ℂ, D (e n) = μ • e n

/-- **Motakis realisations** (Theorem 4.1 (ii)–(iv)). -/
structure MotakisRealisation (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (ρ : K → K → ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] where
  /-- The Schauder basis, in the rank order of the construction. -/
  e : ℕ → X
  /-- The coordinate functionals. -/
  coord : ℕ → StrongDual ℂ X
  coord_e : ∀ m n, coord m (e n) = if m = n then 1 else 0
  expansion : ∀ x, Tendsto (fun N => ∑ n ∈ Finset.range N, coord n x • e n) atTop (𝓝 x)
  /-- The point `κ(γ) ∈ K` attached to each basis vector. -/
  κ : ℕ → K
  /-- (iv) Lipschitz functions have bounded diagonal lifts (4.1). -/
  lift : ∀ f, IsLip ρ f → ∃ T : X →L[ℂ] X, ∀ n, T (e n) = f (κ n) • e n
  /-- The Calkin map `χ = Ψ⁻¹ ∘ q_X : B(X) → C(K)`. -/
  calkin : (X →L[ℂ] X) →A[ℂ] C(K, ℂ)
  /-- (iv) `q_X(f̂) = Ψ(f)`. -/
  calkin_lift : ∀ f, IsLip ρ f → ∀ T : X →L[ℂ] X, (∀ n, T (e n) = f (κ n) • e n) → calkin T = f
  /-- (iii) `Ψ` is onto. -/
  calkin_surjective : Function.Surjective calkin
  /-- (iii) the kernel of `χ` is `K(X)`. -/
  calkin_eq_zero_iff : ∀ T : X →L[ℂ] X, calkin T = 0 ↔ IsCompactOperator T
  /-- (ii) every operator is diagonal plus compact. -/
  diagonal_add_compact : ∀ T : X →L[ℂ] X, ∃ D : X →L[ℂ] X, IsDiagonal e D ∧
    IsCompactOperator (T - D)

namespace MotakisRealisation

variable {ρ : K → K → ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (R : MotakisRealisation K ρ X)

theorem dense_span : Dense (Submodule.span ℂ (range R.e) : Set X) := by
  intro x
  refine mem_closure_of_tendsto (R.expansion x) (Eventually.of_forall fun N => ?_)
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Operators agreeing on the basis are equal. -/
theorem ext_basis {S T : X →L[ℂ] X} (h : ∀ n, S (R.e n) = T (R.e n)) : S = T :=
  ContinuousLinearMap.ext_on R.dense_span (by rintro _ ⟨n, rfl⟩; exact h n)

/-- The lift `f̂` of a Lipschitz function. -/
def hat (f : C(K, ℂ)) (hf : IsLip ρ f) : X →L[ℂ] X := Classical.choose (R.lift f hf)

theorem hat_e (f : C(K, ℂ)) (hf : IsLip ρ f) (n : ℕ) : R.hat f hf (R.e n) = f (R.κ n) • R.e n :=
  Classical.choose_spec (R.lift f hf) n

theorem calkin_hat (f : C(K, ℂ)) (hf : IsLip ρ f) : R.calkin (R.hat f hf) = f :=
  R.calkin_lift f hf _ (R.hat_e f hf)

theorem hat_eq_of {f : C(K, ℂ)} (hf : IsLip ρ f) {T : X →L[ℂ] X}
    (hT : ∀ n, T (R.e n) = f (R.κ n) • R.e n) : R.hat f hf = T :=
  R.ext_basis fun n => by rw [R.hat_e, hT]

/-- **The lift `f ↦ f̂` is a unital algebra homomorphism `Lip(K, ρ) → B(X)`** (Theorem 4.1(iv)). -/
def hatHom : lipSub ρ →ₐ[ℂ] (X →L[ℂ] X) where
  toFun f := R.hat f (mem_lipSub.1 f.2)
  map_one' := R.hat_eq_of _ fun n => by simp
  map_mul' f g := R.hat_eq_of _ fun n => by
    change R.hat f (mem_lipSub.1 f.2) (R.hat g (mem_lipSub.1 g.2) (R.e n)) = _
    rw [R.hat_e g, map_smul, R.hat_e f, smul_smul]
    simp [mul_comm]
  map_zero' := R.hat_eq_of _ fun n => by simp
  map_add' f g := R.hat_eq_of _ fun n => by
    change R.hat f (mem_lipSub.1 f.2) (R.e n) + R.hat g (mem_lipSub.1 g.2) (R.e n) = _
    rw [R.hat_e f, R.hat_e g]
    simp [add_smul]
  commutes' z := R.hat_eq_of _ fun n => by
    simp [Algebra.algebraMap_eq_smul_one]

theorem hatHom_e (f : lipSub ρ) (n : ℕ) : R.hatHom f (R.e n) = (f : C(K, ℂ)) (R.κ n) • R.e n :=
  R.hat_e _ (mem_lipSub.1 f.2) n

theorem hatHom_apply (f : lipSub ρ) : R.hatHom f = R.hat f (mem_lipSub.1 f.2) := rfl

theorem calkin_hatHom (f : lipSub ρ) : R.calkin (R.hatHom f) = f :=
  R.calkin_hat _ (mem_lipSub.1 f.2)

end MotakisRealisation

/-! ### Exponentials of diagonal operators -/

section Exp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem pow_apply_of_eigen {T : X →L[ℂ] X} {v : X} {μ : ℂ} (h : T v = μ • v) (n : ℕ) :
    (T ^ n) v = μ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change T ((T ^ n) v) = _
    rw [ih, map_smul, h, smul_smul, pow_succ]

/-- If `Tv = μv`, then `exp(T)v = e^μ v`. -/
theorem exp_apply_of_eigen {T : X →L[ℂ] X} {v : X} {μ : ℂ} (h : T v = μ • v) :
    NormedSpace.exp T v = Complex.exp μ • v := by
  rw [NormedSpace.exp_eq_tsum ℂ, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  have hs : Summable fun n : ℕ => ((n.factorial : ℂ)⁻¹) • T ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) T
  have := (ContinuousLinearMap.apply ℂ X v).map_tsum hs
  simp only [ContinuousLinearMap.apply_apply] at this
  rw [this]
  simp only [smul_apply, pow_apply_of_eigen h, smul_smul]
  rw [← (NormedSpace.expSeries_summable' (𝕂 := ℂ) μ).tsum_smul_const]
  simp only [smul_eq_mul]

end Exp

namespace MotakisRealisation

variable {ρ : K → K → ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (R : MotakisRealisation K ρ X)

/-- **Lemma 4.5 (diagonal case).** `exp(f̂) = (e^f)^` when both `f` and `e^f` are Lipschitz. -/
theorem exp_hat {f g : C(K, ℂ)} (hf : IsLip ρ f) (hg : IsLip ρ g)
    (hfg : ∀ x, g x = Complex.exp (f x)) : NormedSpace.exp (R.hat f hf) = R.hat g hg :=
  R.ext_basis fun n => by rw [exp_apply_of_eigen (R.hat_e f hf n), R.hat_e, hfg]

end MotakisRealisation

end TwistingExp
