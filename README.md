# Twisting exponential spectra — Lean 4 formalisation

[![Lean Action CI](https://github.com/tomaszkania/twisting-exponential-spectra/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tomaszkania/twisting-exponential-spectra/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 / Mathlib formalisation of

> **Bence Horváth and Tomasz Kania**, *Twisting exponential spectra*,
> [arXiv:2609.05362](https://arxiv.org/abs/2609.05362).

For a complex unital Banach algebra `A`, `Inv₀(A)` is the connected component of `1` in the
invertible group. The **exponential spectrum** of `a ∈ A` is
`ε_A(a) = {λ ∈ ℂ : λ1 − a ∉ Inv₀(A)}`. Klaja and Ransford asked whether
`ε(ab) \ {0} = ε(ba) \ {0}` can fail in an algebra of bounded operators (their Question 4.2).
The paper answers yes:

> **Theorem 5.1.** There are a Motakis realisation `X` over `S⁴` and operators `S, T` on
> `E = X ⊕ X` such that `1/2 ∈ ε_{B(E)}(ST)` and `1/2 ∉ ε_{B(E)}(TS)`.

```lean
theorem theorem_5_1 (hM : MotakisTheorem S4) (hH : HopfSuspensionEssential) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (S T : (X × X) →L[ℂ] (X × X)),
      (1 / 2 : ℂ) ∈ expSpectrum ((X × X) →L[ℂ] (X × X)) (S * T) ∧
        (1 / 2 : ℂ) ∉ expSpectrum ((X × X) →L[ℂ] (X × X)) (T * S)

theorem theoremA_lower (hM : MotakisTheorem S4) (hH : HopfSuspensionEssential)
    (hR : RieffelProp31) :
    ∃ X ... (S T : (X × X) →L[ℂ] (X × X)),
      (1 / 2 : ℂ) ∈ expSpectrum _ (S * T) ∧ (1 / 2 : ℂ) ∉ expSpectrum _ (T * S) ∧
      ¬ Dense {x | IsUnit x} ∧ 2 ≤ ltsr ((X × X) →L[ℂ] (X × X)) ∧ 2 ≤ rtsr (...)
```

## Results quoted in the paper (named hypotheses)

These enter as named `Prop` hypotheses, never as axioms:

| Hypothesis | Statement | Source |
|---|---|---|
| `HopfSuspensionEssential` | the suspended Hopf map `Eh : S⁴ → S³` of formula (3.8) is not null-homotopic, that is, it represents the non-zero element of `π₄(S³) ≅ ℤ/2` | Hopf; Freudenthal |
| `MotakisTheorem K` | admissible auxiliary data (condition (M) and the metric (4.3)) yield a Motakis realisation over `K` | Motakis, JAMS 37 (2024) |
| `RieffelProp31` | `ltsr(A) = 1` or `rtsr(A) = 1` implies that `Inv(A)` is dense (Lemma 6.2) | Rieffel, Prop. 3.1 |

A **Motakis realisation** (`MotakisRealisation K ρ X`) records the conclusions (ii)–(iv) of
Theorem 4.1:

* a Schauder basis `(eₙ)` with its coordinate functionals;
* points `κ(n) ∈ K`, such that every `ρ`-Lipschitz `f` has a bounded diagonal lift
  `f̂ eₙ = f(κ n) eₙ`;
* the Calkin map `χ = Ψ⁻¹ ∘ q_X : B(X) → C(K)`. It is a continuous unital algebra homomorphism,
  it is onto, its kernel is `K(X)`, and `χ(f̂) = f`;
* every operator is diagonal plus compact.

`MotakisTheorem` asserts the existence of such an `X` for Motakis' own metric `ρ`, written out
in `Metric.lean`.

Everything else is proved, with no `sorry` and no axioms beyond Lean's standard ones (`propext`,
`Classical.choice`, `Quot.sound`). Run `lake env lean scripts/CheckAxioms.lean` to check.

## Contents

| Paper | Lean | File |
|---|---|---|
| `Inv₀(A)`, `ε_A(a)` | `Inv0`, `expSpectrum` | `Inv0.lean` |
| Lemma 2.1 (exponentials lie in `Inv₀`); paths for Banach algebras | `Inv0.exp_mem`, `Inv0.prod_exp_mem`, `Inv0.exists_path`, `Inv0.mem_of_path` | `Inv0.lean` |
| Lemma 2.2(i) | `Inv0.map_ringHom_mem`, `Inv0.map_mem`, `Inv0.not_mem_of_map` | `Inv0.lean` |
| Lemma 2.3 | `mem_inv0_continuousMap_iff` | `ContinuousFunctions.lean` |
| Lemma 2.4 | `Inv0.algebraMap_mem`, `Inv0.smul_mem_iff` | `Inv0.lean` |
| Lemma 2.5 (Jacobson) | `jacobson_inverse`, `isUnit_one_sub_mul_comm` | `Inv0.lean` |
| `C(K, M₂(ℂ))` and `Mₙ(C(K)) → C(K, Mₙ(ℂ))` | `Mat`, `toMat`, `ofMat` | `Matrices.lean` |
| The spheres, `Eh` (3.8) | `S4`, `S3`, `Eh`, `normaliseMap` | `Spheres.lean` |
| (3.1)–(3.5), (3.6), (3.7) | `KR.a`, `KR.b`, `KR.c`, `KR.d`, `KR.dE_eq`, `KR.pc_apply`, `KR.t_mul_im_f_nonneg`, `KR.f_eq_Eh_of_t_eq_zero` | `KlajaRansford.lean` |
| `φ(t) = exp(i(π − 4 arctan t))` (3.4) | `KR.key_identity` | `KlajaRansford.lean` |
| Proposition 3.1 | `KR.prop_3_1` (`KR.isUnit_c`, `KR.c_not_mem`, `KR.d_mem`, `KR.homotopyFEh`) | `KlajaRansford.lean` |
| Theorem 4.1 (ii)–(iv) | `MotakisRealisation` | `Motakis.lean` |
| `f ↦ f̂` is a unital algebra homomorphism on `Lip(K, ρ)` | `lipSub`, `MotakisRealisation.hatHom` | `Motakis.lean` |
| Lemma 4.5, diagonal case: `exp(f̂) = (e^f)^` | `MotakisRealisation.exp_hat`, `exp_apply_of_eigen` | `Motakis.lean` |
| (4.2), (4.3), condition (M) | `Uset`, `motakisRho`, `IsQiLinear` | `Metric.lean` |
| Theorem 4.1(i) and the prescribed-family form | `norm_sub_le_rho`, `theorem_4_1` | `Metric.lean` |
| `B(X ⊕ X) ≅ M₂(B(X))` | `blk`, `ent`, `entHom`, `blk_diag_mem` | `Blocks.lean` |
| `Q(E) ≅ M₂(Q(X)) ≅ C(S⁴, M₂(ℂ))` via the Calkin map | `Θ`, `continuous_Θ`, `Θ_blk_hat` | `Counterexample.lean` |
| Theorem 5.1 | `one_sub_two_ST_not_mem`, `one_sub_two_TS_mem`, `separation`, `theorem_5_1`, `expSpectrum_ne` | `Counterexample.lean`, `Theorem51.lean` |
| `Lg`, `Rg`, `ltsr`, `rtsr`; Monotonicity Remark | `Lg`, `Rg`, `ltsr`, `rtsr`, `dense_Lg_mono`, `ltsr_le_iff` | `StableRank.lean` |
| Lemma 6.3 | `ltsr_le_of_denseRange`, `rtsr_le_of_denseRange` | `StableRank.lean` |
| Theorem A, lower bound `ltsr, rtsr ≥ 2` | `theoremA_lower` | `StableRank.lean` |
| Lemma 7.1 | `lemma_7_1` | `Stabilisation.lean` |
| Proposition 7.3 | `jacobsonPart_subset_ker`, `prop_7_3` | `Stabilisation.lean` |
| Corollary 7.4 | `corollary_7_4` | `Stabilisation.lean` |
| Lemma 7.5 (Murphy), Corollary 7.6 | `lemma_7_5`, `corollary_7_6`, `corollary_7_6_tsr` | `Stabilisation.lean`, `StableRank.lean` |

### Departures from the paper

* **Models.** `S⁴ = {(z₀, z₁, t) ∈ ℂ² × ℝ : |z₀|² + |z₁|² + t² = 1}`, as in the paper, and
  `S³ = {(w₀, w₁) : |w₀|² + |w₁|² = 1}`. `M₂(ℂ)` is the Banach algebra of operators on `ℂ²`.
  `E = X ⊕ X` is the product `X × X` with the maximum norm.
* **The Calkin algebra.** Rather than forming the quotient `B(X)/K(X)`, a realisation carries
  `χ = Ψ⁻¹ ∘ q_X : B(X) → C(K)` with kernel `K(X)`. The identification
  `Q(E) ≅ C(S⁴, M₂(ℂ))` used in Theorem 5.1 is realised by the continuous unital homomorphism
  `Θ(T) = (χ(πᵢ T ιⱼ))ᵢⱼ`. Only "continuous, unital, multiplicative" is needed.
* **`I − 2TS ∈ Inv₀`.** The function `φ = e^{iθ}` is automatically Lipschitz, because it is the
  `(1,1)`-entry of `I − 2ba` and the entries of `a, b` are Lipschitz. The identity
  `(e^{iθ})^ = exp(iθ̂)` is checked on the basis, which is the diagonal case of Lemma 4.5.
  Then `I − 2TS = diag(exp(iθ̂), I)`.
* **Theorem 4.1.** The Lipschitz estimate for `P ⊆ A`, and the choice
  `A = span_{ℚ+iℚ}(D ∪ P ∪ {1})`, are proved. The metric `ρ` of (4.3) is defined explicitly and
  handed to `MotakisTheorem`. The verification that `ρ` is a compatible metric, which uses
  compactness of `Uₙ`, belongs to Motakis' construction and is not formalised. The enumeration
  `φ` is indexed from `0`, and `Uₙ` uses `φ₀, …, φ_{n−1}`.
* **Index group.** `[u] ∈ ker s_A` is phrased as `diag(u, 1) ∈ Inv₀(M₂(A))`, and `[u] ≠ 1` as
  `u ∉ Inv₀(A)`. Section 7 is proved for topological rings (Murphy's lemma for Banach
  algebras).

### Not formalised

* Lemma 2.1 (the inclusion `Inv₀ ⊆` products of exponentials) and Lemma 2.2(ii);
  Remark 3.2; Lemma 4.4; Lemma 4.5 for non-diagonal matrices;
* the upper bounds of Section 6: Lemma 6.1, Proposition 6.4 – Lemma 6.10, Propositions 6.11 and
  6.12, Theorem 6.13 and Corollaries 6.14 and 6.16. Hence Theorem B and the equalities
  `ltsr B(E) = rtsr B(E) = 2` in Theorem A are not formalised; only the lower bound `≥ 2` is;
* the discussion of `I(C(S⁴, M₂(ℂ))) ≅ ℤ/2` after Corollary 7.6;
* Section 8 (the block Fredholm index), whose Fredholm theory is not in Mathlib, and the
  questions in Section 9.

## Building

```bash
lake exe cache get   # optional: download prebuilt Mathlib
lake build
lake env lean scripts/CheckAxioms.lean
```

The project uses Lean `v4.36.0` and Mathlib `v4.36.0`.

## Licence

Apache 2.0. See `LICENSE`.
