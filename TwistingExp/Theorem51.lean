/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import TwistingExp.Counterexample
public import TwistingExp.Metric

/-!
# Theorem 5.1

There are a Motakis realisation `X` over `S⁴` and `S, T ∈ B(E)`, `E = X ⊕ X`, with
`1/2 ∈ ε_{B(E)}(ST)` and `1/2 ∉ ε_{B(E)}(TS)`; in particular
`ε_{B(E)}(ST) \ {0} ≠ ε_{B(E)}(TS) \ {0}`. This answers Klaja and Ransford's Question 4.2.

The hypotheses are Motakis' theorem (`MotakisTheorem`) and the essentiality of the suspended
Hopf map (`HopfSuspensionEssential`).
-/

@[expose] public section

noncomputable section

open Set

namespace TwistingExp

open KR

/-- **Theorem 5.1.** -/
theorem theorem_5_1 (hM : MotakisTheorem S4) (hH : HopfSuspensionEssential) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (S T : (X × X) →L[ℂ] (X × X)),
      (1 / 2 : ℂ) ∈ expSpectrum ((X × X) →L[ℂ] (X × X)) (S * T) ∧
        (1 / 2 : ℂ) ∉ expSpectrum ((X × X) →L[ℂ] (X × X)) (T * S) := by
  have hPc : ({w * z0, w * z1, w * cz0, w * cz1, θ} : Set C(S4, ℂ)).Countable :=
    (Set.toFinite _).countable
  obtain ⟨ρ, hP, X, i1, i2, i3, ⟨R⟩⟩ := theorem_4_1 hM hPc
  exact ⟨X, i1, i2, i3, Sop R hP, Top R hP, separation R hP hH⟩

/-- **Theorem 5.1**, consequence: exponential-spectral commutativity away from zero fails in
`B(E)`. -/
theorem expSpectrum_ne (hM : MotakisTheorem S4) (hH : HopfSuspensionEssential) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (S T : (X × X) →L[ℂ] (X × X)),
      expSpectrum ((X × X) →L[ℂ] (X × X)) (S * T) \ {0} ≠
        expSpectrum ((X × X) →L[ℂ] (X × X)) (T * S) \ {0} := by
  obtain ⟨X, i1, i2, i3, S, T, h1, h2⟩ := theorem_5_1 hM hH
  refine ⟨X, i1, i2, i3, S, T, fun h => h2 ?_⟩
  have : (1 / 2 : ℂ) ∈ expSpectrum _ (S * T) \ {0} := ⟨h1, by norm_num⟩
  rw [h] at this
  exact this.1

end TwistingExp
