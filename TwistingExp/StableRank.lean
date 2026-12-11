/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bence Horváth, Tomasz Kania
-/
module

public import TwistingExp.Stabilisation
public import TwistingExp.Theorem51
public import Mathlib.Data.ENat.Lattice

/-!
# Topological stable rank (Section 6, partly)

For a topological ring `A`,

* `Lg m A` (`Rg m A`) are the left (right) unimodular `m`-tuples, `∑ cᵢ aᵢ = 1` (`∑ aᵢ cᵢ = 1`);
* `ltsr A` (`rtsr A`) is the least `m ≥ 1` with `Lg m A` (`Rg m A`) dense, or `⊤`.

Proved here:

* the Monotonicity Remark (`dense_Lg_mono`, `dense_Rg_mono`): density at level `m` gives
  density at every level `k ≥ m`, so `ltsr A ≤ m ↔ Lg m A` is dense;
* **Lemma 6.3** (`ltsr_le_of_denseRange`): `ltsr B ≤ ltsr A` (likewise `rtsr`) for a continuous
  unital homomorphism `A → B` with dense range, in particular for quotient maps;
* the lower bound in **Theorem A**: for the operators of Theorem 5.1,
  `2 ≤ ltsr B(E)` and `2 ≤ rtsr B(E)` (`theoremA_lower_bound`). By Murphy's lemma (7.5), density
  of `Inv(B(E))` would force exponential-spectral commutativity; Rieffel's Proposition 3.1
  (Lemma 6.2, the hypothesis `RieffelProp31`) identifies stable rank one with that density.

The upper bound `ltsr B(Xⁿ) ≤ ⌈⌊dim K/2⌋/n⌉ + 1` (Propositions 6.11, 6.12, Theorem 6.13 and
Corollary 6.14) is not formalised; see the README.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TwistingExp

variable (A : Type*) [Ring A] [TopologicalSpace A]

/-- Left unimodular `m`-tuples: `Aa₁ + ⋯ + Aaₘ = A`. -/
def Lg (m : ℕ) : Set (Fin m → A) := {a | ∃ c : Fin m → A, ∑ i, c i * a i = 1}

/-- Right unimodular `m`-tuples: `a₁A + ⋯ + aₘA = A`. -/
def Rg (m : ℕ) : Set (Fin m → A) := {a | ∃ c : Fin m → A, ∑ i, a i * c i = 1}

/-- The **left topological stable rank**. -/
def ltsr : ℕ∞ := ⨅ (m : ℕ) (_ : 1 ≤ m ∧ Dense (Lg A m)), (m : ℕ∞)

/-- The **right topological stable rank**. -/
def rtsr : ℕ∞ := ⨅ (m : ℕ) (_ : 1 ≤ m ∧ Dense (Rg A m)), (m : ℕ∞)

variable {A}

/-- Padding a tuple by the last coordinates of `a`. -/
def pad {m k : ℕ} (a : Fin k → A) (b : Fin m → A) : Fin k → A :=
  fun i => if hi : i.val < m then b ⟨i, hi⟩ else a i

omit [Ring A] in
theorem continuous_pad {m k : ℕ} (a : Fin k → A) : Continuous (pad (m := m) a) := by
  refine continuous_pi fun i => ?_
  unfold pad
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

omit [Ring A] [TopologicalSpace A] in
theorem pad_restrict {m k : ℕ} (h : m ≤ k) (a : Fin k → A) :
    pad a (fun j => a (Fin.castLE h j)) = a := by
  funext i
  unfold pad
  split_ifs <;> rfl

/-- **Monotonicity Remark.** -/
theorem dense_Lg_mono {m k : ℕ} (h : m ≤ k) (hd : Dense (Lg A m)) : Dense (Lg A k) := by
  intro a
  have h1 : (fun j => a (Fin.castLE h j)) ∈ closure (Lg A m) := hd _
  have h2 := image_closure_subset_closure_image (continuous_pad a) ⟨_, h1, pad_restrict h a⟩
  refine closure_mono ?_ h2
  rintro _ ⟨b, ⟨c, hc⟩, rfl⟩
  refine ⟨pad (fun _ => 0) c, ?_⟩
  rw [← hc]
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  · rintro i hi
    have : ¬ i.val < m := fun hlt => hi ⟨⟨i, hlt⟩, rfl⟩
    simp [pad, this]
  · intro j
    simp [pad]

/-- **Monotonicity Remark** (right version). -/
theorem dense_Rg_mono {m k : ℕ} (h : m ≤ k) (hd : Dense (Rg A m)) : Dense (Rg A k) := by
  intro a
  have h1 : (fun j => a (Fin.castLE h j)) ∈ closure (Rg A m) := hd _
  have h2 := image_closure_subset_closure_image (continuous_pad a) ⟨_, h1, pad_restrict h a⟩
  refine closure_mono ?_ h2
  rintro _ ⟨b, ⟨c, hc⟩, rfl⟩
  refine ⟨pad (fun _ => 0) c, ?_⟩
  rw [← hc]
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  · rintro i hi
    have : ¬ i.val < m := fun hlt => hi ⟨⟨i, hlt⟩, rfl⟩
    simp [pad, this]
  · intro j
    simp [pad]

theorem ltsr_le_iff {m : ℕ} (hm : 1 ≤ m) : ltsr A ≤ m ↔ Dense (Lg A m) := by
  constructor
  · intro h
    by_contra hd
    have : (m : ℕ∞) < ltsr A := by
      refine lt_of_lt_of_le ?_ (le_iInf₂ fun k hk => ?_ : (m + 1 : ℕ∞) ≤ ltsr A)
      · exact_mod_cast Nat.lt_succ_self m
      · by_contra hlt
        push Not at hlt
        have hkm : k ≤ m := by exact_mod_cast Order.le_of_lt_add_one hlt
        exact hd (dense_Lg_mono hkm hk.2)
    exact absurd h (not_le.2 this)
  · intro hd
    exact iInf₂_le m ⟨hm, hd⟩

theorem rtsr_le_iff {m : ℕ} (hm : 1 ≤ m) : rtsr A ≤ m ↔ Dense (Rg A m) := by
  constructor
  · intro h
    by_contra hd
    have : (m : ℕ∞) < rtsr A := by
      refine lt_of_lt_of_le ?_ (le_iInf₂ fun k hk => ?_ : (m + 1 : ℕ∞) ≤ rtsr A)
      · exact_mod_cast Nat.lt_succ_self m
      · by_contra hlt
        push Not at hlt
        have hkm : k ≤ m := by exact_mod_cast Order.le_of_lt_add_one hlt
        exact hd (dense_Rg_mono hkm hk.2)
    exact absurd h (not_le.2 this)
  · intro hd
    exact iInf₂_le m ⟨hm, hd⟩

theorem one_le_ltsr : 1 ≤ ltsr A :=
  le_iInf₂ fun m hm => by exact_mod_cast hm.1

theorem one_le_rtsr : 1 ≤ rtsr A :=
  le_iInf₂ fun m hm => by exact_mod_cast hm.1

/-! ### Lemma 6.3 -/

variable {B : Type*} [Ring B] [TopologicalSpace B]

theorem dense_Lg_of_denseRange (θ : A →+* B) (hθ : Continuous θ) (hd : DenseRange θ) {m : ℕ}
    (hA : Dense (Lg A m)) : Dense (Lg B m) := by
  have hΘ : DenseRange fun a : Fin m → A => fun i => θ (a i) := by
    have : DenseRange (Pi.map fun _ : Fin m => θ) := DenseRange.piMap fun _ => hd
    exact this
  refine (hΘ.dense_image (continuous_pi fun i => hθ.comp (continuous_apply i)) hA).mono ?_
  rintro _ ⟨a, ⟨c, hc⟩, rfl⟩
  exact ⟨fun i => θ (c i), by rw [← map_one θ, ← hc, map_sum]; simp [map_mul]⟩

theorem dense_Rg_of_denseRange (θ : A →+* B) (hθ : Continuous θ) (hd : DenseRange θ) {m : ℕ}
    (hA : Dense (Rg A m)) : Dense (Rg B m) := by
  have hΘ : DenseRange fun a : Fin m → A => fun i => θ (a i) := by
    have : DenseRange (Pi.map fun _ : Fin m => θ) := DenseRange.piMap fun _ => hd
    exact this
  refine (hΘ.dense_image (continuous_pi fun i => hθ.comp (continuous_apply i)) hA).mono ?_
  rintro _ ⟨a, ⟨c, hc⟩, rfl⟩
  exact ⟨fun i => θ (c i), by rw [← map_one θ, ← hc, map_sum]; simp [map_mul]⟩

/-- **Lemma 6.3.** For a continuous unital homomorphism with dense range (e.g. a quotient map),
`ltsr B ≤ ltsr A`. -/
theorem ltsr_le_of_denseRange (θ : A →+* B) (hθ : Continuous θ) (hd : DenseRange θ) :
    ltsr B ≤ ltsr A :=
  le_iInf₂ fun m hm => iInf₂_le m ⟨hm.1, dense_Lg_of_denseRange θ hθ hd hm.2⟩

/-- **Lemma 6.3** (right version). -/
theorem rtsr_le_of_denseRange (θ : A →+* B) (hθ : Continuous θ) (hd : DenseRange θ) :
    rtsr B ≤ rtsr A :=
  le_iInf₂ fun m hm => iInf₂_le m ⟨hm.1, dense_Rg_of_denseRange θ hθ hd hm.2⟩

/-! ### Stable rank one and the lower bound in Theorem A -/

/-- **[Rieffel, Proposition 3.1]** (Lemma 6.2): in a complex unital Banach algebra, if the
left- or right-invertible elements are dense, then the invertible elements are dense. -/
def RieffelProp31 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    (ltsr A = 1 ∨ rtsr A = 1) → Dense {x : A | IsUnit x}

/-- **Corollary 7.6.** If `ltsr(A) = 1` or `rtsr(A) = 1`, the exponential spectrum of `A` is
commutative away from zero. -/
theorem corollary_7_6_tsr (hR : RieffelProp31) {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (h : ltsr A = 1 ∨ rtsr A = 1) (a b : A) :
    expSpectrum A (a * b) \ {0} = expSpectrum A (b * a) \ {0} :=
  corollary_7_6 (hR A h) a b

/-- **Theorem A, the exponential-spectral part together with the lower stable-rank bound.**
For the operators of Theorem 5.1, `2 ≤ ltsr B(E)` and `2 ≤ rtsr B(E)`; stable rank two is the
first possible value. -/
theorem theoremA_lower (hM : MotakisTheorem S4) (hH : HopfSuspensionEssential)
    (hR : RieffelProp31) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (S T : (X × X) →L[ℂ] (X × X)),
      (1 / 2 : ℂ) ∈ expSpectrum ((X × X) →L[ℂ] (X × X)) (S * T) ∧
      (1 / 2 : ℂ) ∉ expSpectrum ((X × X) →L[ℂ] (X × X)) (T * S) ∧
      ¬ Dense {x : (X × X) →L[ℂ] (X × X) | IsUnit x} ∧
      2 ≤ ltsr ((X × X) →L[ℂ] (X × X)) ∧ 2 ≤ rtsr ((X × X) →L[ℂ] (X × X)) := by
  obtain ⟨X, i1, i2, i3, S, T, h1, h2⟩ := theorem_5_1 hM hH
  have hne : expSpectrum ((X × X) →L[ℂ] (X × X)) (S * T) \ {0} ≠
      expSpectrum ((X × X) →L[ℂ] (X × X)) (T * S) \ {0} := fun h => h2 (by
    have : (1 / 2 : ℂ) ∈ expSpectrum _ (S * T) \ {0} := ⟨h1, by norm_num⟩
    rw [h] at this; exact this.1)
  have hnd : ¬ Dense {x : (X × X) →L[ℂ] (X × X) | IsUnit x} := fun hd =>
    hne (corollary_7_6 hd S T)
  refine ⟨X, i1, i2, i3, S, T, h1, h2, hnd, ?_, ?_⟩
  · have := Order.add_one_le_of_lt (lt_of_le_of_ne one_le_ltsr fun h => hnd (hR _ (Or.inl h.symm)))
    simpa [one_add_one_eq_two] using this
  · have := Order.add_one_le_of_lt (lt_of_le_of_ne one_le_rtsr fun h => hnd (hR _ (Or.inr h.symm)))
    simpa [one_add_one_eq_two] using this

end TwistingExp
