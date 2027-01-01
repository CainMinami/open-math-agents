-- corrects: mo-432553
import Mathlib

/-!
MathOverflow 432553. We use open balls with ambient centers. Thresholds
also handle infinite covering and packing numbers. Entropy is measured in
whole bits (ceiling of log base two for nonempty sets). Width uses the
strict cut of the infimum of uniform errors over spans of at most n vectors.
For a PDE solution semigroup we study uniform convergence on the initial
data at a fixed positive time. A b-bit method may return at most 2^b
distinct states. Existence is information-theoretic, with no cost model
for computing the encoder.
-/

namespace OMA.S_mo_432553_c2

open Filter Topology

variable {X : Type} [MetricSpace X]

def Net (M : Set X) (e : ℝ) (F : Finset X) : Prop :=
  ∀ x ∈ M, ∃ y ∈ F, dist x y < e

def CoverLE (M : Set X) (e : ℝ) (k : ℕ) : Prop :=
  ∃ F : Finset X, F.card ≤ k ∧ Net M e F

def CapacityLE (M : Set X) (e : ℝ) (k : ℕ) : Prop :=
  ∀ F : Finset X, (↑F : Set X) ⊆ M →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → e ≤ dist x y) → F.card ≤ k

def EntropyLE (M : Set X) (e : ℝ) (b : ℕ) : Prop :=
  CoverLE M e (2 ^ b)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def WidthLT (M : Set E) (n : ℕ) (e : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < e ∧ ∃ F : Finset E, F.card ≤ n ∧
    ∀ x ∈ M, ∃ y ∈ Submodule.span ℝ (↑F : Set E), dist x y < r

def Flow (S : ℝ → E → E) : Prop :=
  ContinuousOn (fun p : ℝ × E => S p.1 p.2) {p | 0 ≤ p.1} ∧
  (∀ x, S 0 x = x) ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s+t) x = S s (S t x)

def Budget (C : Set E) (A : E → E) (b : ℕ) : Prop :=
  ∃ F : Finset E, F.card ≤ 2 ^ b ∧ ∀ x ∈ C, A x ∈ F

def Accurate (C : Set E) (f A : E → E) (e : ℝ) : Prop :=
  ∀ x ∈ C, dist (f x) (A x) < e

def Converges (C : Set E) (f : E → E) (A : ℕ → E → E) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, Accurate C f (A j) e

theorem main :
    (∀ (Y : Type) [MetricSpace Y] (M : Set Y) (e : ℝ), 0 < e → ∀ k : ℕ,
      (CoverLE M e k → CapacityLE M (2*e) k) ∧
      (CapacityLE M e k → CoverLE M e k)) ∧
    (∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (M : Set Y) (e : ℝ), 0 < e → ∀ b : ℕ, EntropyLE M e b →
      ∀ d : ℝ, e < d → WidthLT M (2^b) d) ∧
    (∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (M : Set Y) (n : ℕ) (e R : ℝ), WidthLT M n e → (∀ x ∈ M, ‖x‖ ≤ R) →
      ∃ F : Finset Y, F.card ≤ n ∧ ∀ (d : ℝ) (k : ℕ),
        CoverLE {y ∈ Submodule.span ℝ (↑F : Set Y) | ‖y‖ ≤ R + e} d k →
        CoverLE M (e+d) k) ∧
    (∀ b : ℕ, ∃ M : Set ℝ, M.Finite ∧ (∀ e : ℝ, 0 < e → WidthLT M 1 e) ∧
      ¬ EntropyLE M 1 b) ∧
    (∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [Nontrivial Y] (S : ℝ → Y → Y), Flow S → ∀ C : Set Y, C.Nonempty →
      ∀ L U : ℝ → ℝ → ℕ,
      (∀ T : ℝ, 0 < T → ∀ e : ℝ, 0 < e →
        (∀ b, EntropyLE (S T '' C) e b → L T e ≤ b) ∧
        EntropyLE (S T '' C) e (U T e)) →
      ∀ T : ℝ, 0 < T →
      (∀ A : ℕ → Y → Y, Converges C (S T) A → ∀ e : ℝ, 0 < e →
        ∀ᶠ j in atTop, (∀ b, EntropyLE (A j '' C) e b → L T (2*e) ≤ b) ∧
          EntropyLE (A j '' C) (2*e) (U T e)) ∧
      (∀ A : ℕ → Y → Y, ∀ b : ℕ → ℕ, (∀ j, Budget C (A j) (b j)) →
        Converges C (S T) A → ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, L T e ≤ b j) ∧
      (∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) → Tendsto δ atTop (𝓝 0) →
        (∃ A : ℕ → Y → Y, (∀ j, Budget C (A j) (U T (δ j)) ∧
          Accurate C (S T) (A j) (δ j)) ∧ Converges C (S T) A) ∧
        (∃ B : ℕ → Y → Y, (∀ j, Budget C (B j) (U T (δ j))) ∧
          ¬ Converges C (S T) B))) := by sorry

end OMA.S_mo_432553_c2
