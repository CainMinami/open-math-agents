-- corrects: mo-392341
import Mathlib

namespace OMA.S_mo_392341_c2

/-! For rational input use positive common denominators in each row, including
the right hand side, and encode the resulting integer inequalities.
We count dense binary magnitude digits (one even for zero) and one sign bit
per entry. Framing and dimensions can be included in the budget L.
The coordinate inequalities express the infinity norm bound. -/

def bits (z : ℤ) : ℕ := z.natAbs.log2 + 2

def lengthBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : ℕ :=
  ∑ i, (bits (b i) + ∑ j, bits (A i j))

def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x : Fin n → ℤ) : Prop := ∀ i, (∑ j, A i j * x j) ≤ b i

def noRay {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ d, feasible A 0 d → d = 0

def bound (n H : ℕ) : ℕ := (2 * n * H + 1) * ((2 * n * H + 1) ^ n * (H + 1))

theorem main :
    (∀ (m n L : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      lengthBits A b ≤ L → (∃ x, feasible A b x) →
      ((∀ x, feasible A b x → ∀ j, |x j| ≤ (bound n (2^L) : ℤ)) ↔
        noRay A)) ∧
    (∀ (f : ℕ → ℕ) (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      noRay A → (∀ i j, (A i j).natAbs ≤ f n) → (∀ i, (b i).natAbs ≤ f n) →
      ∀ x, feasible A b x → ∀ j, |x j| ≤ (bound n (f n) : ℤ)) ∧
    (∀ B : ℤ, ∃ (A : Matrix (Fin 2) (Fin 1) ℤ) (b : Fin 2 → ℤ) (x : Fin 1 → ℤ),
      (∀ y, feasible A b y ↔ y = x) ∧ B < |x 0|) := by sorry

end OMA.S_mo_392341_c2
