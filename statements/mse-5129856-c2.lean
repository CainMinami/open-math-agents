-- corrects: mse-5129856
import Mathlib

/-!
# Collisions of random binary Toeplitz matrices over the integers

Source: https://math.stackexchange.com/questions/5129856

For height h and width m, the (i,j) entry is the bit on diagonal
i + (m - 1 - j). Thus the matrix uses h + m - 1 independent fair bits.
We count ordered pairs of inputs, including equal inputs, for each matrix.
All triples of bit strings are equally likely. The width is rounded down,
and both positive constants must work for every sufficiently large height.
-/

namespace OMA.S_mse_5129856_c2

def bit (b : Bool) : ℤ := if b then 1 else 0

def toeplitzMul {h m : ℕ} (d : Fin (h + m - 1) → Bool)
    (u : Fin m → Bool) (i : Fin h) : ℤ :=
  ∑ j : Fin m, bit (d ⟨i.val + j.rev.val, by omega⟩) * bit (u j)

noncomputable def collisionProbability (h m : ℕ) : ℝ :=
  (∑ d : Fin (h + m - 1) → Bool, ∑ u : Fin m → Bool,
    (((Finset.univ : Finset (Fin m → Bool)).filter fun v =>
      toeplitzMul (h := h) d v = toeplitzMul (h := h) d u).card : ℝ)) /
    (2 : ℝ) ^ (h + m - 1 + 2 * m)

theorem main :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      collisionProbability h ⌊α * h * Real.log h⌋₊ ≤
        (2 : ℝ) ^ (-(β * h * Real.log h)) := by
  sorry

end OMA.S_mse_5129856_c2
