-- corrects: oeis-a173527
import Mathlib

/-!
Joerg Arndt's conjecture at https://oeis.org/A173527 is the specialization
b = 7 of this unique fixed point characterization. Position i represents
OEIS index i + 1. The prefix identity expresses equality of infinite words.
-/
namespace OMA.S_oeis_a173527_c2

def word (b i : ℕ) : ℕ := 1 + (Nat.digits b i).sum

def block (b j : ℕ) : List ℕ := (List.range b).map (fun r => j + r)

def pref (w : ℕ → ℕ) (n : ℕ) := (List.range n).map w

def Fixed (b : ℕ) (w : ℕ → ℕ) : Prop :=
  w 0 = 1 ∧ ∀ n, (pref w n).flatMap (block b) = pref w (b * n)

theorem main : Fixed 7 (word 7) ∧
    ∀ b : ℕ, 2 ≤ b → ∀ w : ℕ → ℕ, Fixed b w ↔ w = word b := by sorry

end OMA.S_oeis_a173527_c2
