-- corrects: oeis-a173526
import Mathlib

/-!
Joerg Arndt's fixed point conjecture, https://oeis.org/A173526.
Stream index n represents OEIS position n + 1. The image of each finite
prefix must be exactly the corresponding prefix of the same stream.
-/
namespace OMA.S_oeis_a173526_c2

def a (n : ℕ) : ℕ := 1 + (Nat.digits 6 n).sum

def prefixWord (u : ℕ → ℕ) (k : ℕ) : List ℕ := (List.range k).map u

def morphism (w : List ℕ) : List ℕ :=
  w.flatMap fun j => (List.range 6).map (j + ·)

/-- A173526 is the unique infinite fixed word beginning with 1. -/
theorem main : ∀ u : ℕ → ℕ,
    (u 0 = 1 ∧ ∀ k, morphism (prefixWord u k) = prefixWord u (6 * k)) ↔
      u = a := by sorry

end OMA.S_oeis_a173526_c2
