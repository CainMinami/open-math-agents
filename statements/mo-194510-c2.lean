-- corrects: mo-194510
import Mathlib

/-!
Highest (short) roots and commutation relations in (twisted) DAHA,
https://mathoverflow.net/questions/194510
Credit: @pankajarm
Type A_{n+1}, realised in the symmetric group on the letters 0, …, n+1 (as permutations of ℕ
fixing the other letters); the simple reflection s_i swaps i and i+1 and the highest root is
e₀ − e_{n+1}, whose reflection swaps 0 and n+1. We prove that s_n ⋯ s_1 s_0 s_1 ⋯ s_n equals
that reflection and is reduced: every word in the simple reflections (any indices) giving it
has at least 2n+1 letters. For n > 0 it contains s_0 once and s_n twice, the simple roots not
orthogonal to the highest root. This is a partial answer: the other types, highest short
roots and the DAHA commutation relation are not covered.
-/

namespace OMA.S_mo_194510_c2

def simple (i : ℕ) : Equiv.Perm ℕ := Equiv.swap i (i + 1)

def evaluate (w : List ℕ) : Equiv.Perm ℕ := (w.map simple).prod

/-- `word n = [n, n-1, …, 1, 0, 1, …, n]`. -/
def word : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => (n + 1) :: (word n ++ [n + 1])

theorem main : ∀ n : ℕ,
    (∀ i ∈ word n, i ≤ n) ∧
    evaluate (word n) = Equiv.swap 0 (n + 1) ∧
    (word n).length = 2 * n + 1 ∧
    (∀ w : List ℕ, evaluate w = Equiv.swap 0 (n + 1) → 2 * n + 1 ≤ w.length) ∧
    (0 < n → (word n).count 0 = 1 ∧ (word n).count n = 2) := by
  sorry

end OMA.S_mo_194510_c2
