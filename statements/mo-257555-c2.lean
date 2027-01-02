-- corrects: mo-257555
import Mathlib

/-!
A random recursive forest interpretation of the k-central binomial coefficients.
Each vertex chooses a parent among itself and earlier vertices, with a loop
marking a root. Under the uniform law on these forests, c(n,k) is the expected
number of ordered pairs of k-letter words agreeing at every root.
The equality clears both denominators to express the expectation exactly.
Source https://mathoverflow.net/questions/257555
-/

namespace OMA.S_mo_257555_c2

open Finset

abbrev Forest (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

def WordPairs (k : ℕ) {n : ℕ} (f : Forest n) :=
  { w : Fin n → Fin k × Fin k //
    ∀ i, (f i).val = i.val → (w i).1 = (w i).2 }

theorem main : ∀ k n : ℕ, 0 < k →
    (∑ f : Forest n, Nat.card (WordPairs k f)) * n.factorial =
      Fintype.card (Forest n) * (k^n * ∏ m ∈ range n, (1+k*m)) := by
  sorry

end OMA.S_mo_257555_c2
