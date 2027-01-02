-- corrects: mo-181224
import Mathlib

/-!
# Words in which no factor of length at least two occurs twice

Source: https://mathoverflow.net/questions/181224
Credit: @Sinity

The question: let A(n) be the number of strings over an alphabet of size n that have no substring of
length > 1 that appears more than once (A246536 in the OEIS, first values 3, 25, 1885). Occurrences may
overlap, and the empty string counts. The question asks for a combinatorial formula that is closed or
somewhat tractable, or for a function G with A(n) / G(n) -> 1.

What changed: the former edition stated an exact inclusion-exclusion formula with 3 ^ (n ^ 2) terms,
which is neither tractable nor asymptotic. This edition states the asymptotic formula
G(n) = 2 n (n!) ^ n. For comparison, the lower bound 2 n ^ 2 B(n, 2) in the question, with
B(n, 2) = (n!) ^ n / n ^ 2 de Bruijn sequences, equals 2 (n!) ^ n.

The words are counted directly from the definition in the question. Only finitely many words have
the property, because a word of length n ^ 2 + 2 has more pairs of neighbours than there are pairs of
letters. So `Set.ncard` is the number of these words and not a default value.
-/

namespace OMA.S_mo_181224_c2

/-- No factor of length at least two occurs at two different places. The places may overlap. -/
def NoRepeat {α : Type} (w : List α) : Prop :=
  ∀ i j l : ℕ, i < j → 2 ≤ l → j + l ≤ w.length → (w.drop i).take l ≠ (w.drop j).take l

/-- The number A(n) of these words over an alphabet of n letters. -/
noncomputable def wordCount (n : ℕ) : ℕ := {w : List (Fin n) | NoRepeat w}.ncard

theorem main :
    Filter.Tendsto (fun n : ℕ => (wordCount n : ℝ) / (2 * n * (n.factorial : ℝ) ^ n))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_181224_c2
