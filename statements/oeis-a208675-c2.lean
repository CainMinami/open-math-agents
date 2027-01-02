-- corrects: oeis-a208675
import Mathlib

/-!
A208675, Peter Bala's first binomial formula (2022-04-05).
https://oeis.org/A208675

Use run-length encoding with the n copies of 1 as separators. The initial
gap starts with a mandatory 0. Each subsequent gap is empty or monochromatic,
since precisely 02 and 20 are forbidden. The set s indexes the gaps after
a separator containing no 2. The other gaps each start with a mandatory 2.
A symmetric power records multiplicities of extra letters by gap, with
none denoting the initial gap. Reading gaps in order recovers the unique word.
-/

namespace OMA.S_oeis_a208675_c2

def Words (n : ℕ) :=
  Σ k : Fin (n + 1), Σ s : ↥((Finset.univ : Finset (Fin n)).powersetCard k.val),
    Sym (Option ↥s.val) (n - 1) × Sym (↥(s.valᶜ)) k.val

noncomputable def a (n : ℕ) : ℕ := if n = 0 then 1 else Nat.card (Words n)

theorem main : ∀ n : ℕ, a n = ∑ k ∈ Finset.range (n + 1),
    n.choose k * (n - 1).choose k * (n + k - 1).choose k := by sorry

end OMA.S_oeis_a208675_c2
