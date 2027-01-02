-- corrects: oeis-a135909
import Mathlib

/-!
# A135909: the clique number of the commuting graph of the alternating group A_n

Source: https://oeis.org/A135909
Entry (offset 0): Clique number of commuting graph of alternating group A_n.
Data: 0, 0, 0, 2, 3, 4, 8, 11, 15, 26, 35, 47, 80, ...
Conjecture (Colin Barker, Jul 26 2013): a(n) = a(n-1)+3*a(n-3)-3*a(n-4) for n>6.
G.f.: -x^3*(x^6-x^5+2*x^3-x^2-x-2) / ((x-1)*(3*x^3-1)).

Correction. The range of the recurrence is wrong in the entry, and the earlier edition
`oeis-a135909` copied it. At n = 8 the recurrence gives 11 + 3*4 - 3*3 = 14 but a(8) = 15, and at
n = 9 it gives 15 + 3*8 - 3*4 = 27 but a(9) = 26. It holds for n > 9, in agreement with the degree 9
of the numerator of the generating function, and it is stated here for n > 9. The generating
function is unchanged.

Encoding, as in the earlier edition. The vertices of the graph are the non-identity elements of
A_n, two of them adjacent when they commute. A clique is a set of non-identity elements that commute
pairwise, and a(n) is the largest size of one. For n = 0, 1, 2 the group is trivial and a(n) = 0, as
in the entry. The identity A(x) = N/D is stated as A * D = N.
-/

namespace OMA.S_oeis_a135909_c2

open PowerSeries

/-- k is the size of a set of pairwise commuting non-identity elements of A_n. -/
def IsCliqueSize (n k : ℕ) : Prop :=
  ∃ S : Finset (alternatingGroup (Fin n)), S.card = k ∧ (1 : alternatingGroup (Fin n)) ∉ S ∧
    ∀ x ∈ S, ∀ y ∈ S, x * y = y * x

/-- A135909(n): the clique number of the commuting graph of A_n. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | IsCliqueSize n k}

/-- Barker's conjectures, with the recurrence for `n > 9`. -/
theorem main :
    (∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      (- X ^ 3 * (X ^ 6 - X ^ 5 + 2 * X ^ 3 - X ^ 2 - X - 2) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a135909_c2
