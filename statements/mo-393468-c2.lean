-- corrects: mo-393468
import Mathlib

/-!
# Triangular bounds for algebraic sets on rectangular grids
https://mathoverflow.net/questions/393468

At each constrained index, after fixing an extendible prefix, some defining
equation must depend only on the current variable and specialize to a nonzero
polynomial of bounded degree. The equation may vary with the prefix.
With r such indices, side lengths N and degrees at most D, the bound is
at most D^r N^(d-r). Free coordinates may occur anywhere in the ordering.
-/

namespace OMA.S_mo_393468_c2

open Finset

theorem main :
    ∀ {K : Type} [Field K] [DecidableEq K] {d : ℕ}
      (A : Fin d → Finset K) (Q : Finset (MvPolynomial (Fin d) K))
      (I : Finset (Fin d)) (D : Fin d → ℕ),
      let S := (Fintype.piFinset A).filter (fun x => ∀ q ∈ Q, MvPolynomial.eval x q = 0)
      (∀ i ∈ I, ∀ x ∈ S, ∃ q ∈ Q, ∃ p : Polynomial K,
        p ≠ 0 ∧ p.natDegree ≤ D i ∧
        ∀ y : Fin d → K, (∀ j < i, y j = x j) →
          MvPolynomial.eval y q = p.eval (y i)) →
      S.card ≤ ∏ i, if i ∈ I then min (A i).card (D i) else (A i).card := by
  sorry

end OMA.S_mo_393468_c2
