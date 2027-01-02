-- corrects: mo-437201
import Mathlib

/-!
Are smooth irreducible affine varieties set theoretical complete intersection?, https://mathoverflow.net/questions/437201
Credit: @pankajarm
Partial answer: a class of smooth affine varieties that are set-theoretic complete intersections. The earlier
edition only solved two explicit equations for the auxiliary lemma and did not touch this question.
Let `K` be an infinite field, `g : K^d → K^m` a polynomial map with `m ≥ 1`, and `S ⊆ K^m` finite. The set
`V = {(x, y) : y - g(x) ∈ S}`, a disjoint union of `|S|` translated graphs, has codimension `m` in `K^(d+m)`, and it is
the common zero set (on `K`-points) of exactly `m` polynomials. One point `S` gives irreducible graphs; `d = 0`
gives all finite point sets. The case of a general smooth irreducible variety, which a comment of Mohan
calls open, is not covered, and neither is the lemma on gradient varieties.
-/

namespace OMA.S_mo_437201_c2

open MvPolynomial

theorem main : ∀ (K : Type) [Field K] [Infinite K] (d m : ℕ), 0 < m →
    ∀ (g : Fin m → MvPolynomial (Fin d) K) (S : Finset (Fin m → K)),
    ∃ F : Fin m → MvPolynomial (Fin d ⊕ Fin m) K,
      ∀ (x : Fin d → K) (y : Fin m → K),
        (∀ i, eval (Sum.elim x y) (F i) = 0) ↔ (fun i => y i - eval x (g i)) ∈ S := by
  sorry

end OMA.S_mo_437201_c2
