-- corrects: mo-366033
import Mathlib

/-!
Source: https://mathoverflow.net/questions/366033

A cross-dimensional Kruskal–Katona bound. The entries indexed by r and s
count faces of dimension r - 1 and nonfaces of dimension s - 1 respectively.
For s ≥ 2 the bound is attained by a simplex on m vertices together with
n - m isolated vertices.
-/

namespace OMA.S_mo_366033_c2

open Finset

theorem main :
    ∀ (n m r s : ℕ) (K : AbstractSimplicialComplex (Fin n))
      [DecidablePred (fun t => t ∈ K.faces)],
      0 < s → s ≤ r → r ≤ m → m ≤ n →
      m.choose r ≤ (((univ : Finset (Fin n)).powersetCard r).filter
        (fun t => t ∈ K.faces)).card →
      (((univ : Finset (Fin n)).powersetCard s).filter
        (fun t => t ∉ K.faces)).card + m.choose s ≤ n.choose s := by
  sorry

end OMA.S_mo_366033_c2
