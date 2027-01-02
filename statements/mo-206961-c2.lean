-- corrects: mo-206961
import Mathlib

/-!
Proof of Cauchy's Theorem from Group Theory - Generalizable?, https://mathoverflow.net/questions/206961
Credit: @pankajarm
`prods l` is the multiset of products `g_1^{a_1} * ⋯ * g_n^{a_n}`, `0 ≤ a_i < ord(g_i)`, for a list `l`.
`main` proves Hecke's argument for a finite abelian group `G` and any list `l` containing every element
(repetitions allowed): every `x` has multiplicity exactly `(∏ ord(g_i)) / |G|`, in the form
`|G| * count x = ∏ ord(g_i)`, and hence (Cauchy) every prime `p ∣ |G|` is the order of some element.
This is a partial answer: the asker's question, non-abelian groups, is not covered.
-/

namespace OMA.S_mo_206961_c2

/-- The multiset of the products `g_1^{a_1} * ⋯ * g_n^{a_n}`, `0 ≤ a_i < orderOf g_i`. -/
noncomputable def prods {G : Type} [Group G] : List G → Multiset G
  | [] => {1}
  | g :: L => (Multiset.range (orderOf g)).bind (fun k => (prods L).map (fun y => g ^ k * y))

theorem main :
    ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (l : List G), (∀ g : G, g ∈ l) →
      (∀ x : G, Fintype.card G * (prods l).count x = (l.map orderOf).prod) ∧
      ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → ∃ g : G, orderOf g = p := by sorry

end OMA.S_mo_206961_c2
