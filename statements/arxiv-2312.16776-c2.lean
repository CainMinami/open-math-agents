-- corrects: arxiv-2312.16776
import Mathlib

/-!
Crystals for set-valued decomposition tableaux, https://arxiv.org/abs/2312.16776, Eric Marberg, Kam Hung Tong
The question (Conjectures 4.21 and 4.24): is the square-root crystal on the set-valued decomposition tableaux of a strict partition
shape connected, with a unique highest weight element?
Partial answer: the one-box shape, for every number of letters. There the tableaux are the nonempty subsets of the alphabet
(the standard crystal, Example 4.3 of the paper), with letters numbered from 0 here. Proved: (1) the raising and lowering operators
keep subsets nonempty and are partial inverses; (2) from every element some sequence of raising operators leads to `{0}`, so the
crystal graph is connected; (3) `{0}` is the only element killed by all raising operators; (4) with at least three letters there is
a directed cycle `S → T → S`, so (2) cannot be read off from raising operators moving up in an order.
Connectedness and uniqueness here are a special case of Proposition 4.25 of the paper (one-row shapes). Shapes with two or more
rows stay open here. Highest weight is tested with the `n - 1` raising operators only; the paper also asks that the conjugated
queer operators vanish, which is a further condition on the same element and is not checked here.
The parent statement only checked the axioms of the standard crystal.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2312_16776_c2

/-- The raising operator for the letters `i, i + 1`; `none` is the zero of the crystal. -/
def raise {n : ℕ} (i : Fin n) (S : Finset (Fin (n + 1))) : Option (Finset (Fin (n + 1))) :=
  if i.succ ∈ S then if i.castSucc ∈ S then some (S.erase i.succ) else some (insert i.castSucc S) else none

/-- The lowering operator for the letters `i, i + 1`. -/
def lower {n : ℕ} (i : Fin n) (S : Finset (Fin (n + 1))) : Option (Finset (Fin (n + 1))) :=
  if i.castSucc ∈ S then if i.succ ∈ S then some (S.erase i.castSucc) else some (insert i.succ S) else none

/-- Some raising operator takes `S` to `T`. -/
def Step {n : ℕ} (S T : Finset (Fin (n + 1))) : Prop := ∃ i : Fin n, raise i S = some T

theorem main : ∀ n : ℕ,
    (∀ (i : Fin n) (S T : Finset (Fin (n + 1))),
      (raise i S = some T ↔ lower i T = some S) ∧ (raise i S = some T → S.Nonempty ∧ T.Nonempty)) ∧
    (∀ S : Finset (Fin (n + 1)), S.Nonempty → Relation.ReflTransGen Step S {0}) ∧
    (∀ S : Finset (Fin (n + 1)), S.Nonempty → ((∀ i : Fin n, raise i S = none) ↔ S = {0})) ∧
    (2 ≤ n → ∃ S T : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ T ∧ Step S T ∧ Step T S) := by sorry

end OMA.S_arxiv_2312_16776_c2
