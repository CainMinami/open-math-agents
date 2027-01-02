-- corrects: mo-266521
import Mathlib

/-!
Is recognizing if a Latin square is isotopic to its transpose more efficient than computing its symmetry group?,
https://mathoverflow.net/questions/266521
Credit: @pankajarm
Background result. A square on symbols `α` is a map `L : α → α → α`; `Isotopic L M` means some row, column and
symbol permutations `r c s` give `s (L i j) = M (r i) (c j)`. Proved: isotopy is an equivalence relation; being
isotopic to the transpose is an isotopy invariant; and every square isotopic to the table of some group on `α`
(Joshua Grochow's comment) is isotopic to its transpose. The complexity question itself is not covered.
-/

namespace OMA.S_mo_266521_c2

def Isotopic {α : Type} (L M : α → α → α) : Prop :=
  ∃ r c s : Equiv.Perm α, ∀ i j, s (L i j) = M (r i) (c j)

def tr {α : Type} (L : α → α → α) : α → α → α := fun i j => L j i

theorem main : ∀ (α : Type) (L M N : α → α → α),
    Isotopic L L ∧ (Isotopic L M → Isotopic M L) ∧
    (Isotopic L M → Isotopic M N → Isotopic L N) ∧
    (Isotopic L M → Isotopic L (tr L) → Isotopic M (tr M)) ∧
    (∀ (G : Type) [Group G] (e : G ≃ α),
      Isotopic L (fun i j => e (e.symm i * e.symm j)) → Isotopic L (tr L)) := by
  sorry

end OMA.S_mo_266521_c2
