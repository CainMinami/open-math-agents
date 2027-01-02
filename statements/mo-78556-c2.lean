-- corrects: mo-78556
import Mathlib

/-!
MathOverflow 78556. The free generators false and true denote a and b.
For fixed g, test the word once per orbit under conjugation by powers of g.
Each successful test contributes the order of g divided by the number of
distinct powers commuting with the representative. This works at every
order, including products of two long disjoint coprime cycles.
-/
namespace OMA.S_mo_78556_c2

open MulAction
abbrev Sn (n : ℕ) := Equiv.Perm (Fin n)

def word {n : ℕ} (g h : Sn n) (w : FreeGroup Bool) : Sn n :=
  FreeGroup.lift (fun b : Bool => if b then h else g) w

abbrev Powers {n : ℕ} (g : Sn n) :=
  ↥(Subgroup.zpowers (ConjAct.toConjAct g))

theorem main : ∀ (n : ℕ) (g : Sn n) (w : FreeGroup Bool),
    letI := Fintype.ofFinite (orbitRel.Quotient (Powers g) (Sn n))
    (Finset.univ.filter (fun h : Sn n => word g h w = 1)).card =
      ∑ q : orbitRel.Quotient (Powers g) (Sn n),
        if word g q.out w = 1 then
          orderOf g / Nat.card (stabilizer (Powers g) q.out) else 0 := by
  sorry

end OMA.S_mo_78556_c2
