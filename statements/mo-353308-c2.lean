-- corrects: mo-353308
import Mathlib

namespace OMA.S_mo_353308_c2

open SimpleGraph

def isoRel (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

abbrev Unlabelled (n : ℕ) := Quotient (isoRel n)

def cls {n : ℕ} (G : SimpleGraph (Fin n)) : Unlabelled n := Quotient.mk _ G

/-! Each step uses just one representative of each surviving isomorphism class.
The edge count test discards loops and repeated edges. The degree bound is
imposed during growth since adding edges never decreases the maximum degree. -/

open Classical in
noncomputable def layer (n D : ℕ) : ℕ → Finset (Unlabelled n)
  | 0 => {cls ⊥}
  | k + 1 =>
    ((layer n D k).biUnion fun q =>
      Finset.univ.image fun p : Fin n × Fin n =>
        cls (q.out ⊔ edge p.1 p.2)).filter fun q =>
          q.out.edgeFinset.card = k + 1 ∧ q.out.maxDegree ≤ D

open Classical in
noncomputable def count (n D : ℕ) (P : ℕ → Prop) : ℕ :=
  ∑ k ∈ Finset.range (n.choose 2 + 1),
    ((layer n D k).filter fun q => q.out.Connected ∧ P q.out.maxDegree).card

open Classical in
theorem main : ∀ n D : ℕ,
    Nat.card {q : Unlabelled n // q.out.Connected ∧ q.out.maxDegree = D} =
      count n D (· = D) ∧
    Nat.card {q : Unlabelled n // q.out.Connected ∧ q.out.maxDegree ≤ D} =
      count n D (· ≤ D) := by
  sorry

end OMA.S_mo_353308_c2
