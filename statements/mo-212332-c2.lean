-- corrects: mo-212332
import Mathlib

/-!
MathOverflow 212332. We record a coordinate permutation together with the
bijection on tagged labels that it induces between the three blocks.
Preserving the unordered triples of filled cells then expresses the full
autoparatopism condition. Fixing the coordinates gives the autotopisms.
-/

open scoped Pointwise

namespace OMA.S_mo_212332_c2

/-- Disjoint union of the row, column and symbol index sets. -/
abbrev Idx (r s n : ℕ) := Fin r ⊕ Fin s ⊕ Fin n

/-- Which block (row = 0, column = 1, symbol = 2) an element belongs to. -/
def tag {r s n : ℕ} : Idx r s n → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- Partial Latin rectangle conditions, including the non-emptiness conditions (a), (b), (c). -/
def IsPLR {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) : Prop :=
  (∀ i j j', j ≠ j' → ∀ k, L i j = some k → L i j' ≠ some k) ∧
  (∀ i i' j, i ≠ i' → ∀ k, L i j = some k → L i' j ≠ some k) ∧
  (∀ i, ∃ j, (L i j).isSome) ∧
  (∀ j, ∃ i, (L i j).isSome) ∧
  (∀ k, ∃ i j, L i j = some k)

/-- Number of non-empty cells. -/
def weight {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin s => (L p.1 p.2).isSome).card

/-- The cells of `L` encoded as 3-element subsets of `Idx r s n`. -/
def cells {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) : Set (Set (Idx r s n)) :=
  {c | ∃ i j k, L i j = some k ∧
    c = {Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k)}}

def autoparatopismGroup {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) :
    Subgroup (Equiv.Perm (Fin 3) × Equiv.Perm (Idx r s n)) where
  carrier := {g | (∀ x, tag (g.2 x) = g.1 (tag x)) ∧
    g.2 ∈ MulAction.stabilizer (Equiv.Perm (Idx r s n)) (cells L)}
  one_mem' := ⟨fun _ => rfl, Subgroup.one_mem _⟩
  mul_mem' := by
    rintro a b ⟨ha, h⟩ ⟨hb, k⟩
    exact ⟨fun x => (ha (b.2 x)).trans (congrArg a.1 (hb x)), Subgroup.mul_mem _ h k⟩
  inv_mem' := by
    rintro a ⟨ha, h⟩
    refine ⟨fun x => ?_, Subgroup.inv_mem _ h⟩
    change tag (a.2.symm x) = a.1.symm (tag x)
    apply a.1.injective
    rw [← ha, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def coordinateAction {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) :
    autoparatopismGroup L →* Equiv.Perm (Fin 3) where
  toFun g := g.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

def autotopismGroup {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) :=
  (coordinateAction L).ker

/-- No weight is attainable, so there is no minimum. -/
theorem main :
    {w : ℕ | ∃ (r s n : ℕ) (L : Fin r → Fin s → Option (Fin n)),
      IsPLR L ∧
      Nonempty (autotopismGroup L ≃* Multiplicative (ZMod 2)) ∧
      Nonempty (autoparatopismGroup L ≃* Equiv.Perm (Fin 3)) ∧
      weight L = w} = ∅ := by sorry

end OMA.S_mo_212332_c2
