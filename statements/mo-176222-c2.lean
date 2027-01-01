-- corrects: mo-176222
import Mathlib

/-!
For MathOverflow 176222 we use the path algebras of the Young graph.
A standard tableau is encoded by its successive shapes. In the recursive
encoding the last box (the difference from the predecessor) carries the
largest label. The empty path exists only at the empty diagram.

At level n the algebra is the product of the full matrix blocks on paths
of length n, with zero spaces away from rank n. The theorem constructs the
branching maps, proves simplicity by cyclicity of every nonzero vector,
and evaluates the formal dimension series by powers of the branching
operator. No convergence assumption or empty starting shape is needed.
-/

namespace OMA.S_mo_176222_c2
noncomputable section

def Step (a b : YoungDiagram) : Prop :=
  a.cells ⊆ b.cells ∧ b.cells.card = a.cells.card + 1

abbrev Parents (b : YoungDiagram) := {a : YoungDiagram // Step a b}

instance parentsFinite (b : YoungDiagram) : Finite (Parents b) := by
  apply Finite.of_injective
    (fun a : Parents b => (⟨a.val.cells, Finset.mem_powerset.mpr a.property.1⟩ :
      ↥b.cells.powerset))
  intro a c h
  apply Subtype.ext
  have e : a.val.cells = c.val.cells := congrArg Subtype.val h
  exact YoungDiagram.ext e

instance parentsFintype (b : YoungDiagram) : Fintype (Parents b) :=
  Fintype.ofFinite _

def Tab : ℕ → YoungDiagram → Type
  | 0, d => { _u : Unit // d.cells = ∅ }
  | n+1, d => Σ a : Parents d, Tab n a.val

abbrev V (n : ℕ) (d : YoungDiagram) := Tab n d → ℚ
abbrev A (n : ℕ) := ∀ d : YoungDiagram, Module.End ℚ (V n d)

def vacuum (d : YoungDiagram) : ℚ := if d.cells = ∅ then 1 else 0

def up : Module.End ℚ (YoungDiagram → ℚ) where
  toFun v d := ∑ a : Parents d, v a.val
  map_add' v w := by funext d; simp [Finset.sum_add_distrib]
  map_smul' r v := by funext d; simp [Finset.mul_sum]

theorem main :
    (∀ n : ℕ, ∃ ι : A n →ₐ[ℚ] A (n+1), ∀ d : YoungDiagram,
      ∃ e : V (n+1) d ≃ₗ[ℚ] (∀ a : Parents d, V n a.val),
        ∀ (x : A n) (v : V (n+1) d) (a : Parents d),
          e (ι x d v) a = x a.val (e v a)) ∧
    (∀ d : YoungDiagram, let n := d.cells.card
      Module.Finite ℚ (V n d) ∧ Nontrivial (V n d) ∧
      ∀ v : V n d, v ≠ 0 → ∀ w : V n d, ∃ x : A n, x d v = w) ∧
    ∀ p : ℕ → YoungDiagram, (∀ k, Step (p k) (p (k+1))) →
      let m := (p 0).cells.card
      let f := PowerSeries.mk fun k => (Nat.card (Tab (p k).cells.card (p k)) : ℚ)
      f = PowerSeries.mk (fun k => (Module.finrank ℚ (V (m+k) (p k)) : ℚ)) ∧
      f = PowerSeries.mk (fun k => (up ^ k) ((up ^ m) vacuum) (p k)) := by sorry

end
end OMA.S_mo_176222_c2
