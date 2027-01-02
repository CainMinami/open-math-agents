-- corrects: arxiv-2512.24221
import Mathlib

/-!
Grundy Values of Node-Kayles on Level-Regular Trees, https://arxiv.org/abs/2512.24221
Nuttanon Songsuwan. The paper determines Node-Kayles Grundy values on level-regular trees T(a)
and conjectures that they are eventually periodic, with period 2, in each branching parameter.
Partial answer: with Node-Kayles defined from scratch (a position is a finset S of vertices of a
graph G; a move at v ∈ S deletes v and its neighbours; `grundy` is the mex of the values of the
moves), (1) every independent set S has Grundy value |S| mod 2, and (2) the depth-one tree
T(a) = star with a ≥ 1 leaves has Grundy value 2 for even a and 1 for odd a, so it has period 2
in a. This depth-one case is in the paper (Theorem 2.1). Depth at least two and the conjecture are
not covered. The parent stated the paper's recurrences for the values without defining the game.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2512_24221_c2

/-- Minimal excludant of a finite set of naturals. -/
noncomputable def mex (s : Finset ℕ) : ℕ := sInf {n | n ∉ s}

/-- The position after a move at `v`: delete `v` and its neighbours. -/
def move {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) (v : α) : Finset α :=
  S.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)

/-- Node-Kayles Grundy value of the position `S`. -/
noncomputable def grundy {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) : ℕ :=
  mex (S.attach.image (fun v => grundy G (move G S v.1)))
termination_by S.card
decreasing_by
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v.1, v.2, fun h => h.1 rfl⟩)

/-- The star with centre `0` and leaves `1, ..., a`: the level-regular tree T(a). -/
def starTree (a : ℕ) : SimpleGraph (Fin (a + 1)) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0)
  symm := ⟨fun i j (h : i ≠ j ∧ (i = 0 ∨ j = 0)) =>
    (⟨fun e => h.1 e.symm, h.2.symm⟩ : j ≠ i ∧ (j = 0 ∨ i = 0))⟩
  loopless := ⟨fun i (h : i ≠ i ∧ (i = 0 ∨ i = 0)) => h.1 rfl⟩

instance (a : ℕ) : DecidableRel (starTree a).Adj := fun i j =>
  decidable_of_iff (i ≠ j ∧ (i = 0 ∨ j = 0)) Iff.rfl

theorem main :
    (∀ (α : Type) [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α),
      (∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) → grundy G S = S.card % 2) ∧
    (∀ a : ℕ, 0 < a → grundy (starTree a) Finset.univ = if a % 2 = 0 then 2 else 1) := by
  sorry

end OMA.S_arxiv_2512_24221_c2
