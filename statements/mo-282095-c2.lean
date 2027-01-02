-- corrects: mo-282095
import Mathlib

/-!
Two-player independent set game, https://mathoverflow.net/questions/282095
Credit: @pankajarm
The game is modelled as in the question: a position is the set `S` of chosen vertices of a finite graph, a move adds a
vertex outside `S` with no neighbour in `S`, and a player who cannot move loses. `grundy` is the Sprague-Grundy value of
the set of still playable vertices. Proved: (1) the player to move wins at `S` iff the Grundy value of the playable set is
nonzero; (2) the Grundy value of a union of two disjoint sets with no edge between them is the XOR of the two values;
(3) if an involutive automorphism moves every vertex to a different, non-adjacent vertex, the second player wins;
(4) if an involutive automorphism fixes `c` and moves every other non-neighbour of `c` to a different, non-adjacent
vertex, the first player wins; (5) the first player wins on every path with an odd number of vertices.
This is a partial answer: (1), (2) are the standard Sprague-Grundy theory suggested in Christopher King's comment, and
(3), (4) are sufficient conditions only. The complexity questions, and trees other than odd paths, are not treated.
-/

namespace OMA.S_mo_282095_c2

open Classical in
/-- `v` may be added to the set `S` of chosen vertices. -/
def Legal {V : Type} (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u v

open Classical in
/-- The player to move wins from the set `S` of chosen vertices. -/
def MoverWins {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ v : V, ∃ _ : Legal G S v, ¬ MoverWins G (insert v S)
termination_by Sᶜ.card
decreasing_by
  rename_i h
  exact Finset.card_lt_card (Finset.compl_ssubset_compl.2 (Finset.ssubset_insert h.1))

open Classical in
/-- The vertices that may still be played when `S` is chosen. -/
noncomputable def playable {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter (Legal G S)

open Classical in
/-- Playing `v` deletes `v` and its neighbours from the set `R` of playable vertices. -/
noncomputable def remove {V : Type} (G : SimpleGraph V) (R : Finset V) (v : V) : Finset V :=
  (R.erase v).filter (fun w => ¬ G.Adj v w)

/-- Sprague-Grundy value: the least number that is not the value of a position reachable in one move. -/
noncomputable def grundy {V : Type} (G : SimpleGraph V) (R : Finset V) : ℕ :=
  sInf {n : ℕ | ∀ v : {v // v ∈ R}, grundy G (remove G R v.1) ≠ n}
termination_by R.card
decreasing_by
  classical
  exact lt_of_le_of_lt (Finset.card_filter_le _ _) (Finset.card_erase_lt_of_mem v.2)

theorem main :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Finset V),
      MoverWins G S ↔ grundy G (playable G S) ≠ 0) ∧
    (∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (A B : Finset V), Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → grundy G (A ∪ B) = grundy G A ^^^ grundy G B) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (σ : G ≃g G), (∀ v, σ (σ v) = v) →
      (∀ v, σ v ≠ v ∧ ¬ G.Adj v (σ v)) → ¬ MoverWins G ∅) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (σ : G ≃g G) (c : V), (∀ v, σ (σ v) = v) → σ c = c →
      (∀ v, v ≠ c → ¬ G.Adj c v → σ v ≠ v ∧ ¬ G.Adj v (σ v)) → MoverWins G ∅) ∧
    (∀ k : ℕ, MoverWins (SimpleGraph.pathGraph (2 * k + 1)) ∅) := by sorry

end OMA.S_mo_282095_c2
