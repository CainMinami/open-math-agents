-- corrects: mo-333438
import Mathlib

/-!
Has anyone implemented a circle graph recognition algorithm?, https://mathoverflow.net/questions/333438
Credit: @pankajarm

Background result: correctness facts on double occurrence words used in circle graph recognition, for graphs on
any finite vertex set. `main` proves:
(1) the computable operation `flip v w`, which reverses the part of `w` between the two occurrences of `v`, turns a word
for `G` into a word for the local complement `G * v` (complement the edges inside the neighbourhood of `v`);
(2) hence `G` is a circle graph exactly when `G * v` is, so a recognizer may replace `G` by any locally equivalent graph
and carry the word back;
(3) a checkable reason for the answer "no": in a circle graph the neighbourhood of every vertex is a comparability graph;
(4) by this test the wheel with five spokes is not a circle graph.
The facts are classical (Kotzig, Bouchet). Not covered: an implementation of a complete polynomial-time
recognition algorithm, which is what the question asks for, and running times.
-/

namespace OMA.S_mo_333438_c2

/-- Every letter occurs exactly twice. -/
def IsDOW {V : Type} [DecidableEq V] (w : List V) : Prop := ∀ x, w.count x = 2

/-- Interleaving graph of a word: `x y x y` or `y x y x` remains when other letters are deleted. -/
def graph {V : Type} [DecidableEq V] (w : List V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (w.filter (fun z => z = x ∨ z = y) = [x, y, x, y] ∨
    w.filter (fun z => z = x ∨ z = y) = [y, x, y, x])
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [or_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def IsCircle {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop := ∃ w, IsDOW w ∧ graph w = G

/-- Reverse the part of `w` between the first two occurrences of `v`. -/
def flip {V : Type} [DecidableEq V] (v : V) (w : List V) : List V :=
  let r := (w.dropWhile (· ≠ v)).tail
  w.takeWhile (· ≠ v) ++ v :: ((r.takeWhile (· ≠ v)).reverse ++ v :: (r.dropWhile (· ≠ v)).tail)

/-- Local complement: edges between two neighbours of `v` are switched. -/
def lc {V : Type} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ Xor (G.Adj x y) (G.Adj v x ∧ G.Adj v y)
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [G.adj_comm x y, and_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The wheel: hub `5`, rim the cycle `0, 1, 2, 3, 4`. -/
def W5 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel (fun x y => x = 5 ∨
    (x, y) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] : List (Fin 6 × Fin 6)))

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V],
      (∀ (w : List V) (v : V), IsDOW w → IsDOW (flip v w) ∧ graph (flip v w) = lc (graph w) v) ∧
      (∀ (G : SimpleGraph V) (v : V), IsCircle G ↔ IsCircle (lc G v)) ∧
      (∀ G : SimpleGraph V, IsCircle G → ∀ v, ∃ R : V → V → Prop,
        (∀ x, ¬ R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧
        ∀ x y, G.Adj v x → G.Adj v y → (G.Adj x y ↔ R x y ∨ R y x))) ∧
    ¬ IsCircle W5 := by sorry

end OMA.S_mo_333438_c2
