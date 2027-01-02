-- corrects: mo-385349
import Mathlib

/-!
Maximum weight matching with classes of edges in a multi-edge bipartite graph, https://mathoverflow.net/questions/385349
Credit: @pankajarm
Partial answer. Matchings are finite sets of coloured edges `(x, y, colour)` (`true` = red) of the two-coloured
doubled complete bipartite graph. For exact colour counts `r`, `b` we prove: (1) with 0/1 weights the problem contains the exact
perfect matching problem (a perfect matching with exactly `r` red edges in a red/blue bipartite graph);
(2) a matching that is optimal, among all matchings, for weights shifted by one constant per colour is optimal for its
own colour counts; (3) for `n = 2` there are weights and counts for which no choice of the two constants finds an optimum.
The existence of a polynomial-time algorithm is left open here; no statement about running time is made.
-/

namespace OMA.S_mo_385349_c2

/-- An edge: left endpoint, right endpoint, colour (`true` = red, `false` = blue). -/
abbrev Edge (n : ℕ) := Fin n × Fin n × Bool

/-- Two different edges of `M` share neither a left nor a right endpoint. -/
def IsMatching {n : ℕ} (M : Finset (Edge n)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2.1 ≠ f.2.1

/-- The number of edges of colour `c`. -/
def count {n : ℕ} (c : Bool) (M : Finset (Edge n)) : ℕ := (M.filter (fun e => e.2.2 = c)).card

/-- The total weight of a set of edges. -/
def weight {n : ℕ} (w : Edge n → ℝ) (M : Finset (Edge n)) : ℝ := ∑ e ∈ M, w e

/-- `M` is a maximum weight matching among those with exactly `r` red and `b` blue edges. -/
def IsOptimal {n : ℕ} (w : Edge n → ℝ) (r b : ℕ) (M : Finset (Edge n)) : Prop :=
  (IsMatching M ∧ count true M = r ∧ count false M = b) ∧
    ∀ N, IsMatching N → count true N = r → count false N = b → weight w N ≤ weight w M

/-- `M` is a maximum weight matching, with no colour constraint, for the weights `w` plus `s c` on colour `c`. -/
def IsShiftOptimal {n : ℕ} (w : Edge n → ℝ) (s : Bool → ℝ) (M : Finset (Edge n)) : Prop :=
  IsMatching M ∧ ∀ N, IsMatching N → weight (fun e => w e + s e.2.2) N ≤ weight (fun e => w e + s e.2.2) M

/-- The 0/1 weights of a red/blue bipartite graph `G` (`none` = no edge, `some c` = an edge of colour `c`). -/
def graphWeight {n : ℕ} (G : Fin n → Fin n → Option Bool) (e : Edge n) : ℝ :=
  if G e.1 e.2.1 = some e.2.2 then 1 else 0

theorem main :
    (∀ (n : ℕ) (G : Fin n → Fin n → Option Bool) (r : ℕ), r ≤ n →
      ((∃ σ : Equiv.Perm (Fin n), (∀ x, G x (σ x) ≠ none) ∧
          (Finset.univ.filter (fun x => G x (σ x) = some true)).card = r) ↔
        ∃ M, IsOptimal (graphWeight G) r (n - r) M ∧ weight (graphWeight G) M = n)) ∧
    (∀ (n : ℕ) (w : Edge n → ℝ) (s : Bool → ℝ) (M : Finset (Edge n)),
      IsShiftOptimal w s M → IsOptimal w (count true M) (count false M) M) ∧
    (∃ w : Edge 2 → ℝ, (∃ M, IsOptimal w 1 1 M) ∧
      ∀ (s : Bool → ℝ) (M : Finset (Edge 2)), IsOptimal w 1 1 M → ¬ IsShiftOptimal w s M) := by sorry

end OMA.S_mo_385349_c2
