-- corrects: arxiv-2007.06325
import Mathlib

/-!
Approximate Vertex Enumeration, https://arxiv.org/abs/2007.06325
Author: Andreas Löhne

Question (abstract): "It remains open whether or not the approximate double description method (without any
restricting condition) is correct for polytopes of dimension 4 and higher."

Partial answer: `main` concerns the method (Algorithm 2 of the paper) itself, in every dimension d ≥ 1.
(1) With one cut after the initial simplex (d+2 inequalities) the method is correct, for every tolerance
ε ≥ 0 and every choice made by the algorithm: the output V satisfies P ⊆ conv V ⊆ (1+ε)P.
(2) With any number of cuts, a run can only fail because of pairs that are skipped by the edge test
|I(u) ∩ I(w)| ≥ d-1. Precisely, a run is correct if in each step every skipped pair (u, w) with
a·u < 1 and a·w > 1 + ε/2 is harmless: the segment uw contains a point x with a·x ≥ 1 that lies in the convex
hull of the updated node set. In particular a run in which no such pair is skipped is correct (compare Remark 3 of the paper, on omitting the test).
What stays open: whether two or more cuts are always correct for d ≥ 4. By (2) a failure needs a harmful skip; we do
not know whether harmful skips occur. For d = 2, 3 the paper proves correctness for any number of cuts.

Modelling: the inequalities are `A 0 · x ≤ 1, A 1 · x ≤ 1, ...`; a node is a point with its index set I;
`Run A ε R n V` says that V is a possible node set after the first n inequalities, all steps satisfying the
extra requirement R. For ε ≥ 0, `Poly A n (1 + ε)` is the dilated polytope (1+ε)P.
The parent statement was Proposition 2, which does not mention the algorithm.
We did not check whether (1), (2) are in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2007_06325_c2

/-- A node of the graph: its coordinates and its index set `I`. -/
abbrev Node (d : ℕ) : Type := (Fin d → ℝ) × Finset ℕ

/-- Points satisfying the first `n` inequalities with right-hand side `t`. -/
def Poly {d : ℕ} (A : ℕ → Fin d → ℝ) (n : ℕ) (t : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i < n, A i ⬝ᵥ x ≤ t}

/-- Lines 2-3: the nodes are the vertices `u j` of the simplex `(1 + ε/2) S`, where `u j` lies on all
facets except the `j`-th one. -/
def Init {d : ℕ} (A : ℕ → Fin d → ℝ) (ε : ℝ) (V : Set (Node d)) : Prop :=
  ∃ u : Fin (d + 1) → Fin d → ℝ, AffineIndependent ℝ u ∧
    Poly A (d + 1) (1 + ε / 2) = convexHull ℝ (Set.range u) ∧
    (∀ (j : Fin (d + 1)) (i : ℕ), i < d + 1 → i ≠ j → A i ⬝ᵥ u j = 1 + ε / 2) ∧
    V = Set.range fun j : Fin (d + 1) => (u j, (Finset.range (d + 1)).erase j)

/-- Lines 5-15: the node set is updated with the inequality `A i · x ≤ 1`. Here `Vm`, `V0`, `Vp` is the
partition, and `c u w` is the point chosen on the edge `uw`. -/
def Step {d : ℕ} (A : ℕ → Fin d → ℝ) (ε : ℝ) (i : ℕ) (V V' : Set (Node d)) : Prop :=
  ∃ (Vm V0 Vp : Set (Node d)) (c : Node d → Node d → Fin d → ℝ),
    Vm ∪ V0 ∪ Vp = V ∧ Disjoint Vm V0 ∧ Disjoint Vm Vp ∧ Disjoint V0 Vp ∧ Vm.Nonempty ∧
    (∀ v ∈ Vm, A i ⬝ᵥ v.1 < 1 + ε / 2) ∧ (∀ v ∈ Vp, 1 + ε / 2 < A i ⬝ᵥ v.1) ∧
    (∀ v ∈ V0, 1 ≤ A i ⬝ᵥ v.1 ∧ A i ⬝ᵥ v.1 ≤ 1 + ε) ∧
    (∀ u ∈ Vm, ∀ w ∈ Vp, d - 1 ≤ (u.2 ∩ w.2).card →
      c u w ∈ segment ℝ u.1 w.1 ∧ 1 ≤ A i ⬝ᵥ c u w ∧ A i ⬝ᵥ c u w ≤ 1 + ε) ∧
    V' = Vm ∪ {v | ∃ v₀ ∈ V0, v = (v₀.1, insert i v₀.2)} ∪
      {v | ∃ u ∈ Vm, ∃ w ∈ Vp, d - 1 ≤ (u.2 ∩ w.2).card ∧ v = (c u w, insert i (u.2 ∩ w.2))}

/-- `V` is a possible node set after the first `n` inequalities, if each step also satisfies `R`. -/
inductive Run {d : ℕ} (A : ℕ → Fin d → ℝ) (ε : ℝ) (R : ℕ → Set (Node d) → Set (Node d) → Prop) :
    ℕ → Set (Node d) → Prop
  | init (V : Set (Node d)) : Init A ε V → Run A ε R (d + 1) V
  | step (n : ℕ) (V V' : Set (Node d)) :
      Run A ε R n V → Step A ε n V V' → R n V V' → Run A ε R (n + 1) V'

/-- Every pair skipped by the edge test is harmless. -/
def SkipsHarmless {d : ℕ} (A : ℕ → Fin d → ℝ) (ε : ℝ) (i : ℕ) (V V' : Set (Node d)) : Prop :=
  ∀ u ∈ V, ∀ w ∈ V, A i ⬝ᵥ u.1 < 1 → 1 + ε / 2 < A i ⬝ᵥ w.1 → (u.2 ∩ w.2).card < d - 1 →
    ∃ x ∈ segment ℝ u.1 w.1, 1 ≤ A i ⬝ᵥ x ∧ x ∈ convexHull ℝ (Prod.fst '' V')

/-- `V` is an `ε`-approximate V-representation of the polytope given by the first `n` inequalities. -/
def Correct {d : ℕ} (A : ℕ → Fin d → ℝ) (ε : ℝ) (n : ℕ) (V : Set (Node d)) : Prop :=
  Poly A n 1 ⊆ convexHull ℝ (Prod.fst '' V) ∧ convexHull ℝ (Prod.fst '' V) ⊆ Poly A n (1 + ε)

theorem main : ∀ (d : ℕ), 1 ≤ d → ∀ (A : ℕ → Fin d → ℝ) (ε : ℝ), 0 ≤ ε →
    (∀ V, Run A ε (fun _ _ _ => True) (d + 2) V → Correct A ε (d + 2) V) ∧
    (∀ n V, Run A ε (SkipsHarmless A ε) n V → Correct A ε n V) := by sorry

end OMA.S_arxiv_2007_06325_c2
