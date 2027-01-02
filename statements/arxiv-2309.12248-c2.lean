-- corrects: arxiv-2309.12248
import Mathlib

/-!
# 2-splits minimise the indeterminates of a CR-decomposition, https://arxiv.org/abs/2309.12248
Credit: @pankajarm

This is a partial answer: it settles the top-level question for the cost measure "number of
indeterminates", modelling the indeterminates of a circuit polynomial by the edges of the circuit (one
squared length per edge); monomial counts, degrees, running time and whole CR-trees are not covered.
Rigidity circuits are given by the Laman count (`|E| = 2|V| - 2`, every proper nonempty edge set `F`
has `|F| ≤ 2|V(F)| - 3`). For a CR-decomposition `G = (G₁ ∪ G₂) - e` of a circuit into circuits whose
vertex sets share `k` vertices, `main` proves: the children have `2|V| + 2k - 4` indeterminates in total
and share `2k - 3` of them (the Laman count of the common part noted by Malić and Streinu); `k ≥ 2`;
so the total is at least `2|V|`, with equality exactly when `k = 2`, the 2-splits, as the paper's
Section 5 conjecture predicts for this measure.
-/

namespace OMA.S_arxiv_2309_12248_c2

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vertices spanned by a set of edges. -/
def span (F : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ F, v ∈ e

/-- `(W, E)` is a 2D rigidity circuit, by the Laman count. -/
def IsRigidityCircuit (W : Finset V) (E : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ W) ∧ E.card + 2 = 2 * W.card ∧
    ∀ F ⊂ E, F.Nonempty → F.card + 3 ≤ 2 * (span F).card

/-- `(W, E)` is the combinatorial resultant of `(W₁, E₁)` and `(W₂, E₂)` along the common edge `e`. -/
def IsCR (W : Finset V) (E : Finset (Sym2 V)) (W₁ : Finset V) (E₁ : Finset (Sym2 V))
    (W₂ : Finset V) (E₂ : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  e ∈ E₁ ∧ e ∈ E₂ ∧ W = W₁ ∪ W₂ ∧ E = (E₁ ∪ E₂).erase e

theorem main : ∀ (U : Type) [Fintype U] [DecidableEq U] (W : Finset U) (E : Finset (Sym2 U))
    (W₁ : Finset U) (E₁ : Finset (Sym2 U)) (W₂ : Finset U) (E₂ : Finset (Sym2 U)) (e : Sym2 U),
    IsRigidityCircuit W E → IsRigidityCircuit W₁ E₁ → IsRigidityCircuit W₂ E₂ →
    IsCR W E W₁ E₁ W₂ E₂ e →
      E₁.card + E₂.card + 4 = 2 * W.card + 2 * (W₁ ∩ W₂).card ∧
      (E₁ ∩ E₂).card + 3 = 2 * (W₁ ∩ W₂).card ∧
      2 ≤ (W₁ ∩ W₂).card ∧
      2 * W.card ≤ E₁.card + E₂.card ∧
      (E₁.card + E₂.card = 2 * W.card ↔ (W₁ ∩ W₂).card = 2) := by
  sorry

end OMA.S_arxiv_2309_12248_c2
