-- corrects: arxiv-2110.03812
import Mathlib

/-!
# The complementarity spectrum does not determine a strongly connected digraph

Source: Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar Trevisan,
*Complementarity spectrum of a digraph*, https://arxiv.org/abs/2110.03812,
Abstract, Section 1 (definition of DCS), and Theorem 5.3(1).
Credit: @yhay81

The parent statement `arxiv-2110.03812` omitted the strong-connectivity hypothesis
from the paper's definition of DCS ("we say that a strongly connected digraph is
determined by its complementarity spectrum"), allowing a trivial 2-vertex acyclic
witness (the empty digraph and the single-arc DAG, both having spectrum `{0}`).

This corrected edition states the genuine claim from the paper: there exist two
non-isomorphic, loopless, **strongly connected** digraphs `D` and `E` of the same
order `n` with the same complementarity spectrum `spectrum D = spectrum E`.

Not covered: the infinite families of arbitrarily large order in Section 5 and the
characterization of digraphs with at most two complementarity eigenvalues in Section 4.
-/

namespace OMA.S_arxiv_2110_03812_c2

abbrev Digraph (n : ℕ) := Fin n → Fin n → Bool

def rowSlack {n : ℕ} (D : Digraph n) (lam : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j : Fin n, if D i j then x j else 0) - lam * x i

def spectrum {n : ℕ} (D : Digraph n) : Set ℝ :=
  {lam | ∃ x : Fin n → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧
    (∀ i, 0 ≤ rowSlack D lam x i) ∧ ∑ i, x i * rowSlack D lam x i = 0}

/-- A digraph is strongly connected if every vertex can reach every other vertex
along a directed path. -/
def StronglyConnected {n : ℕ} (D : Digraph n) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (fun a b => D a b = true) u v

theorem main :
    ∃ (n : ℕ) (D E : Digraph n),
      (∀ i, D i i = false) ∧ (∀ i, E i i = false) ∧
      StronglyConnected D ∧ StronglyConnected E ∧
      (¬ ∃ e : Equiv.Perm (Fin n), ∀ i j, D i j = E (e i) (e j)) ∧
      spectrum D = spectrum E := by
  sorry

end OMA.S_arxiv_2110_03812_c2
