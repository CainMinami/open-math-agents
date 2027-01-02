import OMAStatements.S_seese_conjecture
import Mathlib

/-!
# Expression graph axioms and small-graph clique-width bounds for `seese-conjecture`

Reduction `seese-conjecture.R1` of `OMA.S_seese_conjecture.main`.
- `H1`: irreflexivity and symmetry of `exprAdj`, clique-width `0` for all empty graphs, and
  clique-width `≤ k` for all 1-vertex graphs whenever `1 ≤ k`.
- `H2`: the open Seese conjecture restricted to graphs with `n ≥ 2` vertices and width bound
  `k ≥ 1`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_seese_conjecture_R1

open OMA.S_seese_conjecture

/-- Graph-theoretic properties of `k`-expressions and clique-width bounds for `n ≤ 1`. -/
def H1 : Prop :=
  (∀ {k : ℕ} (e : Expr k) (x : VExpr e), ¬ exprAdj e x x) ∧
  (∀ {k : ℕ} (e : Expr k) (x y : VExpr e), exprAdj e x y → exprAdj e y x) ∧
  (∀ (k : ℕ) (G : SimpleGraph (Fin 0)), HasCliqueWidthAtMost k G) ∧
  (∀ (k : ℕ), 1 ≤ k → ∀ (G : SimpleGraph (Fin 1)), HasCliqueWidthAtMost k G)

/-- Open Seese conjecture restricted to `k ≥ 1` and graphs with `n ≥ 2` vertices. -/
def H2 : Prop :=
  ∀ C : ∀ n, Set (SimpleGraph (Fin n)), DecidableMSOTheory C →
    ∃ k : ℕ, 1 ≤ k ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleGraph (Fin n)), G ∈ C n →
      HasCliqueWidthAtMost k G

theorem main : H1 → H2 → type_of% @OMA.S_seese_conjecture.main := by
  intro h1 h2 C hdec
  obtain ⟨k, hk, hcw⟩ := h2 C hdec
  refine ⟨k, fun n G hG => ?_⟩
  match n with
  | 0 => exact h1.2.2.1 k G
  | 1 => exact h1.2.2.2 k hk G
  | n + 2 => exact hcw (n + 2) (by omega) G hG

theorem necessary (h1 : H1) (h : type_of% @OMA.S_seese_conjecture.main) : H2 := by
  intro C hdec
  obtain ⟨k, hcw⟩ := h C hdec
  refine ⟨max k 1, le_max_right k 1, fun n hn G hG => ?_⟩
  by_cases hk : k = 0
  · subst hk
    obtain ⟨e, φ, _⟩ := hcw n G hG
    exfalso
    have : ∀ (e : Expr 0), IsEmpty (VExpr e) := by
      intro e
      induction e with
      | empty => exact inferInstanceAs (IsEmpty Empty)
      | single i => exact Fin.elim0 i
      | union a b iha ihb => exact inferInstanceAs (IsEmpty (VExpr a ⊕ VExpr b))
      | relabel _ _ e ih => exact ih
      | addEdges _ _ e ih => exact ih
    exact (this e).false (φ ⟨0, by omega⟩)
  · have hkm : max k 1 = k := max_eq_left (by omega)
    rw [hkm]
    exact hcw n G hG

end OMA.R_seese_conjecture_R1
