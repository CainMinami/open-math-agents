-- corrects: mo-251867
import Mathlib

/-!
# Uniqueness of clique-join (blow-up) decomposition for twin-free base graphs

Source: https://mathoverflow.net/questions/251867
Credit: @yhay81

The parent statement `mo-251867` asserted that `cliqueJoin A a ≃g cliqueJoin B b` implies
`A ≃g B` and `Set.range a = Set.range b` with no hypotheses on `A`, `B`, `a`, `b`, which
was refuted in 5 lines using `cliqueJoin K_1 [2] ≃g K_2 ≃g cliqueJoin K_2 [1, 1]` (since
`K_2` has true twins, and zero-sized fibers would also collapse vertices).

This corrected edition adds the necessary and natural hypotheses: both base graphs `A` and
`B` are true-twin-free (`TrueTwinFree`, meaning no two distinct vertices share the same
closed neighborhood) and all clique sizes are positive (`∀ i, 0 < a i` and `∀ j, 0 < b j`).
Under these hypotheses, any isomorphism `cliqueJoin A a ≃g cliqueJoin B b` induces an
isomorphism `σ : A ≃g B` with `∀ i, a i = b (σ i)` (and hence `Set.range a = Set.range b`).

Not covered: non-clique blow-ups (replacing vertices by arbitrary graphs rather than cliques).
-/

namespace OMA.S_mo_251867_c2

/-- Replace each vertex `i` of `A` by a complete graph of order `sizes i`. -/
def cliqueJoin {p : ℕ} (A : SimpleGraph (Fin p)) (sizes : Fin p → ℕ) :
    SimpleGraph (Σ i, Fin (sizes i)) where
  Adj x y := A.Adj x.1 y.1 ∨ x.1 = y.1 ∧ x ≠ y
  symm := by
    constructor
    intro x y h
    rcases h with h | ⟨h₁, h₂⟩
    · exact Or.inl (A.adj_symm h)
    · exact Or.inr ⟨h₁.symm, h₂.symm⟩
  loopless := by
    constructor
    intro x
    simp

/-- A graph is true-twin-free if no two distinct vertices have the same closed neighborhood. -/
def TrueTwinFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, (∀ w : V, (w = u ∨ G.Adj u w) ↔ (w = v ∨ G.Adj v w)) → u = v

theorem main :
    ∀ (p q : ℕ) (A : SimpleGraph (Fin p)) (B : SimpleGraph (Fin q))
      (a : Fin p → ℕ) (b : Fin q → ℕ),
      TrueTwinFree A → TrueTwinFree B →
      (∀ i, 0 < a i) → (∀ j, 0 < b j) →
      Nonempty (cliqueJoin A a ≃g cliqueJoin B b) →
      (∃ σ : A ≃g B, ∀ i, a i = b (σ i)) ∧ Set.range a = Set.range b := by
  sorry

end OMA.S_mo_251867_c2
