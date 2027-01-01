import OMAStatements.S_arxiv_2003_12123_c2
import Mathlib

namespace W03e

open OMA.S_arxiv_2003_12123_c2

/-- The pattern claim for a single ordered pair of triples. -/
def Pat (lt : ℕ → ℕ → Prop) (x y z x' y' z' : ℕ) : Prop :=
  (lt y x ∧ ¬ lt z y ∧ ¬ lt y' x' ∧ lt z' y') ∨ (¬ lt y x ∧ lt z y ∧ lt y' x' ∧ ¬ lt z' y')

lemma pat_symm (lt : ℕ → ℕ → Prop) (x y z x' y' z' : ℕ) :
    Pat lt x y z x' y' z' → Pat lt x' y' z' x y z := by
  unfold Pat; tauto

lemma pair_pat (lt : ℕ → ℕ → Prop) (x y z x' y' z' p1 p2 p3 q1 q2 q3 : ℕ)
    (h : Pat lt p1 p2 p3 q1 q2 q3)
    (hp : Pair (x, y, z) (x', y', z') (p1, p2, p3) (q1, q2, q3)) :
    Pat lt x y z x' y' z' := by
  simp only [Pair, Prod.mk.injEq] at hp
  rcases hp with ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · exact h
  · exact pat_symm lt _ _ _ _ _ _ h

end W03e

open OMA.S_arxiv_2003_12123_c2 W03e in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123_c2.main := by
  intro lt hlt x y z x' y' z' hm
  show Pat lt x y z x' y' z'
  obtain ⟨a, b, c, hab, hbc, hac, hcase⟩ := hm
  have nba : ¬ lt b a := fun h => absurd (hlt _ _ h) (by omega)
  have ncb : ¬ lt c b := fun h => absurd (hlt _ _ h) (by omega)
  have nca : ¬ lt c a := fun h => absurd (hlt _ _ h) (by omega)
  rcases hcase with ⟨hi1, hi2, hp⟩ | ⟨h1, hi2, hp | hp⟩ | ⟨hi1, h2, hp | hp⟩ |
      ⟨h1, h2, hp | hp⟩ <;>
    refine pair_pat lt x y z x' y' z' _ _ _ _ _ _ ?_ hp <;>
    simp only [Pat] <;> (try simp only [Inc] at *) <;> tauto
