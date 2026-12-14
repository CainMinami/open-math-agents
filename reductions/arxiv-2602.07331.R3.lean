import OMAStatements.S_arxiv_2602_07331

namespace OMA.R_arxiv_2602_07331_R3

open OMA.S_arxiv_2602_07331

/-- Every d-regular cycle-conformal brace (d >= 2) is isomorphic to K_{d,d}. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsBrace G → IsCycleConformal G →
    ∀ d : ℕ, 2 ≤ d → (∀ v : Fin n, (G.neighborSet v).ncard = d) →
      IsCompleteBipartite G d d

/-- Every cycle-conformal brace is a complete bipartite graph. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsBrace G → IsCycleConformal G →
    ∃ a b : ℕ, IsCompleteBipartite G a b

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_07331.main := fun h1 h2 =>
  ⟨h1, h2⟩

end OMA.R_arxiv_2602_07331_R3
