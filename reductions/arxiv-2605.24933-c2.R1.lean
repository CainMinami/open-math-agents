import OMAStatements.S_arxiv_2605_24933_c2

-- Reduction arxiv-2605.24933-c2.R1 of Binomial Edge Ideals of König Type
-- Credit: @adavidzh

namespace OMA.R_arxiv_2605_24933_c2_R1
open OMA.S_arxiv_2605_24933_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), Nonempty V → ATFree G →
    ∃ q : ℕ, IsLeast {m : ℕ | HasPathCover G m} q ∧
      IsGreatest {m : ℤ | ∃ S : Finset V, m = (componentsWithout G S : ℤ) - (S.card : ℤ)}
        (q : ℤ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), ¬ Nonempty V → ATFree G →
    ∃ q : ℕ, IsLeast {m : ℕ | HasPathCover G m} q ∧
      IsGreatest {m : ℤ | ∃ S : Finset V, m = (componentsWithout G S : ℤ) - (S.card : ℤ)}
        (q : ℤ)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2605_24933_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G hc
  · exact @h2 V _inst1 _inst2 G hc

end OMA.R_arxiv_2605_24933_c2_R1
