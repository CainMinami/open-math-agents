import OMAStatements.S_arxiv_2603_05100

namespace OMA.R_arxiv_2603_05100_R2

open OMA.S_arxiv_2603_05100

/-- No non-complete chordal graph is minimally t-tough for 1 < t <= 2. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ),
    G ≠ ⊤ → Chordal G → 1 < t → t ≤ 2 → ¬ MinimallyTough G t

/-- No non-complete chordal graph is minimally t-tough for t > 2. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ),
    G ≠ ⊤ → Chordal G → 2 < t → ¬ MinimallyTough G t

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_05100.main := by
  intro h1 h2 n G t htop hch ht
  rcases le_or_gt t 2 with hle | hgt
  · exact h1 n G t htop hch ht hle
  · exact h2 n G t htop hch hgt

end OMA.R_arxiv_2603_05100_R2
