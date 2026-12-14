import OMAStatements.S_arxiv_2602_21578

namespace OMA.R_arxiv_2602_21578_R3

open OMA.S_arxiv_2602_21578

/-- Equivariant injection in the anticommuting (dimension 2) cohomology ring. -/
def H1 : Prop :=
  ∀ i j k l : ℕ, 0 < i → i < j → j ≤ k → k < l → i + l = j + k →
    ∀ n : ℕ, HasEquivariantInjection true n i j k l

/-- Equivariant injection in the commuting (dimension 3) cohomology ring. -/
def H2 : Prop :=
  ∀ i j k l : ℕ, 0 < i → i < j → j ≤ k → k < l → i + l = j + k →
    ∀ n : ℕ, HasEquivariantInjection false n i j k l

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_21578.main := by
  intro h1 h2 i j k l hi hij hjk hkl hsum n
  exact ⟨h1 i j k l hi hij hjk hkl hsum n, h2 i j k l hi hij hjk hkl hsum n⟩

end OMA.R_arxiv_2602_21578_R3
