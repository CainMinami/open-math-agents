import OMAStatements.S_arxiv_2401_14927_c2

-- Reduction arxiv-2401.14927-c2.R1 of The Alexander polynomial of an Eulerian digraph has log-concave coefficients
-- Splits Conjecture 1.6 into the symmetric case (Proposition 5.2 of arXiv:2401.14927) and the non-symmetric case.

namespace OMA.R_arxiv_2401_14927_c2_R1

open OMA.S_arxiv_2401_14927_c2

/-- Symmetric Eulerian digraphs: equal multiplicities in both directions (Proposition 5.2). -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → ℕ),
    IsEulerian A → (∀ i j, A i j = A j i) →
    (∀ k : ℕ, (alexander A).coeff k * (alexander A).coeff (k + 2) ≤
      (alexander A).coeff (k + 1) ^ 2) ∧
    (∀ i j l : ℕ, i < j → j < l → (alexander A).coeff i ≠ 0 → (alexander A).coeff l ≠ 0 →
      (alexander A).coeff j ≠ 0)

/-- Non-symmetric Eulerian digraphs. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → ℕ),
    IsEulerian A → (∃ i j, A i j ≠ A j i) →
    (∀ k : ℕ, (alexander A).coeff k * (alexander A).coeff (k + 2) ≤
      (alexander A).coeff (k + 1) ^ 2) ∧
    (∀ i j l : ℕ, i < j → j < l → (alexander A).coeff i ≠ 0 → (alexander A).coeff l ≠ 0 →
      (alexander A).coeff j ≠ 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2401_14927_c2.main := by
  intro h1 h2 n A hE
  by_cases hsym : ∀ i j, A i j = A j i
  · exact h1 n A hE hsym
  · push Not at hsym
    exact h2 n A hE hsym

end OMA.R_arxiv_2401_14927_c2_R1
