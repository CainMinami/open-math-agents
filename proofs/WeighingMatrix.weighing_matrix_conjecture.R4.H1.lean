import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R4

/-
Proof of `WeighingMatrix.weighing_matrix_conjecture.R4.H1` (Sylvester 1867 & Geramita-Seberry):
iterated Sylvester doubling from `W(1, 1)` and `W(4, 3)` constructs `W(2^r, 2^r)` and
`W(4 * 2^r, 3 * 2^r)` for every `r : ℕ`, and diagonal block repetition lifts them to `W(4 * m, w)`
whenever the order divides `4 * m`.
-/

namespace OMA.WeighingMatrixR4H1

open WeighingMatrix OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4

/-- Sylvester's Hadamard matrix `W(2^r, 2^r)` for every `r : ℕ`. -/
lemma exists_sylvester (r : ℕ) : ∃ W, IsWeighingMatrix (n := 2 ^ r) (2 ^ r) W := by
  induction r with
  | zero =>
    exact ⟨1, isWeighingMatrix_one 1⟩
  | succ r ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := sylvesterDouble hA
    have heq : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    rw [heq]
    exact ⟨B, hB⟩

/-- Iterated Sylvester doubling of `W(4, 3)` produces `W(4 * 2^r, 3 * 2^r)` for every `r : ℕ`. -/
lemma exists_three_dyadic (r : ℕ) : ∃ W, IsWeighingMatrix (n := 4 * 2 ^ r) (3 * 2 ^ r) W := by
  induction r with
  | zero =>
    simpa using exists_w4_3
  | succ r ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := sylvesterDouble hA
    have hn : 4 * 2 ^ (r + 1) = 2 * (4 * 2 ^ r) := by ring
    have hw : 3 * 2 ^ (r + 1) = 2 * (3 * 2 ^ r) := by ring
    rw [hn, hw]
    exact ⟨B, hB⟩

end OMA.WeighingMatrixR4H1

theorem OMA.solution :
    OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4.H1 := by
  intro m w _ _ _ ⟨r, hr⟩
  rcases hr with ⟨rfl, k, hk⟩ | ⟨rfl, k, hk⟩
  · obtain ⟨A, hA⟩ := OMA.WeighingMatrixR4H1.exists_sylvester r
    obtain ⟨B, hB⟩ := OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4.blockRepeat k hA
    have heq : 4 * m = k * 2 ^ r := by rw [hk, Nat.mul_comm]
    exact OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4.pack_iso (finCongr heq) B hB.1 hB.2
  · obtain ⟨A, hA⟩ := OMA.WeighingMatrixR4H1.exists_three_dyadic r
    obtain ⟨B, hB⟩ := OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4.blockRepeat k hA
    have heq : 4 * m = k * (4 * 2 ^ r) := by rw [hk, Nat.mul_comm]
    exact OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4.pack_iso (finCongr heq) B hB.1 hB.2
