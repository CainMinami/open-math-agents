import OMAStatements.S_arxiv_1805_03603_c2
import Mathlib

namespace W01G

open OMA.S_arxiv_1805_03603_c2

theorem front {R : Type*} [Ring R] : ∀ (m : ℕ) (A : ℕ → R),
    P A (m + 2) = A 0 * P (fun i => A (i + 1)) (m + 1) + P (fun i => A (i + 2)) m ∧
    P A (m + 3) = A 0 * P (fun i => A (i + 1)) (m + 2) + P (fun i => A (i + 2)) (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro A
    constructor
    · simp only [P] <;> noncomm_ring
    · simp only [P] <;> noncomm_ring
  | succ k ih =>
    intro A
    refine ⟨(ih A).2, ?_⟩
    have h1 := (ih A).1
    have h2 := (ih A).2
    show P A (k + 3) * A (k + 3) + P A (k + 2) = _
    rw [h2, h1]
    show _ = A 0 * (P (fun i => A (i + 1)) (k + 2) * A (k + 3) + P (fun i => A (i + 1)) (k + 1)) +
      (P (fun i => A (i + 2)) (k + 1) * A (k + 3) + P (fun i => A (i + 2)) k)
    noncomm_ring

theorem trans {K : Type} [CommRing K] {n : ℕ} : ∀ (m : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) K),
    (P A m).transpose = (-1 : K) ^ m • Q (fun i => (A i).transpose) m ∧
    (P A (m + 1)).transpose = (-1 : K) ^ (m + 1) • Q (fun i => (A i).transpose) (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro A
    constructor
    · simp [P, Q]
    · simp [P, Q]
  | succ k ih =>
    intro A
    refine ⟨(ih A).2, ?_⟩
    rw [(front k A).1]
    rw [Matrix.transpose_add, Matrix.transpose_mul, (ih (fun i => A (i + 1))).2,
      (ih (fun i => A (i + 2))).1]
    show _ = (-1 : K) ^ (k + 2) • (-Q (fun i => (A (i + 1)).transpose) (k + 1) * (A 0).transpose +
      Q (fun i => (A (i + 2)).transpose) k)
    rw [Matrix.smul_mul, smul_add, Matrix.neg_mul, smul_neg, ← neg_smul]
    congr 2 <;> ring

end W01G

open OMA.S_arxiv_1805_03603_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_03603_c2.main := by
  intro K _ n A m
  have ht := (W01G.trans m A).1
  refine ⟨(W01G.front m A).1, ht, ?_⟩
  have hs : IsUnit ((-1 : K) ^ m) := (isUnit_neg_one (α := K)).pow m
  rw [← Matrix.isUnit_transpose, ht, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_smul, Fintype.card_fin, IsUnit.mul_iff]
  exact ⟨fun h => h.2, fun h => ⟨hs.pow n, h⟩⟩
