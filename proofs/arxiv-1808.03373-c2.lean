import OMAStatements.S_arxiv_1808_03373_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03373_c2.main := by
  intro ι _ P w hP hw
  obtain ⟨s, hs, hmax⟩ := P.exists_max_image (fun t => ∑ i, t i * w i) hP
  refine ⟨s, hs, hmax, fun lam d ε hl hsum hd => ?_⟩
  have h1 : ∑ i, d i * w i + ε * ∑ i, w i = ∑ i, (d i + ε) * w i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∑ i, (d i + ε) * w i ≤ ∑ i, (∑ t ∈ P, lam t * t i) * w i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (hw i)
  have h3 : ∑ i, (∑ t ∈ P, lam t * t i) * w i = ∑ t ∈ P, lam t * ∑ i, t i * w i := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h4 : ∑ t ∈ P, lam t * ∑ i, t i * w i ≤ ∑ t ∈ P, lam t * ∑ i, s i * w i :=
    Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hmax t ht) (hl t ht)
  have h5 : ∑ t ∈ P, lam t * ∑ i, s i * w i = ∑ i, s i * w i := by
    rw [← Finset.sum_mul, hsum, one_mul]
  linarith
