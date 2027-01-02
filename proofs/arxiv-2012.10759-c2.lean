import OMAStatements.S_arxiv_2012_10759_c2
import Mathlib

namespace WE02b

open OMA.S_arxiv_2012_10759_c2

lemma sin_pos {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) : 0 < Real.sin (halfAngle n j) := by
  rw [Finset.mem_Ico] at hj
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
  have hjn : (j : ℝ) < n := by exact_mod_cast hj.2
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold halfAngle; positivity
  · unfold halfAngle
    rw [div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]

lemma rel0 (n j : ℕ) : rel n j 0 = Real.cos (2 * halfAngle n j) - 1 := if_pos rfl

lemma rel1 (n j : ℕ) : rel n j 1 = Real.sin (2 * halfAngle n j) := if_neg (by decide)

lemma dist_eq {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) :
    dist0 n j = 2 * Real.sin (halfAngle n j) := by
  have hs := sin_pos hj
  unfold dist0
  rw [rel0, rel1]
  have h : (Real.cos (2 * halfAngle n j) - 1) ^ 2 + Real.sin (2 * halfAngle n j) ^ 2 =
      (2 * Real.sin (halfAngle n j)) ^ 2 := by
    rw [Real.cos_two_mul, Real.sin_two_mul]
    have := Real.sin_sq_add_cos_sq (halfAngle n j)
    nlinarith [this]
  rw [h, Real.sqrt_sq (by linarith)]

lemma term0 {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) :
    rel n j 0 / dist0 n j ^ 3 = -(1 / 4 * (1 / Real.sin (halfAngle n j))) := by
  have hs := sin_pos hj
  rw [dist_eq hj]
  rw [rel0]
  rw [Real.cos_two_mul, Real.cos_sq']
  field_simp
  ring

lemma term1 {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) :
    rel n j 1 / dist0 n j ^ 3 =
      Real.cos (halfAngle n j) / (4 * Real.sin (halfAngle n j) ^ 2) := by
  have hs := sin_pos hj
  rw [dist_eq hj]
  rw [rel1]
  rw [Real.sin_two_mul]
  field_simp
  ring

lemma reflect {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) :
    halfAngle n (n - j) = Real.pi - halfAngle n j := by
  rw [Finset.mem_Ico] at hj
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold halfAngle
  rw [Nat.cast_sub hj.2.le]
  field_simp

lemma sum1 (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, Real.cos (halfAngle n j) / (4 * Real.sin (halfAngle n j) ^ 2) = 0 := by
  set f : ℕ → ℝ := fun j => Real.cos (halfAngle n j) / (4 * Real.sin (halfAngle n j) ^ 2)
  have hS : ∑ j ∈ Finset.Ico 1 n, f j = ∑ j ∈ Finset.Ico 1 n, f (n - j) := by
    apply Finset.sum_nbij' (fun j => n - j) (fun j => n - j)
    all_goals intro j hj
    all_goals try simp only [Finset.mem_coe, Finset.mem_Ico] at hj ⊢
    · omega
    · omega
    · show n - (n - j) = j
      omega
    · show n - (n - j) = j
      omega
    · show f j = f (n - (n - j))
      congr 1
      omega
  have hneg : ∀ j ∈ Finset.Ico 1 n, f (n - j) = - f j := by
    intro j hj
    simp only [f]
    rw [reflect hj, Real.cos_pi_sub, Real.sin_pi_sub]
    ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hS
  linarith

end WE02b

open OMA.S_arxiv_2012_10759_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759_c2.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · unfold omegaSq
    apply mul_pos (by norm_num)
    apply Finset.sum_pos
    · intro j hj
      exact one_div_pos.2 (WE02b.sin_pos hj)
    · exact ⟨1, Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩⟩
  · unfold pull omegaSq
    rw [Finset.sum_congr rfl (fun j hj => WE02b.term0 hj), Finset.sum_neg_distrib,
      Finset.mul_sum]
  · unfold pull
    rw [Finset.sum_congr rfl (fun j hj => WE02b.term1 hj)]
    exact WE02b.sum1 n
