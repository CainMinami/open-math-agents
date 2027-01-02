import OMAStatements.S_arxiv_2012_05118_c2
import Mathlib

namespace C2Proof_2012_05118

open Equiv OMA.S_arxiv_2012_05118_c2

/-- The swaps `swap i j` with `i ≤ j`. -/
noncomputable def T (n : ℕ) : Finset (Perm (Fin n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)).image
    (fun p => swap p.1 p.2)

/-- Permutations reachable in `t` steps. -/
noncomputable def P (n : ℕ) : ℕ → Finset (Perm (Fin n))
  | 0 => {1}
  | t + 1 => ((P n t) ×ˢ (T n)).image (fun p => p.1 * p.2)

theorem card_T (n : ℕ) : (T n).card ≤ n ^ 2 := by
  refine Finset.card_image_le.trans ?_
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_univ, sq]

theorem card_P (n : ℕ) : ∀ t, (P n t).card ≤ n ^ (2 * t) := by
  intro t
  induction t with
  | zero => simp [P]
  | succ t ih =>
    simp only [P]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    calc (P n t).card * (T n).card ≤ n ^ (2 * t) * n ^ 2 :=
          Nat.mul_le_mul ih (card_T n)
      _ = n ^ (2 * (t + 1)) := by ring

theorem step_supp (n : ℕ) (w : Fin n → ℝ) (ρ : Perm (Fin n)) (h : step n w ρ ≠ 0) :
    ρ ∈ T n := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  by_cases hc : i ≤ j ∧ ρ = swap i j
  · exact Finset.mem_image.2 ⟨(i, j), by simp [hc.1], hc.2.symm⟩
  · exact absurd (if_neg hc) hi

theorem dist_supp (n : ℕ) (w : Fin n → ℝ) : ∀ t σ, law n w t σ ≠ 0 → σ ∈ P n t := by
  intro t
  induction t with
  | zero =>
    intro σ h
    simp only [law] at h
    by_cases hσ : σ = 1
    · simp [P, hσ]
    · exact absurd (if_neg hσ) h
  | succ t ih =>
    intro σ h
    simp only [law] at h
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : law n w t τ ≠ 0 := left_ne_zero_of_mul hτ
    have h2 : step n w (τ⁻¹ * σ) ≠ 0 := right_ne_zero_of_mul hτ
    simp only [P]
    refine Finset.mem_image.2 ⟨(τ, τ⁻¹ * σ), Finset.mem_product.2 ⟨ih τ h1, step_supp n w _ h2⟩, ?_⟩
    simp

end C2Proof_2012_05118

open Equiv OMA.S_arxiv_2012_05118_c2 C2Proof_2012_05118 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_05118_c2.main := by
  intro n w t
  classical
  set u : ℝ := 1 / (n.factorial : ℝ) with hu
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hcardU : (Finset.univ : Finset (Perm (Fin n))).card = n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have key : ((Finset.univ \ P n t).card : ℝ) * u ≤ ∑ σ : Perm (Fin n), |law n w t σ - u| := by
    calc ((Finset.univ \ P n t).card : ℝ) * u = ∑ σ ∈ Finset.univ \ P n t, |law n w t σ - u| := by
          rw [Finset.sum_congr rfl (g := fun _ => u), Finset.sum_const, nsmul_eq_mul]
          intro σ hσ
          have : law n w t σ = 0 := by
            by_contra h
            exact (Finset.mem_sdiff.1 hσ).2 (dist_supp n w t σ h)
          rw [this, zero_sub, abs_neg, abs_of_pos (by positivity)]
      _ ≤ ∑ σ : Perm (Fin n), |law n w t σ - u| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun _ _ _ => abs_nonneg _)
  have hcard : ((Finset.univ \ P n t).card : ℝ) ≥ n.factorial - (n : ℝ) ^ (2 * t) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcardU]
    have h1 := card_P n t
    have h2 : (P n t).card ≤ n.factorial := by
      rw [← hcardU]; exact Finset.card_le_univ _
    rw [Nat.cast_sub h2]
    have : ((P n t).card : ℝ) ≤ (n : ℝ) ^ (2 * t) := by exact_mod_cast h1
    linarith
  unfold tv
  rw [← hu]
  have : (1 - (n : ℝ) ^ (2 * t) / n.factorial) = (n.factorial - (n : ℝ) ^ (2 * t)) * u := by
    rw [hu]; field_simp
  rw [this]
  have hu0 : 0 ≤ u := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hcard hu0]
