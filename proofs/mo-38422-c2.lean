import OMAStatements.S_mo_38422_c2

open Filter Complex OMA.S_mo_38422_c2
open scoped Topology

namespace MO38422

private lemma growth (s : Finset ℝ) (c : ℝ → ℂ) :
    ExpType (fun z : ℂ => ∑ t ∈ s, c t * exp (I * t * z)) := by
  refine ⟨by fun_prop, (∑ t ∈ s, ‖c t‖) + 1, (∑ t ∈ s, |t|) + 1,
    by positivity, by positivity, ?_⟩
  intro z
  let A := (∑ t ∈ s, |t|) + 1
  calc
    _ ≤ ∑ t ∈ s, ‖c t * exp (I * t * z)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ s, ‖c t‖ * Real.exp (A * ‖z‖) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [norm_mul, norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      refine (re_le_norm _).trans ?_
      simp only [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (Finset.single_le_sum (f := fun x : ℝ => |x|)
        (fun x _ => abs_nonneg x) ht).trans (le_add_of_nonneg_right zero_le_one)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

private lemma side (s : Finset ℝ) (c : ℝ → ℂ) (hs : s.Nonempty)
    (hc : ∀ t ∈ s, c t ≠ 0) (d : ℝ) (hd : d = 1 ∨ d = -1) :
    ∃ B : ℝ, ∀ z : ℂ, (∑ t ∈ s, c t * exp (I * t * z)) = 0 → d * z.im ≤ B := by
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun t => d * t) hs
  let R := fun (t y : ℝ) => ‖c t‖ * Real.exp ((d * a - d * t) * y)
  have lim : Tendsto (fun y => ∑ t ∈ s.erase a, R t y) atTop (𝓝 0) := by
    have h : ∀ t ∈ s.erase a, Tendsto (R t) atTop (𝓝 0) := by
      intro t ht
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ht
      have hlt : d * a - d * t < 0 := by
        apply sub_neg.mpr
        apply lt_of_le_of_ne (hmin t hmem)
        intro e
        exact hne (mul_left_cancel₀ (show d ≠ 0 by rcases hd with rfl | rfl <;> norm_num) e.symm)
      have hbot : Tendsto (fun y : ℝ => (d * a - d * t) * y) atTop atBot :=
        by
          rw [← tendsto_const_mul_atTop_of_neg (show (-1 : ℝ) < 0 by norm_num)]
          simp only [← mul_assoc]
          exact tendsto_id.const_mul_atTop (by linarith)
      simpa [R, Function.comp_def] using
        (Real.tendsto_exp_atBot.comp hbot).const_mul ‖c t‖
    simpa using tendsto_finsetSum (a := fun _ => (0 : ℝ)) (s.erase a) h
  obtain ⟨B, hB⟩ := eventually_atTop.1 (lim.eventually
    (gt_mem_nhds (norm_pos_iff.mpr (hc a ha))))
  refine ⟨B, fun z hz => ?_⟩
  by_contra! hlarge
  let F := fun t : ℝ => c t * exp (I * t * z) * exp (-(I * a * z))
  have hn (t : ℝ) : ‖F t‖ = R t (d * z.im) := by
    dsimp [F, R]
    rw [mul_assoc, ← exp_add, norm_mul, norm_exp]
    congr 2
    rcases hd with rfl | rfl <;> simp [mul_re, mul_im] <;> ring
  have he : ∑ t ∈ s, F t = 0 := by
    dsimp [F]
    rw [← Finset.sum_mul, hz, zero_mul]
  rw [← Finset.sum_erase_add _ _ ha] at he
  have eq := eq_neg_of_add_eq_zero_left he
  have hle := norm_sum_le (s.erase a) F
  rw [eq, norm_neg, hn] at hle
  simp only [hn] at hle
  have hl : R a (d * z.im) = ‖c a‖ := by simp [R]
  rw [hl] at hle
  exact (hB _ hlarge.le).not_ge hle
end MO38422

open MO38422

theorem OMA.solution : type_of% @OMA.S_mo_38422_c2.main := by
  constructor
  · rintro f ⟨s, c, hf⟩ hne
    let u := s.filter (fun t => c t ≠ 0)
    have hu (z : ℂ) : f z = ∑ t ∈ u, c t * exp (I * t * z) := by
      rw [hf]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro t ht h
      have hzero : c t = 0 := by simpa [u, ht] using h
      rw [hzero, zero_mul]
    have hnon : u.Nonempty := by
      by_contra h
      apply hne
      funext z
      rw [hu, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
      rfl
    have hc : ∀ t ∈ u, c t ≠ 0 := fun _ ht => (Finset.mem_filter.mp ht).2
    obtain ⟨B, hB⟩ := side u c hnon hc 1 (.inl rfl)
    obtain ⟨D, hD⟩ := side u c hnon hc (-1) (.inr rfl)
    refine ⟨by rw [funext hu]; exact growth u c, max B D, ?_⟩
    intro z hz
    rw [hu] at hz
    rw [abs_le]
    constructor
    · linarith [hD z hz, le_max_right B D]
    · linarith [hB z hz, le_max_left B D]
  · refine ⟨fun z => exp z - 1, ⟨by fun_prop, 2, 1, by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
    · intro z
      refine (norm_sub_le _ _).trans ?_
      rw [norm_exp, norm_one, one_mul]
      linarith [Real.exp_le_exp.mpr (re_le_norm z), Real.one_le_exp (norm_nonneg z)]
    · intro h
      have he : exp 1 = 1 := sub_eq_zero.mp (congrFun h 1)
      have hn := congrArg norm he
      rw [norm_exp, one_re, norm_one] at hn
      exact (Real.exp_lt_exp.mpr zero_lt_one).ne (by rw [Real.exp_zero, hn])
    · intro B
      have hp : 0 < 2 * Real.pi := by positivity
      obtain ⟨n, hn⟩ := exists_nat_gt (B / (2 * Real.pi))
      refine ⟨n * (2 * Real.pi), (div_lt_iff₀ hp).mp hn, ?_⟩
      push_cast
      rw [show I * (↑n * (2 * ↑Real.pi)) = (n : ℂ) * (2 * ↑Real.pi * I) by ring,
        exp_nat_mul, exp_two_pi_mul_I, one_pow, sub_self]
