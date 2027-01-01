import OMAStatements.S_mo_355873_c2

namespace OMA.S_mo_355873_c2
variable {K L : Type} [NormedField K] [CompleteSpace K] [NormedField L]
  [IsUltrametricDist L] [NormedAlgebra K L] (B : PowerBasis K L)

private lemma gap (i : Fin B.dim) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : L, B.basis i - x ∈ lower B i → d ≤ ‖x‖ := by
  have hi : B.basis i ∉ lower B i := by
    intro h
    have hs := B.basis.mem_span_image.mp h
    exact lt_irrefl i (hs (show i ∈ (B.basis.repr (B.basis i)).support by rw [Module.Basis.repr_self]; simp))
  by_cases hn : ∃ x : K, x ≠ 0 ∧ ‖x‖ ≠ 1
  · let := NontriviallyNormedField.ofNormNeOne hn
    let := B.finite
    obtain ⟨d, hd, h⟩ := Metric.isOpen_iff.mp
      (lower B i).closed_of_finiteDimensional.isOpen_compl (B.basis i) hi
    refine ⟨d, hd, fun x hx => le_of_not_gt fun hlt => ?_⟩
    apply h _ hx
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, sub_sub_cancel]
    exact hlt
  · push Not at hn
    have small (x : L) : ‖x‖ ≤ 1 := by
      let M := ∑ j, ‖B.basis j‖
      have hb (z : L) : ‖z‖ ≤ M := by
        conv_lhs => rw [← B.basis.sum_repr z]
        apply norm_sum_le_of_le
        intro j _
        rw [norm_smul]
        by_cases h : B.basis.repr z j = 0
        · simp [h]
        · rw [hn _ h, one_mul]
      by_contra! h
      obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt M h
      exact hn'.not_ge (by simpa only [norm_pow] using hb (x ^ n))
    refine ⟨1, one_pos, fun x hx => ?_⟩
    have h : x ≠ 0 := by
      rintro rfl
      exact hi (by simpa using hx)
    calc
      (1 : ℝ) = ‖x⁻¹‖ * ‖x‖ := by rw [← norm_mul, inv_mul_cancel₀ h, norm_one]
      _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) (small _)

private lemma terminate (i : Fin B.dim) :
    (∃ x, Reduced B i x) ∧
    ¬ ∃ u : ℕ → L, u 0 = B.gen ^ (i : ℕ) ∧
      ∀ m, u m - u (m+1) ∈ lower B i ∧ 2 * ‖u (m+1)‖ ≤ ‖u m‖ := by
  obtain ⟨d, hd, hgap⟩ := gap B i
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖B.basis i‖ / d) (by norm_num : (1:ℝ) < 2)
  have hbound := (div_lt_iff₀ hd).mp hN
  constructor
  · suffices ∀ n : ℕ, ∀ x : L, B.basis i - x ∈ lower B i →
        ‖x‖ < 2^n * d → ∃ z, Reduced B i z from
      this N _ (by rw [sub_self]; exact Submodule.zero_mem _) hbound
    intro n
    induction n with
    | zero =>
      intro x hx h
      rw [pow_zero, one_mul] at h
      exact (h.not_ge (hgap _ hx)).elim
    | succ n ih =>
      intro x hx h
      by_cases hr : CanReduce B i x
      · obtain ⟨y, hy, hxy⟩ := hr
        apply ih (x-y)
        · rw [sub_sub_eq_add_sub, add_sub_right_comm]
          exact (lower B i).add_mem hx hy
        · rw [pow_succ] at h
          linarith
      · exact ⟨x, by rw [← B.basis_eq_pow]; exact hx, hr⟩
  · rintro ⟨u, hu, hstep⟩
    rw [← B.basis_eq_pow] at hu
    have H (m : ℕ) : B.basis i - u m ∈ lower B i ∧ 2^m * ‖u m‖ ≤ ‖B.basis i‖ := by
      induction m with
      | zero => simp [hu]
      | succ m ih =>
        constructor
        · convert (lower B i).add_mem ih.1 (hstep m).1 using 1
          abel
        · rw [pow_succ, mul_assoc]
          exact (mul_le_mul_of_nonneg_left (hstep m).2 (by positivity)).trans ih.2
    exact hbound.not_ge ((mul_le_mul_of_nonneg_left (hgap _ (H N).1)
      (by positivity : (0:ℝ) ≤ 2^N)).trans (H N).2)

omit [CompleteSpace K] [IsUltrametricDist L] in
private lemma leading (i : Fin B.dim) (v : L) (hv : Reduced B i v)
    (c : K) (z : L) (hz : z ∈ lower B i) :
    ‖c‖ * max 1 ‖B.basis i‖ ≤
      max 1 (2 * max 1 ‖B.basis i‖ / ‖v‖) * ‖c • B.basis i + z‖ := by
  have hmem := hv.1
  rw [← B.basis_eq_pow] at hmem
  have hp : 0 < ‖v‖ := by
    apply lt_of_not_ge
    intro h
    exact hv.2 ⟨0, Submodule.zero_mem _, by rw [sub_zero]; linarith⟩
  by_cases hc : c = 0
  · rw [hc, norm_zero, zero_mul]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg _)
  have ht : ‖v‖ ≤ 2 * ‖B.basis i + c⁻¹ • z‖ := by
    apply le_of_not_gt
    intro h
    apply hv.2
    refine ⟨-((B.basis i - v) + c⁻¹ • z),
      (lower B i).neg_mem ((lower B i).add_mem hmem ((lower B i).smul_mem _ hz)), ?_⟩
    rw [show v - -((B.basis i - v) + c⁻¹ • z) = B.basis i + c⁻¹ • z by abel]
    exact h.le
  have hc' : ‖c‖ * ‖v‖ ≤ 2 * ‖c • B.basis i + z‖ := by
    have h := mul_le_mul_of_nonneg_left ht (norm_nonneg c)
    rwa [mul_left_comm, ← norm_smul c (B.basis i + c⁻¹ • z), smul_add, smul_inv_smul₀ hc] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  convert mul_le_mul_of_nonneg_right hc' (show 0 ≤ max 1 ‖B.basis i‖ by positivity) using 1 <;> ring

end OMA.S_mo_355873_c2

open OMA.S_mo_355873_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_355873_c2.main := by
  intro K L _ _ _ _ _ _ B
  refine ⟨terminate B, ?_⟩
  intro v hv a i
  let F (j : Fin B.dim) := max 1 (2 * max 1 ‖B.basis j‖ / ‖v j‖)
  have hF (j) : 1 ≤ F j := le_max_left _ _
  let S (s : Finset (Fin B.dim)) := ∑ j ∈ s, a j • B.basis j
  suffices ∀ s : Finset (Fin B.dim), i ∈ s → ‖a i‖ ≤ (∏ j ∈ s, F j) * ‖S s‖ by
    simpa only [S, F, B.basis_eq_pow] using this Finset.univ (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s hlt ih =>
    intro hi
    have hj : j ∉ s := fun h => lt_irrefl j (hlt j h)
    have hz : S s ∈ lower B j := by
      apply Submodule.sum_mem
      intro k hk
      exact (lower B j).smul_mem _ (Submodule.subset_span ⟨k, hlt k hk, rfl⟩)
    have hlead := leading B j _ (hv j) (a j) _ hz
    have he : S (insert j s) = a j • B.basis j + S s := Finset.sum_insert hj
    rw [he, Finset.prod_insert hj, mul_comm (F j), mul_assoc]
    rcases Finset.mem_insert.mp hi with rfl | his
    · have hprod : 1 ≤ ∏ k ∈ s, F k := Finset.one_le_prod fun k _ => hF k
      apply le_trans _ (le_mul_of_one_le_left
        (mul_nonneg (zero_le_one.trans (hF i)) (norm_nonneg _)) hprod)
      exact (le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)).trans hlead
    · apply le_trans (ih his)
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => zero_le_one.trans (hF k))
      have h := IsUltrametricDist.norm_add_le_max (-(a j • B.basis j)) (a j • B.basis j + S s)
      rw [neg_add_cancel_left, norm_neg, norm_smul] at h
      exact h.trans (max_le ((mul_le_mul_of_nonneg_left (le_max_right _ _)
        (norm_nonneg _)).trans hlead) (le_mul_of_one_le_left (norm_nonneg _) (hF j)))
