import OMAStatements.S_mo_76592_c2

open OMA.S_mo_76592_c2 Real

private theorem pair_scale (s : ℝ) (x : ℝ × ℝ) (v : ℤ × ℤ) :
    pairing (s • x) v = s * pairing x v := by
  simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem phase_bound {Λ : AddSubgroup (ℤ × ℤ)} {N : ℕ} {v : ℤ × ℤ}
    (hv : v ∈ truncated Λ N) (x y : ℝ × ℝ) :
    |pairing x v - pairing y v| ≤ N * gap x y := by
  classical
  simp only [truncated, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
  have hx : |(v.1 : ℝ)| ≤ N := by
    rw [abs_of_nonneg (by exact_mod_cast hv.1.1.1 : (0 : ℝ) ≤ v.1)]
    exact_mod_cast hv.1.1.2
  have hy : |(v.2 : ℝ)| ≤ N := by
    rw [abs_of_nonneg (by exact_mod_cast hv.1.2.1 : (0 : ℝ) ≤ v.2)]
    exact_mod_cast hv.1.2.2
  unfold pairing gap
  rw [show x.1 * (v.1 : ℝ) + x.2 * v.2 - (y.1 * v.1 + y.2 * v.2) =
      (v.1 : ℝ) * (x.1 - y.1) + v.2 * (x.2 - y.2) by ring, mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hy (abs_nonneg _))

private theorem lower (Λ : AddSubgroup (ℤ × ℤ)) (N : ℕ) (w : ℝ × ℝ)
    (f : ℤ × ℤ → ℝ) (e : ℝ)
    (h : ∀ v ∈ truncated Λ N, f v - e ≤ Real.cos (pairing w v)) :
    (∑ v ∈ truncated Λ N, f v) - (truncated Λ N).card * e ≤ ‖kernel Λ N w‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  unfold kernel
  rw [Complex.re_sum]
  have he : (truncated Λ N).card * e = ∑ _v ∈ truncated Λ N, e := by
    simp [nsmul_eq_mul]
  rw [he, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  exact h v hv

private theorem cos_lower (a b e : ℝ) (h : |a - b| ≤ e) :
    Real.cos b - e ≤ Real.cos a := by
  have hb := (abs_le.mp ((Real.abs_cos_sub_cos_le a b).trans h)).1
  linarith

private theorem peak {Λ : AddSubgroup (ℤ × ℤ)} {N : ℕ} {ξ : ℝ × ℝ}
    (hξ : ξ ∈ dual Λ) (w : ℝ × ℝ) (e : ℝ)
    (h : ∀ v ∈ truncated Λ N, |pairing w v - 2 * π * pairing ξ v| ≤ e) :
    (truncated Λ N).card * (1 - e) ≤ ‖kernel Λ N w‖ := by
  classical
  have H := lower Λ N w (fun _ => 1) e (by
    intro v hv
    have hv' : v ∈ Λ := (Finset.mem_filter.mp hv).2
    obtain ⟨k, hk⟩ := hξ v hv'
    have hc := cos_lower _ _ _ (h v hv)
    rw [hk, mul_comm (2 * π), Real.cos_int_mul_two_pi] at hc
    exact hc)
  simpa [mul_sub] using H

theorem OMA.solution : type_of% @OMA.S_mo_76592_c2.main := by
  intro Λ N hN ξ hξ w r hr
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : ∀ v ∈ truncated Λ N, |pairing w v - N * pairing ξ v| ≤ N * r := by
    intro v hv
    rw [← pair_scale]
    exact (phase_bound hv _ _).trans (mul_le_mul_of_nonneg_left hr hn.le)
  refine ⟨lower Λ N w (fun v => Real.cos (N * pairing ξ v)) (N * r)
    (fun v hv => cos_lower _ _ _ (hb v hv)), ?_, ?_⟩
  · apply peak hξ
    intro v hv
    rw [pair_scale]
    have hs : 2 * π / N * (N : ℝ) = 2 * π := div_mul_cancel₀ _ hn.ne'
    calc
      _ = |(2 * π / N) * (pairing w v - N * pairing ξ v)| := by
        rw [mul_sub, ← mul_assoc, hs]
      _ ≤ (2 * π / N) * (N * r) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π / N)]
        exact mul_le_mul_of_nonneg_left (hb v hv) (by positivity)
      _ = _ := by rw [← mul_assoc, hs]
  · apply peak hξ
    intro v hv
    rw [← pair_scale]
    exact phase_bound hv _ _

