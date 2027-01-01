import OMAStatements.S_mo_458768_c2

open Filter Topology OMA.S_mo_458768_c2

namespace CMPAcceleration

variable {H β : ℝ}

lemma term_nonneg (h : 0 ≤ H) (β : ℝ) (k : ℕ) : 0 ≤ term H β k := by
  unfold term
  positivity

lemma step (h : 0 ≤ H) (β : ℝ) (k : ℕ) :
    term H β (k+1) = term H β k * ratio H β k := by
  unfold term ratio
  rw [← Real.mul_rpow (by positivity) (by positivity), pow_succ, Nat.factorial_succ]
  push_cast
  congr 1
  rw [div_mul_eq_div_div]; ring

lemma decreasing (h : 0 ≤ H) (b : 0 < β) : Antitone (ratio H β) := by
  intro i j hij
  unfold ratio
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left h (by positivity) (by gcongr)) b.le

lemma variation (h : 0 ≤ H) (b : 0 < β) (u : β < 1) (k : ℕ) :
    ratio H β k - ratio H β (k+1) ≤ ratio H β (k+1) * (β / (k+1 : ℝ)) := by
  have he : ratio H β k = ratio H β (k+1) * (1 + 1 / (k+1 : ℝ)) ^ β := by
    unfold ratio
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    push_cast
    congr 1
    field_simp
  have hr : 0 ≤ ratio H β (k+1) := by unfold ratio; positivity
  have hb := rpow_one_add_le_one_add_mul_self
    (show (-1 : ℝ) ≤ 1 / (k+1 : ℝ) by linarith [show (0 : ℝ) ≤ 1 / (k+1 : ℝ) by positivity]) b.le u.le
  rw [he, sub_le_iff_le_add]
  exact (mul_le_mul_of_nonneg_left hb hr).trans_eq (by ring)

lemma partial_step (H β : ℝ) (k : ℕ) :
    partialSum H β (k+1) = partialSum H β k + term H β k :=
  Finset.sum_range_succ _ _

-- The drop of the extrapolant is controlled by the next unused term.
lemma drop_bound (h : 0 ≤ H) (b : 0 < β) (u : β < 1)
    {n k : ℕ} (hn : ratio H β n < 1) (hk : n ≤ k) :
    0 ≤ aitken H β k - aitken H β (k+1) ∧
    aitken H β k - aitken H β (k+1) ≤
      β / (((n : ℝ)+1) * (1-ratio H β n)^2) * term H β (k+2) := by
  have hm := decreasing h b
  have h1 := hm hk
  have h2 := hm (Nat.le_succ k)
  have pn := sub_pos.mpr hn
  have pk := sub_pos.mpr (h1.trans_lt hn)
  have ps := sub_pos.mpr (h2.trans_lt (h1.trans_lt hn))
  have ht := term_nonneg h β (k+1)
  have he : aitken H β k - aitken H β (k+1) =
      term H β (k+1) * (ratio H β k - ratio H β (k+1)) /
        ((1-ratio H β k) * (1-ratio H β (k+1))) := by
    unfold aitken
    rw [partial_step, step h β k]
    field_simp
    ring
  rw [he]
  refine ⟨div_nonneg (mul_nonneg ht (sub_nonneg.mpr h2)) (mul_pos pk ps).le, ?_⟩
  have hd : (1-ratio H β n)^2 ≤ (1-ratio H β k) * (1-ratio H β (k+1)) := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_left h1 _) (sub_le_sub_left (h2.trans h1) _) pn.le pk.le
  have hr : 0 ≤ ratio H β (k+1) := by unfold ratio; positivity
  have hv := (variation h b u k).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left b.le (by positivity : (0 : ℝ) < n+1) (by gcongr)) hr)
  calc
    _ ≤ term H β (k+1) * (ratio H β (k+1) * (β / (n+1 : ℝ))) /
          ((1-ratio H β n)^2) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv ht) (mul_pos pk ps).le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hd)
    _ = _ := by rw [step h β (k+1), div_mul_eq_div_div]; ring

end CMPAcceleration

open CMPAcceleration

theorem OMA.solution : type_of% @OMA.S_mo_458768_c2.main := by
  intro H β h b u
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hr : Tendsto (ratio H β) atTop (𝓝 0) := by
    have lim := (hx.const_div_atTop H).rpow_const (p := β) (Or.inr b.le)
    rw [Real.zero_rpow b.ne'] at lim
    exact lim
  have hs : Summable (term H β) := by
    apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num)
    filter_upwards [hr.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with k hk
    rw [Real.norm_of_nonneg (term_nonneg h β _), Real.norm_of_nonneg (term_nonneg h β _),
      step h β, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hk) (term_nonneg h β k)
  let Z := ∑' k, term H β k
  have hp : Tendsto (partialSum H β) atTop (𝓝 Z) := hs.hasSum.tendsto_sum_nat
  have hd : Tendsto (fun k => 1 - ratio H β k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hr
  have ha : Tendsto (aitken H β) atTop (𝓝 Z) := by
    have lim := hp.add (hs.tendsto_atTop_zero.div hd one_ne_zero)
    rw [zero_div, add_zero] at lim
    exact lim
  refine ⟨hs, ha, ?_, ?_⟩
  · intro n hn
    have hn' : ratio H β n < 1 :=
      Real.rpow_lt_one (by positivity) ((div_lt_one (by positivity)).mpr hn) b
    let C := β / (((n : ℝ)+1) * (1-ratio H β n)^2)
    have bounds : ∀ m ≥ n, 0 ≤ aitken H β n - aitken H β m ∧
        aitken H β n - aitken H β m ≤ C * (partialSum H β (m+2) - partialSum H β (n+2)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        obtain ⟨hl, hu⟩ := drop_bound h b u hn' hm
        change aitken H β m - aitken H β (m+1) ≤ C * term H β (m+2) at hu
        rw [show m.succ + 2 = m + 2 + 1 by omega, partial_step H β (m+2)]
        constructor
        · linarith [ih.1]
        · linarith [ih.2]
    have he := (tendsto_const_nhds (x := aitken H β n)).sub ha
    have hf := ((hp.comp (tendsto_add_atTop_nat 2)).sub
      (tendsto_const_nhds (x := partialSum H β (n+2)))).const_mul C
    exact ⟨ge_of_tendsto he ((eventually_ge_atTop n).mono fun m hm => (bounds m hm).1),
      le_of_tendsto_of_tendsto he hf ((eventually_ge_atTop n).mono fun m hm => (bounds m hm).2)⟩
  · simp only [div_mul_eq_div_div]
    have lim := (hx.const_div_atTop β).div (hd.pow 2) (by norm_num)
    rw [zero_div] at lim
    exact lim
