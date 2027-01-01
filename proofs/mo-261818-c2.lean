import OMAStatements.S_mo_261818_c2
import Mathlib

namespace W261818
open Filter Topology Real

noncomputable def f (y : ℝ) : ℝ := 1 + 1 / y

lemma F_it (x : ℝ → ℝ) (n : ℕ) (t : ℝ) : OMA.S_mo_261818_c2.F^[n] x t = f^[n] (x t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

lemma inv_phi : 1 / goldenRatio = -goldenConj := by
  rw [one_div]; exact inv_goldenRatio
lemma inv_psi : 1 / goldenConj = -goldenRatio := by
  rw [one_div]; exact inv_goldenConj

lemma f_psi : f goldenConj = goldenConj := by
  unfold f; rw [inv_psi]; linarith [goldenRatio_add_goldenConj]

noncomputable def c : ℝ := -goldenConj / goldenRatio
lemma c_pos : 0 < c := div_pos (by linarith [goldenConj_neg]) goldenRatio_pos
lemma c_lt : c < 1 := by
  unfold c; rw [div_lt_one goldenRatio_pos]; linarith [goldenRatio_add_goldenConj]

lemma alg1 (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) : -q / p * (p / -q) * p = p := by field_simp
lemma alg2 (y p : ℝ) (hy : y ≠ 0) (hp : p ≠ 0) : 1 / y - 1 / p = (p - y) * (1 / (y * p)) := by
  field_simp
lemma alg3 (a b y q p : ℝ) (hy : y ≠ 0) (hq : q ≠ 0) (hp : p ≠ 0) (hb : b ≠ 0) :
    a * (1 / (y * p)) = q / p * (a / b) * (b * (1 / (y * q))) := by field_simp

/-- one step: the ratio of the distances to the two fixed points shrinks by the factor `c` -/
lemma step (y : ℝ) (hy : y ≠ goldenConj) : f y ≠ goldenConj ∧
    |f y - goldenRatio| ≤ c * (|y - goldenRatio| / |y - goldenConj|) * |f y - goldenConj| := by
  have hp := goldenRatio_pos
  have hn := goldenConj_neg
  have hs := goldenRatio_add_goldenConj
  have hm := goldenRatio_mul_goldenConj
  have hd : 0 < |y - goldenConj| := abs_pos.2 (sub_ne_zero.2 hy)
  by_cases h0 : y = 0
  · subst h0
    have e : f 0 = 1 := by simp [f]
    rw [e]
    refine ⟨by linarith, ?_⟩
    have e1 : (1 : ℝ) - goldenRatio = goldenConj := by linarith
    have e2 : (1 : ℝ) - goldenConj = goldenRatio := by linarith
    rw [e1, e2, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_neg hn, abs_of_pos hp]
    have : c * (goldenRatio / -goldenConj) * goldenRatio = goldenRatio := by
      unfold c; exact alg1 _ _ hp.ne' hn.ne
    rw [this]; linarith
  · have a1 : f y - goldenRatio = (goldenRatio - y) * (1 / (y * goldenRatio)) := by
      have : goldenRatio = 1 + 1 / goldenRatio := by rw [inv_phi]; linarith
      have h2 : f y - goldenRatio = 1 / y - 1 / goldenRatio := by unfold f; linarith
      rw [h2]; exact alg2 _ _ h0 hp.ne'
    have a2 : f y - goldenConj = (goldenConj - y) * (1 / (y * goldenConj)) := by
      have : goldenConj = 1 + 1 / goldenConj := by rw [inv_psi]; linarith
      have h2 : f y - goldenConj = 1 / y - 1 / goldenConj := by unfold f; linarith
      rw [h2]; exact alg2 _ _ h0 hn.ne
    constructor
    · intro h
      rw [h, sub_self] at a2
      rcases mul_eq_zero.1 a2.symm with h | h
      · exact hy (by linarith)
      · exact (one_div_ne_zero (mul_ne_zero h0 hn.ne)) h
    · rw [a1, a2, abs_mul, abs_mul, abs_sub_comm goldenRatio, abs_sub_comm goldenConj,
        abs_div, abs_div, abs_mul, abs_mul, abs_of_neg hn, abs_of_pos hp, abs_one]
      unfold c
      have h3 : 0 < |y| := abs_pos.2 h0
      have h4 : 0 < -goldenConj := by linarith
      exact (alg3 _ _ _ _ _ h3.ne' h4.ne' hp.ne' hd.ne').le

lemma iter (y : ℝ) (hy : y ≠ goldenConj) (n : ℕ) : f^[n] y ≠ goldenConj ∧
    |f^[n] y - goldenRatio| ≤
      c ^ n * (|y - goldenRatio| / |y - goldenConj|) * |f^[n] y - goldenConj| := by
  induction n with
  | zero =>
    refine ⟨hy, ?_⟩
    have hd : 0 < |y - goldenConj| := abs_pos.2 (sub_ne_zero.2 hy)
    simp only [Function.iterate_zero, id, pow_zero, one_mul]
    rw [div_mul_cancel₀ _ hd.ne']
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := step _ h1
    refine ⟨h3, h4.trans ?_⟩
    have hd : 0 < |f^[n] y - goldenConj| := abs_pos.2 (sub_ne_zero.2 h1)
    have h5 := (div_le_iff₀ hd).2 h2
    rw [pow_succ', mul_assoc c (c ^ n)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 c_pos.le) (abs_nonneg _)

lemma gap : |goldenRatio - goldenConj| ≤ 3 := by
  rw [goldenRatio_sub_goldenConj, abs_of_nonneg (sqrt_nonneg _)]
  exact (sqrt_le_left (by norm_num)).2 (by norm_num)

lemma unif (x : ℝ → ℝ) (S : Set ℝ) (δ : ℝ) (hδ : 0 < δ) (h : ∀ t ∈ S, δ ≤ |x t - goldenConj|) :
    TendstoUniformlyOn (fun n : ℕ => OMA.S_mo_261818_c2.F^[n] x) (fun _ => goldenRatio) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hM : 0 < 1 + 3 / δ := by positivity
  have hl : Tendsto (fun n : ℕ => c ^ n * (1 + 3 / δ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one c_pos.le c_lt).mul_const (1 + 3 / δ)
  have hmin : 0 < min (1 / 2) (ε / 6) := by positivity
  filter_upwards [hl.eventually (gt_mem_nhds hmin)] with n hn t ht
  have hn1 := lt_of_lt_of_le hn (min_le_left _ _)
  have hn2 := lt_of_lt_of_le hn (min_le_right _ _)
  rw [dist_comm, Real.dist_eq, F_it]
  have hd : 0 < |x t - goldenConj| := lt_of_lt_of_le hδ (h t ht)
  have hne : x t ≠ goldenConj := fun e => by simp [e] at hd
  have h1 := (iter _ hne n).2
  have hw : |x t - goldenRatio| / |x t - goldenConj| ≤ 1 + 3 / δ := by
    rw [div_le_iff₀ hd, add_mul, one_mul]
    have a1 : |x t - goldenRatio| ≤ |x t - goldenConj| + |goldenRatio - goldenConj| := by
      have := abs_sub_le (x t) goldenConj goldenRatio
      rwa [abs_sub_comm goldenConj] at this
    have a2 : 3 ≤ 3 / δ * |x t - goldenConj| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith [h t ht]
    linarith [gap]
  have h2 : c ^ n * (|x t - goldenRatio| / |x t - goldenConj|) ≤ c ^ n * (1 + 3 / δ) :=
    mul_le_mul_of_nonneg_left hw (pow_nonneg c_pos.le _)
  have h3 : |f^[n] (x t) - goldenRatio| ≤ c ^ n * (1 + 3 / δ) * |f^[n] (x t) - goldenConj| :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have h4 : |f^[n] (x t) - goldenConj| ≤ |f^[n] (x t) - goldenRatio| + 3 :=
    (abs_sub_le _ goldenRatio _).trans (by linarith [gap])
  have h5 : 0 ≤ c ^ n * (1 + 3 / δ) := mul_nonneg (pow_nonneg c_pos.le _) hM.le
  generalize c ^ n * (1 + 3 / δ) = w at *
  nlinarith [abs_nonneg (f^[n] (x t) - goldenRatio)]

lemma psi_it (n : ℕ) : f^[n] goldenConj = goldenConj := Function.iterate_fixed f_psi n

lemma f_cont : ContinuousAt f goldenConj := by
  unfold f
  exact continuousAt_const.add (continuousAt_const.div continuousAt_id goldenConj_neg.ne)

end W261818

open W261818 Filter Topology Real in
theorem OMA.solution : type_of% @OMA.S_mo_261818_c2.main := by
  intro x
  refine ⟨⟨fun h t ht => ?_, fun h => ?_⟩, fun t ht n => by rw [F_it, ht, psi_it],
    ⟨fun h => ?_, fun ⟨δ, hδ, h⟩ => ?_⟩, fun hc h => ?_⟩
  · have h1 := (tendsto_pi_nhds.1 h) t
    simp only [F_it, ht, psi_it] at h1
    have := tendsto_nhds_unique h1 tendsto_const_nhds
    linarith [goldenRatio_pos, goldenConj_neg]
  · rw [tendsto_pi_nhds]
    intro t
    exact (unif x {t} _ (abs_pos.2 (sub_ne_zero.2 (h t))) (by simp)).tendsto_at rfl
  · by_contra hcon
    push Not at hcon
    rw [Metric.tendstoUniformly_iff] at h
    obtain ⟨n, hn⟩ := (h 1 one_pos).exists
    have hct : ContinuousAt f^[n] goldenConj := f_cont.iterate f_psi n
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hct 1 one_pos
    obtain ⟨t, ht⟩ := hcon δ hδ
    have h1 := hd (by rw [Real.dist_eq]; exact ht)
    have h2 := hn t
    rw [F_it] at h2
    rw [psi_it] at h1
    have h3 := dist_triangle goldenRatio (f^[n] (x t)) goldenConj
    have h4 : (2 : ℝ) ≤ dist goldenRatio goldenConj := by
      rw [Real.dist_eq, goldenRatio_sub_goldenConj, abs_of_nonneg (sqrt_nonneg _)]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  · rw [← tendstoUniformlyOn_univ]
    exact unif x _ δ hδ (fun t _ => h t)
  · rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨t, _, ht⟩ := hK.exists_isMinOn hne
        ((hc.sub continuous_const).abs.continuousOn (f := fun s => |x s - goldenConj|))
      exact unif x K _ (abs_pos.2 (sub_ne_zero.2 (h t))) (fun s hs => ht hs)
