import OMAStatements.S_mo_246858_c2
open Set Filter Matrix
open scoped Matrix.Norms.Operator Topology
open OMA.S_mo_246858_c2
namespace FirstTime
variable {d : ℕ} (A B : Mat d)

lemma cont : Continuous (residual A B) := by
  have h : Continuous (Function.uncurry (fun t u : ℝ => product A B (u * t))) := by
    unfold Function.uncurry product
    exact (NormedSpace.exp_continuous.comp
      ((continuous_snd.mul continuous_fst).smul continuous_const)).mul
      (NormedSpace.exp_continuous.comp
      ((continuous_snd.mul continuous_fst).smul continuous_const))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := MeasureTheory.volume) (a₀ := 0) h
    (continuous_const (y := (1 : ℝ)))).matrix_det.abs

lemma zero : residual A B 0 = 1 := by
  simp [OMA.S_mo_246858_c2.residual, product, intervalIntegral.integral_const]

lemma mem (t : ℝ) : t ∈ singularTimes A B ↔ 0 ≤ t ∧ residual A B t = 0 := by
  rcases lt_trichotomy t 0 with h | h | h
  · simp [singularTimes, h.not_ge, h.not_gt]
  · simp [h, singularTimes, zero]
  unfold OMA.S_mo_246858_c2.residual
  rw [intervalIntegral.integral_comp_mul_right (product A B) h.ne', Matrix.det_smul]
  simp [singularTimes, h, h.le, h.ne']

lemma nn (t : ℝ) : 0 ≤ residual A B t := abs_nonneg _

lemma lower (n : ℕ) (b : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → b ≤ t + n * residual A B t) :
    b ≤ estimate A B n := by
  unfold estimate
  refine le_csInf ⟨_, (0 : ℚ), (show (0 : ℚ) ≤ 0 from le_rfl), rfl⟩ ?_
  rintro _ ⟨q,hq,rfl⟩
  exact h q (by exact_mod_cast (show 0 ≤ q from hq))

lemma sample (n : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    estimate A B n ≤ (q : ℝ) + n * residual A B q := by
  unfold estimate
  refine csInf_le ⟨0, ?_⟩ ⟨q,hq,rfl⟩
  rintro _ ⟨p,hp,rfl⟩
  exact add_nonneg (by exact_mod_cast (show 0 ≤ p from hp))
    (mul_nonneg (Nat.cast_nonneg _) (nn A B _))

lemma upper (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    estimate A B n ≤ t + n * residual A B t := by
  let f := fun x : ℝ => x + n * residual A B x
  have hf : Continuous f := continuous_id.add (continuous_const.mul (cont A B))
  change estimate A B n ≤ f t
  by_contra! bad
  obtain ⟨δ,hd,hh⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := t))
    _ (sub_pos.mpr bad)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t < t + δ by linarith)
  have he := hh (x := (q : ℝ)) (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]; linarith)
  rw [Real.dist_eq] at he
  have hl : estimate A B n ≤ f q := sample A B n q (by exact_mod_cast ht.trans hq.le)
  linarith [(abs_lt.mp he).2]

lemma escape (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc 0 b, t ∉ singularTimes A B) :
    ∀ᶠ n in atTop, b ≤ estimate A B n := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb)
    (cont A B).continuousOn
  have hp : 0 < residual A B x :=
    (nn A B x).lt_of_ne (fun e => h x hx ((mem A B x).mpr ⟨hx.1,e.symm⟩))
  filter_upwards [tendsto_atTop.mp tendsto_natCast_atTop_atTop (b / residual A B x)] with n hn
  apply lower
  intro t ht
  rcases le_total t b with htb | hbt
  · exact le_add_of_nonneg_of_le ht (((div_le_iff₀ hp).mp hn).trans
      (mul_le_mul_of_nonneg_left (hmin (show t ∈ Icc 0 b from ⟨ht,htb⟩)) (Nat.cast_nonneg _)))
  · exact hbt.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (nn A B t)))

lemma first (h : (singularTimes A B).Nonempty) : ∃ T, IsLeast (singularTimes A B) T := by
  obtain ⟨s,hs⟩ := h
  have hc : IsClosed (singularTimes A B) := by
    have e : singularTimes A B = Ici 0 ∩ {t | residual A B t = 0} := Set.ext (mem A B)
    rw [e]
    exact isClosed_Ici.inter (isClosed_eq (cont A B) continuous_const)
  obtain ⟨T,hT,hmin⟩ := (isCompact_Icc.inter_right hc).exists_isLeast
    (show (Icc 0 s ∩ singularTimes A B).Nonempty from ⟨s,⟨hs.1.le,le_rfl⟩,hs⟩)
  refine ⟨T,hT.2,?_⟩
  intro t ht
  rcases le_total t s with hts | hst
  · exact hmin ⟨⟨ht.1.le,hts⟩,ht⟩
  · exact hT.1.2.trans hst
end FirstTime
open FirstTime

theorem OMA.solution : type_of% @OMA.S_mo_246858_c2.main := by
  intro d A B
  constructor
  · intro m n h
    apply lower
    intro t ht
    exact (upper A B m t ht).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (nn A B t)) _)
  rcases (singularTimes A B).eq_empty_or_nonempty with he | he
  · refine Or.inl ⟨he,tendsto_atTop.mpr ?_⟩
    intro b
    filter_upwards [escape A B (max 0 b) (le_max_left _ _) (by simp [he])] with n hn
    exact (le_max_right _ _).trans hn
  obtain ⟨T,hT⟩ := first A B he
  refine Or.inr ⟨T,hT,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between (max_lt hT.1.1 ha)
    have hs : ∀ t ∈ Icc 0 b, t ∉ singularTimes A B :=
      fun t ht hm => (ht.2.trans_lt hb).not_ge (hT.2 hm)
    filter_upwards [escape A B b (le_max_left _ _ |>.trans hab.le) hs] with n hn
    exact ((le_max_right _ _).trans_lt hab).trans_le hn
  · intro b hb
    apply Eventually.of_forall
    intro n
    have hu := upper A B n T hT.1.1.le
    rw [((mem A B T).mp hT.1).2, mul_zero, add_zero] at hu
    exact hu.trans_lt hb
