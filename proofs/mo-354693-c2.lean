import OMAStatements.S_mo_354693_c2

open Filter Topology OMA.S_mo_354693_c2

namespace RadiusProof
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (T : H →L[ℂ] H) (x : H)

private lemma absorb {a b : ℝ} (hb : 0 < b) (h : b < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * b ^ n ≤ a ^ n := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hb).2 h)).eventually
    (eventually_ge_atTop C)] with n hn
  rw [div_pow] at hn
  exact (le_div_iff₀ (pow_pos hb n)).mp hn

private noncomputable def root (n : ℕ) : ℝ := ‖(T ^ n) x‖ ^ ((n : ℝ)⁻¹)

private lemma root_nonneg (n : ℕ) : 0 ≤ root T x n :=
  Real.rpow_nonneg (norm_nonneg _) _

private lemma root_bound {a : ℝ} (ha : 0 < a) (hx : x ∈ slow T a) :
    ∀ᶠ n in atTop, root T x n ≤ a := by
  change ∀ᶠ n : ℕ in atTop, ‖(T ^ n) x‖ ≤ a ^ n at hx
  filter_upwards [hx, eventually_gt_atTop 0] with n hn hn'
  exact (Real.rpow_le_rpow (norm_nonneg _) hn
    (show 0 ≤ (n : ℝ)⁻¹ by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast ha.le hn'.ne')

private lemma bounded : IsBoundedUnder (· ≤ ·) atTop (root T x) := by
  let b := ‖T‖ + 1
  have hb : 0 < b := by unfold b; positivity
  apply isBoundedUnder_of_eventually_le
    (root_bound T x (show 0 < b + 1 by positivity) ?_)
  change ∀ᶠ n : ℕ in atTop, ‖(T ^ n) x‖ ≤ (b + 1) ^ n
  filter_upwards [absorb hb (show b < b + 1 by linarith) ‖x‖] with n hn
  refine le_trans ?_ hn
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, pow_succ]
    calc
      _ ≤ ‖T‖ * ‖(T ^ n) x‖ := T.le_opNorm _
      _ ≤ b * (‖x‖ * b ^ n) := mul_le_mul (by unfold b; linarith) ih
        (norm_nonneg _) hb.le
      _ = _ := by ring

private lemma nonneg : 0 ≤ localRadius T x := by
  apply le_limsup_of_le (bounded T x)
  intro b h
  obtain ⟨n, hn⟩ := h.exists
  exact (root_nonneg T x n).trans hn

private lemma upper {a : ℝ} (ha : 0 < a) (hx : x ∈ slow T a) :
    localRadius T x ≤ a :=
  limsup_le_of_le (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (root_nonneg T x))).isCoboundedUnder_le (root_bound T x ha hx)

private lemma slow_of_lt {a : ℝ} (h : localRadius T x < a) : x ∈ slow T a := by
  change ∀ᶠ n : ℕ in atTop, ‖(T ^ n) x‖ ≤ a ^ n
  filter_upwards [eventually_lt_of_limsup_lt h (bounded T x), eventually_gt_atTop 0]
    with n hn hn'
  exact (Real.rpow_inv_natCast_pow (norm_nonneg ((T ^ n) x)) hn'.ne').symm.le.trans
    (pow_le_pow_left₀ (root_nonneg T x n) hn.le n)

private lemma spread {a b : ℝ} (hb : 0 < b) (h : b < a)
    (y : H) (c : ℂ) (hc : c ≠ 0) (hx : x ∈ slow T b)
    (hz : x + c • y ∈ slow T b) : y ∈ slow T a := by
  have hp := norm_pos_iff.mpr hc
  unfold slow at *
  simp only [Set.mem_setOf_eq] at *
  filter_upwards [hx, hz, absorb hb h (2 / ‖c‖)] with n hn hm hk
  rw [map_add, map_smul] at hm
  refine le_trans ?_ hk
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm _ ‖c‖, ← norm_smul]
  calc
    _ = ‖((T ^ n) x + c • (T ^ n) y) - (T ^ n) x‖ := by rw [add_sub_cancel_left]
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

end RadiusProof
open RadiusProof

theorem OMA.solution : type_of% @OMA.S_mo_354693_c2.main := by
  intro H _ _ _ T x
  constructor
  · intro cont
    constructor
    · intro a ha
      obtain ⟨b, hxb, hba⟩ := exists_between ha
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨c, hc⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℂ))
      obtain ⟨hc0, hne⟩ := tendsto_nhdsWithin_iff.mp hc
      have ht : Tendsto (fun n => x + c n • y) atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).add
          (hc0.smul (tendsto_const_nhds (x := y)))
      obtain ⟨n, hn, hn'⟩ := (hne.and ((tendsto_order.mp (cont _ ht)).2 b hxb)).exists
      exact spread T x ((nonneg T x).trans_lt hxb) hba y (c n) hn
        (slow_of_lt T x hxb) (slow_of_lt T _ hn')
    · intro a ha hax hcl
      haveI := mem_closure_iff_nhdsWithin_neBot.mp hcl
      obtain ⟨z, hz⟩ := exists_seq_tendsto (𝓝[slow T a] x)
      obtain ⟨hzx, hm⟩ := tendsto_nhdsWithin_iff.mp hz
      obtain ⟨n, hn, hn'⟩ := (hm.and ((tendsto_order.mp (cont z hzx)).1 a hax)).exists
      exact hn'.not_ge (upper T _ ha hn)
  · rintro ⟨hi, lo⟩ z hz
    apply tendsto_order.mpr
    constructor
    · intro a ha
      by_cases h : a < 0
      · exact Eventually.of_forall fun n => h.trans_le (nonneg T (z n))
      obtain ⟨b, hab, hb⟩ := exists_between ha
      have he : ∀ᶠ y in 𝓝 x, y ∉ slow T b :=
        not_frequently.mp (mt mem_closure_iff_frequently.mpr (lo b ((le_of_not_gt h).trans_lt hab) hb))
      filter_upwards [hz.eventually he] with n hn
      exact hab.trans_le (le_of_not_gt fun hlt => hn (slow_of_lt T _ hlt))
    · intro a ha
      obtain ⟨b, hb, hba⟩ := exists_between ha
      exact Eventually.of_forall fun n =>
        (upper T (z n) ((nonneg T x).trans_lt hb) (by rw [hi b hb]; trivial)).trans_lt hba
