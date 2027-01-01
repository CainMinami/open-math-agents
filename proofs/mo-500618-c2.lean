import OMAStatements.S_mo_500618_c2

open OMA.S_mo_500618_c2 Filter

theorem OMA.solution : type_of% @OMA.S_mo_500618_c2.main := by
  intro f _ C hC hb hg
  choose r hr hp ha hv using hg
  let t : ℕ → ℝ := Nat.rec 0 (fun _ a => r a + 1)
  have ht (n : ℕ) : (n : ℝ) ≤ t n := by
    induction n with
    | zero => change ((0 : ℕ) : ℝ) ≤ 0; simp
    | succ n ih =>
      rw [Nat.cast_succ]
      change (n : ℝ) + 1 ≤ r (t n) + 1
      linarith [hr (t n)]
  refine ⟨fun n => -2 * r (t n), fun n => by nlinarith [hp (t n)], ?_, ?_, ?_⟩
  · apply strictAnti_nat_of_succ_lt
    intro n
    change -2 * r (r (t n) + 1) < -2 * r (t n)
    linarith [hr (r (t n) + 1)]
  · apply tendsto_atBot.mpr
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (-b)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    change -2 * r (t n) ≤ b
    linarith [ht n, hr (t n), hp (t n)]
  intro n z hz hi
  let R := r (t n)
  have hR : 0 < R := hp _
  change z.re = -2 * R at hz
  let p : ℂ := ⟨-2 * R, 2⟩
  let g : ℂ → ℂ := fun w => f w / (w - p)
  have hc : IsClosed (box R) := by
    unfold box
    exact (isClosed_le (show Continuous (fun w : ℂ => |w.re + 2*R|) by fun_prop) (continuous_const (y := R))).inter
      (isClosed_le (show Continuous (fun w : ℂ => |w.im|) by fun_prop) (continuous_const (y := (1 : ℝ))))
  have low (w : ℂ) (hw : w ∈ box R) : 1 ≤ ‖w - p‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    change 1 ≤ |w.im - 2|
    exact le_trans (by linarith [(abs_le.mp hw.2).2]) (neg_le_abs (w.im - 2))
  have upper (w : ℂ) (hw : w ∈ box R) :
      ‖w - p‖ ≤ |w.re + 2*R| + 3 := by
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    change |w.re - -2*R| + |w.im - 2| ≤ _
    rw [neg_mul, sub_neg_eq_add]
    exact add_le_add le_rfl (abs_le.mpr (by constructor <;> linarith [(abs_le.mp hw.2).1,
      (abs_le.mp hw.2).2]))
  have bounded : Bornology.IsBounded (box R) := by
    refine (Metric.isBounded_iff_subset_closedBall p).mpr ⟨R + 3, ?_⟩
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (upper w hw).trans (add_le_add hw.1 le_rfl)
  have diff : DifferentiableOn ℂ g (box R) := by
    intro w hw
    have ne : w - p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (low w hw))
    exact ((ha (t n) w hw).differentiableAt.div
      (differentiableAt_id.sub_const p) ne).differentiableWithinAt
  have edge (w : ℂ) (hw : w ∈ frontier (box R)) : ‖g w‖ ≤ C := by
    have h := hc.frontier_subset hw
    unfold g
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (low w h))]
    by_cases e : |w.re + 2*R| = R
    · apply le_trans (hv (t n) w h e)
      apply mul_le_mul_of_nonneg_left _ hC
      apply le_trans _ (Complex.abs_re_le_norm _)
      change R ≤ |w.re - -2*R|
      rw [neg_mul, sub_neg_eq_add, e]
    have y : |w.im| = 1 := by
      by_contra hy
      have ho : IsOpen {v : ℂ | |v.re + 2*R| < R ∧ |v.im| < 1} :=
        (isOpen_lt (show Continuous (fun w : ℂ => |w.re + 2*R|) by fun_prop) (continuous_const (y := R))).inter
          (isOpen_lt (show Continuous (fun w : ℂ => |w.im|) by fun_prop) (continuous_const (y := (1 : ℝ))))
      exact hw.2 (mem_interior.mpr ⟨_, fun _ a => ⟨a.1.le, a.2.le⟩, ho,
        lt_of_le_of_ne h.1 e, lt_of_le_of_ne h.2 hy⟩)
    exact (hb w ⟨by linarith [(abs_le.mp h.1).2], h.2⟩ (.inr y)).trans
      (le_mul_of_one_le_right hC (low w h))
  have ez : z.re + 2*R = 0 := by linarith
  have hz' : z ∈ box R := ⟨by rw [ez, abs_zero]; exact hR.le, hi⟩
  have bound := Complex.norm_le_of_forall_mem_frontier_norm_le bounded
    (show DiffContOnCl ℂ g (box R) from
      ⟨diff, by rw [hc.closure_eq]; exact diff.continuousOn⟩) edge (subset_closure hz')
  unfold g at bound
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (low z hz'))] at bound
  have u := upper z hz'
  rw [ez, abs_zero, zero_add] at u
  exact bound.trans ((mul_le_mul_of_nonneg_left u hC).trans_eq (mul_comm C 3))
