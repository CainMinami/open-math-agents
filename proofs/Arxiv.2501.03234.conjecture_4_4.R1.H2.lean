import OMAReductions.R_Arxiv_2501_03234_conjecture_4_4_R1
import Mathlib.Tactic

/-!
Independent proof of the analytic step of the theta-sum growth reduction.
No external proof code or certificate data is ported. This proves the exact
step only; the uniform arithmetic overshoot hypothesis remains open.

Context: Berndt, Bhat, Meyer, Xie, Zaharescu, An Arithmetic Sum Associated
with the Classical Theta Function, Results in Mathematics81:25(2026),
DOI10.1007/s00025-025-02584-2 (refereed); Alessandro Lageler, Continued
fractions and Hardy sums, DOI10.1007/s12188-024-00283-3 (refereed).
Related site context: @sebastianbachmaier PR#6138 (ECF recurrence);
@LordMike PR#12031 (the separate finite/large split for conjecture4.3).
All new arguments and Lean code are independently authored in this workspace.

Method: at fixed depth `t` the signed prefix is bounded by `t`, locally constant at irrationals and equal to the
integer recursion at rationals. The even grid is read off equal cells of [0,1], so each normalized sum is exactly
`(m+1)/(2m+1)` times the integral of a step function, and dominated convergence finishes.
-/

open Filter Topology MeasureTheory Finset intervalIntegral Set in
theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H2 := by
  unfold OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H2
  intro A E t
  let r : ℝ → ℝ := fun x => x⁻¹-2*(⌊x⁻¹/2⌋₊ : ℕ)
  have hf : ∀ z : ℝ, Irrational z → ∀ᶠ y in 𝓝 z, ⌊y⌋₊ = ⌊z⌋₊ := fun z hz => by
    filter_upwards [Ioo_mem_nhds ((Int.floor_le z).lt_of_ne (hz.ne_int _).symm) (Int.lt_floor_add_one z)] with y hy
    rw [← Int.floor_toNat, ← Int.floor_toNat, Int.floor_eq_on_Ico _ _ (Ioo_subset_Ico_self hy)]
  have h : ∀ t, (∀ x, |E t x| ≤ t) ∧ (∀ a b : ℕ, 0 < b → E t (a/b) = A t a b) ∧
      ∀ x, Irrational x → ∀ᶠ y in 𝓝 x, E t y = E t x := by
    intro t
    induction t with
    | zero => exact ⟨fun x => by simp [E], fun a b _ => by simp [E, A], fun _ _ => .of_forall fun _ => rfl⟩
    | succ t ih =>
      obtain ⟨hb, hk, hl⟩ := ih
      have hE : ∀ x, E (t+1) x = if x = 0 then 0 else if r x < 1 then 1 - E t (r x) else 1 + E t (2 - r x) :=
        fun _ => rfl
      refine ⟨fun x => ?_, fun a b hb0 => ?_, fun x hx => ?_⟩
      · rw [hE, Nat.cast_add_one]
        split_ifs
        · rw [abs_zero]; positivity
        · linarith [abs_sub 1 (E t (r x)), abs_one (α := ℝ), hb (r x)]
        · linarith [abs_add_le 1 (E t (2 - r x)), abs_one (α := ℝ), hb (2 - r x)]
      · rcases eq_or_ne a 0 with rfl | ha
        · simp [hE, show A (t+1) 0 b = 0 from rfl]
        have ha0 : 0 < a := Nat.pos_of_ne_zero ha
        have ha' : (0:ℝ) < a := Nat.cast_pos.2 ha0
        have hr : r (a/b) = (b%(2*a) : ℕ)/a := by
          simp only [r, inv_div, Nat.floor_div_ofNat, Nat.floor_div_eq_div, Nat.div_div_eq_div_mul, mul_comm a]
          have := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div b (2*a))
          push_cast at this
          field_simp
          linarith
        have h2 : 2 - ((b%(2*a) : ℕ):ℝ)/a = (2*a-b%(2*a) : ℕ)/a := by
          rw [Nat.cast_sub (Nat.mod_lt _ (by omega)).le]; push_cast; field_simp
        rw [show A (t+1) a b = 1-if b%(2*a)<a then A t (b%(2*a)) a else -A t (2*a-b%(2*a)) a from if_neg ha,
          hE, if_neg (div_pos ha' (Nat.cast_pos.2 hb0)).ne', hr, h2, hk _ _ ha0, hk _ _ ha0]
        simp only [div_lt_one ha', Nat.cast_lt]
        split_ifs <;> push_cast <;> ring
      · have hc : ContinuousAt r x := ((continuousAt_inv₀ hx.ne_zero).sub
            (continuousAt_const (y := 2*(⌊x⁻¹/2⌋₊ : ℝ)))).congr <|
          ((continuousAt_inv₀ hx.ne_zero).eventually (hf _ hx.inv)).mono fun y hy => by
            simp [r, Nat.floor_div_ofNat, hy]
        have hr : Irrational (r x) := by simpa [r] using hx.inv.sub_natCast (2*⌊x⁻¹/2⌋₊)
        have h0 := eventually_ne_nhds hx.ne_zero
        rcases hr.ne_one.lt_or_gt with h1 | h1
        · filter_upwards [h0, hc.eventually_lt_const h1, hc.eventually (hl _ hr)] with y h2 h3 h4
          simp [hE, h2, hx.ne_zero, h1, h3, h4]
        · have hr2 : Irrational (2 - r x) := by exact_mod_cast hr.natCast_sub 2
          filter_upwards [h0, hc.eventually_const_lt h1, (continuousAt_const.sub hc).eventually (hl _ hr2)]
            with y h2 h3 h4
          simpa [hE, h2, hx.ne_zero, h1.not_gt, h3.not_gt] using h4
  have hm : Tendsto (fun m : ℕ => ((m:ℝ)+1)/(2*m+1)) atTop (𝓝 (1/2)) := by
    simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds (1:ℝ) 1 1 two_ne_zero
  have hg : Tendsto (fun m : ℕ => ∫ x in (0:ℝ)..1, E t (2*⌊x*((m:ℝ)+1)⌋₊/(2*m+1))) atTop
      (𝓝 (∫ x in (0:ℝ)..1, E t x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (t:ℝ)) (.of_forall fun m => ?_)
      (.of_forall fun m => .of_forall fun x _ => (h t).1 _) intervalIntegrable_const ?_
    · exact ((measurable_of_countable fun j : ℕ => E t (2*j/(2*m+1))).comp
        (by fun_prop : Measurable fun x : ℝ => ⌊x*((m:ℝ)+1)⌋₊)).aestronglyMeasurable
    · filter_upwards [(countable_range ((↑) : ℚ → ℝ)).ae_notMem volume] with x hx hx1
      rw [uIoc_of_le zero_le_one] at hx1
      have := (((tendsto_nat_floor_mul_div_atTop hx1.1.le).comp (tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop)).const_mul 2).mul hm
      rw [mul_right_comm, mul_one_div_cancel two_ne_zero, one_mul] at this
      exact tendsto_nhds_of_eventually_eq <| (this.congr fun m => by simp; field_simp).eventually ((h t).2.2 x hx)
  have hI : ∀ (g : ℕ → ℝ) (n : ℕ), ∫ x in (0:ℝ)..1, g ⌊x*((n:ℝ)+1)⌋₊ = (∑ j ∈ range (n+1), g j)/((n:ℝ)+1) := by
    intro g n
    have hc : ∀ j : ℕ, EqOn (fun _ => g j) (fun y => g ⌊y⌋₊) (uIoo (j:ℝ) (j+1 : ℕ)) := fun j y hy => by
      rw [uIoo_of_le (by simp), Nat.cast_add_one] at hy
      simp only [Nat.floor_eq_on_Ico j y (Ioo_subset_Ico_self hy)]
    have hs := sum_integral_adjacent_intervals (μ := volume) (a := fun j : ℕ => (j:ℝ)) (n := n+1)
      fun j _ => intervalIntegrable_const.congr_uIoo (hc j)
    rw [integral_comp_mul_right (fun y => g ⌊y⌋₊) (Nat.cast_add_one_ne_zero n), zero_mul, one_mul,
      smul_eq_mul, inv_mul_eq_div]
    rw [Nat.cast_zero, Nat.cast_add_one] at hs
    rw [← hs]
    congr 1
    exact sum_congr rfl fun j _ => by rw [← integral_congr_uIoo (hc j)]; simp
  have hs : ∀ f : ℕ → ℝ, f 0 = 0 → ∀ m, ∑ a ∈ (Finset.Ico 1 (2*m+1)).filter Even, f a = ∑ j ∈ range (m+1), f (2*j) := by
    intro f h0 m
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [sum_range_succ, ← ih, sum_filter, sum_filter, Nat.mul_succ, sum_Ico_succ_top (by omega),
        sum_Ico_succ_top (by omega)]
      simp [parity_simps]
  refine (hm.mul hg).congr fun m => ?_
  have hk : ∀ a : ℕ, (A t a (2*m+1) : ℝ) = E t (a/(2*m+1)) := fun a => by
    exact_mod_cast ((h t).2.1 a (2*m+1) (by omega)).symm
  rw [hI (fun j => E t (2*j/(2*m+1))), Int.cast_sum]
  simp only [hk]
  rw [hs (fun a => E t (a/(2*m+1))) (by rw [← hk]; cases t <;> simp [A])]
  push_cast
  field_simp
