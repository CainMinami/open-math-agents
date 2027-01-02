import OMAStatements.S_mse_4750578_c2

open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mse_4750578_c2.main := by
  intro a f g hg gp fp recu
  let G := fun y : ℝ => ∫ x in a 0..y, g x
  let S := fun N : ℕ => ∑ i ∈ Finset.range N, f (i+1)
  have G0 : G (a 0) = 0 := by simp [G]
  have bounds (u v : ℝ) (h : u ≤ v) :
      (v-u) * g u ≤ G v - G u ∧ G v - G u ≤ (v-u) * g v := by
    have e : G u + (∫ x in u..v, g x) = G v :=
      intervalIntegral.integral_add_adjacent_intervals hg.intervalIntegrable hg.intervalIntegrable
    rw [← e, add_sub_cancel_left]
    constructor
    · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
        (intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => g u)
          h intervalIntegrable_const hg.intervalIntegrable (fun x hx => hg hx.1))
    · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
        (intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => g v)
          h hg.intervalIntegrable intervalIntegrable_const (fun x hx => hg hx.2))
  have inc : StrictMono G := by
    intro u v h
    exact sub_pos.mp ((mul_pos (sub_pos.mpr h) (gp u)).trans_le (bounds u v h.le).1)
  have am : Monotone a := monotone_nat_of_le_succ fun i => by
    rw [recu i]
    exact le_add_of_nonneg_right (div_pos (fp i) (gp _)).le
  have step (i : ℕ) : (a (i+1) - a i) * g (a i) = f (i+1) := by
    rw [recu i, add_sub_cancel_left, div_mul_cancel₀ _ (gp _).ne']
  have low (N : ℕ) : S N ≤ G (a N) := by
    induction N with
    | zero => simp [S, G0]
    | succ n ih =>
      have h := (bounds _ _ (am (Nat.le_succ n))).1
      rw [step] at h
      rw [show S (n+1) = S n + f (n+1) by simp [S, Finset.sum_range_succ]]
      linarith
  have cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable) _
  have existsB (N : ℕ) : ∃ y ∈ Set.Icc (a 0) (a N), G y = S N := by
    apply intermediate_value_Icc (am (Nat.zero_le N)) cont.continuousOn
    exact ⟨by rw [G0]; exact Finset.sum_nonneg fun i _ => (fp i).le, low N⟩
  choose b mem eq using existsB
  have lower (n : ℕ) := (mem n).2
  -- After translation every right endpoint lies below the old left endpoint.
  have upper (N : ℕ) (H : ℝ) (hp : 0 ≤ H)
      (mesh : ∀ i < N, f (i+1) / g (a i) ≤ H) : a N ≤ b N + H := by
    suffices G (a N - H) ≤ S N by
      rw [← eq] at this
      exact sub_le_iff_le_add.mp (inc.le_iff_le.mp this)
    induction N with
    | zero =>
      simpa [S, G0] using inc.monotone (sub_le_self (a 0) hp)
    | succ n ih =>
      have prev := ih (fun i hi => mesh i (Nat.lt_succ_of_lt hi))
      have hn := am (Nat.le_succ n)
      have h := (bounds _ _ (sub_le_sub_right hn H)).2
      rw [sub_sub_sub_cancel_right] at h
      have endpt : a (n+1) - H ≤ a n := by
        rw [recu n]
        linarith [mesh n (Nat.lt_succ_self n)]
      have t := h.trans (mul_le_mul_of_nonneg_left (hg endpt) (sub_nonneg.mpr hn))
      rw [step] at t
      rw [show S (n+1) = S n + f (n+1) by simp [S, Finset.sum_range_succ]]
      linarith
  refine ⟨b, eq, lower, upper, ?_⟩
  rintro ⟨C, hc⟩ hs
  have bt : Tendsto b atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [hs.eventually (eventually_ge_atTop (G r))] with n hn
    exact inc.le_iff_le.mp ((eq n).symm ▸ hn : G r ≤ G (b n))
  let H := C / g (a 0)
  have cp := (fp 0).trans_le (hc 0)
  have up (n : ℕ) : a n ≤ b n + H := by
    apply upper n H (div_pos cp (gp _)).le
    intro i _
    exact (div_le_div_of_nonneg_right (hc i) (gp (a i)).le).trans
      (div_le_div_of_nonneg_left cp.le (gp _) (hg (am (Nat.zero_le i))))
  have lim : Tendsto (fun n => 1 + H / b n) atTop (nhds 1) := by
    simpa using (bt.const_div_atTop H).const_add (1 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [bt.eventually (eventually_gt_atTop 0)] with n hn
    exact (one_le_div hn).mpr (lower n)
  · filter_upwards [bt.eventually (eventually_gt_atTop 0)] with n hn
    simpa [add_div, hn.ne'] using div_le_div_of_nonneg_right (up n) hn.le
