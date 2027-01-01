import OMAStatements.S_mo_285278_c2
open Filter MeasureTheory Set OMA.S_mo_285278_c2
open scoped Topology

namespace OMA.S_mo_285278_c2
variable {d : ℕ} {h : State d → State d} {z : State d} {r q : ℝ}

private theorem stability (hr : 0 < r) (hq : q < 1)
    (hc : ∀ x, ‖x - z‖ ≤ r → ‖x - z + h x‖ ≤ q * ‖x - z‖) :
    Stable h z := by
  intro ε he
  let b := min ε r
  refine ⟨b, lt_min he hr, ?_⟩
  intro u hu du t ht
  by_contra! bad
  have cont : Continuous (fun s : ℝ => ‖u (max s 0) - z‖) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (((du _ (le_max_right s 0)).continuousAt.comp (f := fun y : ℝ => max y 0)
      (by fun_prop)).sub continuousAt_const).norm
  have compact : IsCompact (Icc 0 t ∩ (fun s => ‖u (max s 0) - z‖) ⁻¹' Ici b) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage cont)
  obtain ⟨a, ⟨⟨ha, hat⟩, hab⟩, first⟩ := compact.exists_isLeast
    ⟨t, ⟨ht, le_rfl⟩, by simpa [max_eq_left ht, b] using (min_le_left ε r).trans bad⟩
  change b ≤ ‖u (max a 0) - z‖ at hab
  rw [max_eq_left ha] at hab
  have inside : ∀ s ∈ Ico 0 a, ‖u s - z‖ ≤ r := by
    intro s hs
    refine le_trans ?_ (min_le_right ε r)
    by_contra! hs'
    exact hs.2.not_ge (first (show s ∈ Icc 0 t ∩ (fun v => ‖u (max v 0) - z‖) ⁻¹' Ici b from
      ⟨⟨hs.1, hs.2.le.trans hat⟩, by simpa [max_eq_left hs.1, b] using hs'.le⟩))
  let f := fun s => Real.exp s • (u s - z)
  let g := fun s => Real.exp s • (u s - z + h (u s))
  have deriv : ∀ s, 0 ≤ s → HasDerivAt f (g s) s := by
    intro s hs
    dsimp [g]
    rw [smul_add, add_comm]
    exact (Real.hasDerivAt_exp s).smul ((du s hs).sub_const z)
  have bound : ∀ s ∈ Ico 0 a, ‖g s‖ ≤ q * ‖f s‖ + 0 := by
    intro s hs
    dsimp [g, f]
    rw [norm_smul, norm_smul, add_zero, mul_left_comm q]
    exact mul_le_mul_of_nonneg_left (hc _ (inside s hs)) (norm_nonneg _)
  have est := norm_le_gronwallBound_of_norm_deriv_right_le
    (show ContinuousOn f (Icc 0 a) from fun s hs =>
      (deriv s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (deriv s hs.1).hasDerivWithinAt) le_rfl bound a ⟨ha, le_rfl⟩
  simp [f, gronwallBound_ε0, norm_smul, Real.exp_pos, abs_of_pos] at est
  have ea := Real.exp_le_exp.mpr (show q * a ≤ a by nlinarith)
  have cmp := mul_le_mul_of_nonneg_left ea (norm_nonneg (u 0 - z))
  nlinarith [mul_lt_mul_of_pos_left (hu.trans_le hab) (Real.exp_pos a)]


private theorem decay {α v : ℕ → ℝ} (hp : ∀ n, 0 < α n)
    (hs : Tendsto (fun n => ∑ k ∈ Finset.range n, α k) atTop atTop)
    (hv : ∀ n, 0 ≤ v n) (h0 : 0 ≤ q) (hq : q < 1)
    (step : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, α n ≤ 1 ∧
      v (n+1) ≤ (1 - α n) * v n + α n * (q * v n + e)) :
    Tendsto v atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let b := ε / 2
  let e := (1 - q) * b / 2
  have ep : 0 < e := by unfold e b; exact half_pos (mul_pos (sub_pos.mpr hq) (half_pos he))
  have eq : q * b + e = b - e := by unfold e; ring
  obtain ⟨N, hn⟩ := eventually_atTop.mp (step e ep)
  let S := fun n => ∑ k ∈ Finset.range n, α k
  have hit : ∃ n ≥ N, v n ≤ b := by
    by_contra! no
    have bound : ∀ n ≥ N, v n + e * S n ≤ v N + e * S N := by
      intro n h
      induction n, h using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn' ih =>
        have aux : q * v n + e ≤ v n - e := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr (no n hn').le)]
        have sn : S (n+1) = S n + α n := Finset.sum_range_succ _ _
        rw [sn]
        nlinarith [(hn n hn').2, mul_le_mul_of_nonneg_left aux (hp n).le]
    obtain ⟨n, hn', big⟩ := ((eventually_ge_atTop N).and
      (hs.eventually (eventually_gt_atTop ((v N + e * S N) / e)))).exists
    have big' : v N + e * S N < S n * e := (div_lt_iff₀ ep).mp big
    nlinarith [bound n hn', hv n]
  obtain ⟨n, hn', small⟩ := hit
  apply eventually_atTop.mpr
  refine ⟨n, fun k hk => ?_⟩
  have keep : v k ≤ b := by
    induction k, hk using Nat.le_induction with
    | base => exact small
    | succ k hk ih =>
      obtain ⟨ha, hb⟩ := hn k (hn'.trans hk)
      have aux : q * v k + e ≤ b := by linarith [mul_le_mul_of_nonneg_left ih h0]
      nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ha),
        mul_le_mul_of_nonneg_left aux (hp k).le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv k)]
  exact keep.trans_lt (half_lt_self he)


private theorem converge (hr : 0 < r) (h0 : 0 ≤ q) (hq : q < 1)
    (hc : ∀ x, ‖x - z‖ ≤ r → ‖x - z + h x‖ ≤ q * ‖x - z‖)
    {α : ℕ → ℝ} (hp : ∀ n, 0 < α n)
    (hs : Tendsto (fun n => ∑ k ∈ Finset.range n, α k) atTop atTop)
    (hsq : Summable (fun n => (α n)^2))
    (x T : ℕ → State d) (ht : Tendsto T atTop (𝓝 0))
    (update : ∀ n, x (n+1) + T (n+1) = x n + T n + α n • h (x n))
    (visits : ∃ᶠ n in atTop, ‖x n - z‖ ≤ r / 2) :
    Tendsto x atTop (𝓝 z) := by
  let w := fun n => x n - z + T n
  let v := fun n => ‖w n‖
  have small : ∀ᶠ n in atTop, α n ≤ 1 := by
    filter_upwards [hsq.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
    change α n ^ 2 < 1 at hn
    nlinarith
  have err : Tendsto (fun n => (q + 1) * ‖T n‖) atTop (𝓝 0) := by
    simpa using ht.norm.const_mul (q + 1)
  have tri (n : ℕ) : ‖x n - z‖ ≤ v n + ‖T n‖ := by
    simpa [v, w] using norm_sub_le (w n) (T n)
  have step (n : ℕ) (ha : α n ≤ 1) (hx : ‖x n - z‖ ≤ r) :
      v (n+1) ≤ (1 - α n) * v n + α n * (q * v n + (q + 1) * ‖T n‖) := by
    have aux : ‖w n + h (x n)‖ ≤ q * v n + (q + 1) * ‖T n‖ := by
      have eq : w n + h (x n) = x n - z + h (x n) + T n := by unfold w; abel
      rw [eq]
      refine (norm_add_le _ _).trans ?_
      nlinarith [hc _ hx, mul_le_mul_of_nonneg_left (tri n) h0]
    have eq : w (n+1) = (1 - α n) • w n + α n • (w n + h (x n)) := by
      rw [sub_smul, one_smul, smul_add (α n) (w n) (h (x n))]
      unfold w
      calc
        _ = (x (n+1) + T (n+1)) - z := by abel
        _ = _ := by rw [update]; abel
    change ‖w (n+1)‖ ≤ _
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ha), abs_of_pos (hp n)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left aux (hp n).le)
  let b := 3 * r / 4
  have bp : 0 < b := by unfold b; linarith
  obtain ⟨N, H⟩ := eventually_atTop.mp (small.and
    ((ht.norm.eventually (gt_mem_nhds (show ‖(0 : State d)‖ < r / 4 by simp [hr]))).and
      (err.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hq) bp)))))
  obtain ⟨m, hm, hN⟩ := (visits.and_eventually (eventually_ge_atTop N)).exists
  have trapped : ∀ n ≥ m, v n ≤ b := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have ht' : ‖T m‖ < r / 4 := (H m hN).2.1
      exact (norm_add_le (x m - z) (T m)).trans (by unfold b; linarith)
    | succ n hn ih =>
      obtain ⟨ha, ht', he⟩ := H n (hN.trans hn)
      change ‖T n‖ < r / 4 at ht'
      change (q + 1) * ‖T n‖ < (1 - q) * b at he
      have hx : ‖x n - z‖ ≤ r := by unfold b at ih; linarith [tri n]
      have aux : q * v n + (q + 1) * ‖T n‖ ≤ b := by
        nlinarith [mul_le_mul_of_nonneg_left ih h0]
      exact (step n ha hx).trans (by
        nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ha),
          mul_le_mul_of_nonneg_left aux (hp n).le])
  have hv : Tendsto v atTop (𝓝 0) := by
    apply decay hp hs (fun n => norm_nonneg (w n)) h0 hq
    intro e he
    filter_upwards [eventually_ge_atTop m, err.eventually (gt_mem_nhds he)] with n hn he'
    have ha := (H n (hN.trans hn)).1
    have ht' : ‖T n‖ < r / 4 := (H n (hN.trans hn)).2.1
    have hh := trapped n hn
    unfold b at hh
    have hx : ‖x n - z‖ ≤ r := by linarith [tri n]
    exact ⟨ha, (step n ha hx).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_of_lt he')) (hp n).le))⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _) tri (by simpa using hv.add ht.norm)

end OMA.S_mo_285278_c2


theorem OMA.solution : type_of% @OMA.S_mo_285278_c2.main := by
  intro d Ω m μ p ℱ h α θ M _ _ hp hs hsq _ mart bounded recu localBall
  have limits : ∀ᵐ ω ∂μ, ∀ i : Fin d, ∃ c : ℝ,
      Tendsto (fun n => noiseSum α M n ω i) atTop (𝓝 c) := by
    apply ae_all_iff.mpr
    intro i
    obtain ⟨B, hB⟩ := bounded i
    exact (mart i).submartingale.exists_ae_tendsto_of_bdd hB
  filter_upwards [limits, recu, localBall] with ω lim upd ball
  choose L hL using lim
  have conv : Tendsto (fun n => noiseSum α M n ω) atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr hL
  obtain ⟨z, r, q, hr, h0, hq, hc, visits⟩ := ball
  have hz : h z = 0 := by
    have hh := hc z (by simpa using hr.le)
    simpa using hh
  refine ⟨z, hz, stability hr hq hc, converge hr h0 hq hc hp hs hsq
    (fun n => θ n ω) (fun n => L - noiseSum α M n ω) ?_ ?_ visits⟩
  · simpa using (tendsto_const_nhds (x := L)).sub conv
  · intro n
    simp only [upd n, noiseSum, Finset.sum_range_succ, smul_add]
    abel

