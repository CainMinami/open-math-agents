import OMAReductions.R_Erdos504_erdos_504_R1

-- Step Erdos504.erdos_504.R1.H1: hypothesis H1 of reduction Erdos504.erdos_504.R1
-- Credit: @senamakel
-- Szekeres (1941) construction, by induction: double a shrunken copy of the previous set along the direction exp(i m pi / t).

open Real InnerProductGeometry in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_R1.H1 := by
  intro t ht ε hε
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  set β := (1 - 1 / (t : ℝ)) * π with hβ
  let e : ℕ → ℂ := fun j => Complex.exp ((j * (π / t) : ℝ) * Complex.I)
  have build : ∀ m ≤ t, ∃ S : Finset ℂ, S.card = 2 ^ m ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∃ j < m, ∃ v, v ^ 2 = e j ^ 2 ∧ angle (p - q) v < ε / 2) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → r ≠ q → angle (p - q) (r - q) < β + ε := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨{0}, rfl, by simp, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨S, hcard, hdir, hang⟩ := ih (by omega)
      set W : Finset ℂ := {0, e m} with hW
      obtain ⟨c, hc, hc0 : 0 < c⟩ : ∃ c : ℝ, (∀ s ∈ S, ∀ s' ∈ S, ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
          angle (w - w' + c • (s - s')) (w - w') < ε / 2 ∧
            w - w' + c • (s - s') ≠ 0) ∧ c ∈ Set.Ioi 0 := by
        refine ((Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and
          (eventually_mem_nhdsWithin (a := (0:ℝ)))).exists
        simp only [Finset.eventually_all, Filter.eventually_imp_distrib_left]
        intro s _ s' _ w _ w' _ h
        rw [← sub_ne_zero] at h
        have hf : ContinuousAt (fun c : ℝ => angle (w - w' + c • (s - s')) (w - w')) 0 := by
          unfold InnerProductGeometry.angle; fun_prop (disch := simpa)
        exact (hf.eventually_lt_const (by simpa [angle_self h])).and
          ((by fun_prop : ContinuousAt (fun c : ℝ => w - w' + c • (s - s')) 0).eventually_ne
            (by simpa))
      have key : ∀ s ∈ S, ∀ s' ∈ S, ∀ w ∈ W, ∀ w' ∈ W, c • s + w ≠ c • s' + w' →
          ∃ v, angle (c • s + w - (c • s' + w')) v < ε / 2 ∧
            if w = w' then ∃ j < m, v ^ 2 = e j ^ 2 else v = w - w' ∧ v ^ 2 = e m ^ 2 := by
        intro s hs s' hs' w hw w' hw' hne
        split_ifs with h
        · subst h
          obtain ⟨j, hj, v, hv, hvd⟩ := hdir s hs s' hs' (by rintro rfl; exact hne rfl)
          refine ⟨v, ?_, j, hj, hv⟩
          rwa [add_sub_add_right_eq_sub, ← smul_sub, angle_smul_left_of_pos _ _ hc0]
        · refine ⟨_, ?_, rfl, ?_⟩
          · rw [add_sub_add_comm, ← smul_sub, add_comm]
            exact (hc s hs s' hs' w hw w' hw' h).1
          · simp only [hW, Finset.mem_insert, Finset.mem_singleton] at hw hw'
            grind
      have h2 : (m + 1) * (π / t) ≤ t * (π / t) := by gcongr; exact_mod_cast hm
      rw [mul_div_cancel₀ _ htR.ne'] at h2
      have h5 : β = π - π / t := by rw [hβ]; ring
      have dirs : ∀ j < m, ∀ v x : ℂ, v ^ 2 = e j ^ 2 → x ^ 2 = e m ^ 2 → angle v x ≤ β := by
        intro j hj v x hv hx
        have h1 : (j + 1) * (π / t) ≤ m * (π / t) := by gcongr; exact_mod_cast hj
        have h3 : 0 ≤ j * (π / t) := by positivity
        have h6 : 0 < π / t := by positivity
        have h4 : angle (e j) (e m) = m * (π / t) - j * (π / t) := by
          rw [angle_comm]
          refine (Complex.angle_exp_exp _ _).trans ?_
          rw [(toIocMod_eq_self _).2, abs_of_nonneg]
          all_goals first | linarith | exact ⟨by linarith, by linarith⟩
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hv with rfl | rfl <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with rfl | rfl <;>
        simp only [angle_neg_left, angle_neg_right, h4] <;> linarith
      refine ⟨Finset.image₂ (fun s w => c • s + w) S W, ?_, ?_, ?_⟩
      · rw [Finset.card_image₂_iff.2, hcard, Finset.card_pair (Complex.exp_ne_zero _).symm,
          pow_succ]
        rintro ⟨s, w⟩ ⟨hs, hw⟩ ⟨s', w'⟩ ⟨hs', hw'⟩ (hq : c • s + w = c • s' + w')
        by_cases h : w = w'
        · subst h; simpa [hc0.ne'] using hq
        · exact absurd (show w - w' + c • (s - s') = 0 by rw [smul_sub]; linear_combination hq)
            (hc s hs s' hs' w hw w' hw' h).2
      · intro p hp q hq hpq
        obtain ⟨s, hs, w, hw, rfl⟩ := Finset.mem_image₂.1 hp
        obtain ⟨s', hs', w', hw', rfl⟩ := Finset.mem_image₂.1 hq
        obtain ⟨v, hvd, hv⟩ := key s hs s' hs' w hw w' hw' hpq
        split_ifs at hv
        · obtain ⟨j, hj, hv⟩ := hv; exact ⟨j, by omega, v, hv, hvd⟩
        · exact ⟨m, by omega, v, hv.2, hvd⟩
      · intro p hp q hq r hr hpq hrq
        obtain ⟨sp, hsp, wp, hwp, rfl⟩ := Finset.mem_image₂.1 hp
        obtain ⟨sq, hsq, wq, hwq, rfl⟩ := Finset.mem_image₂.1 hq
        obtain ⟨sr, hsr, wr, hwr, rfl⟩ := Finset.mem_image₂.1 hr
        by_cases h : wp = wq ∧ wr = wq
        · obtain ⟨rfl, rfl⟩ := h
          simp only [add_sub_add_right_eq_sub, ← smul_sub, angle_smul_left_of_pos _ _ hc0,
            angle_smul_right_of_pos _ _ hc0]
          exact hang sp hsp sq hsq sr hsr (fun h => hpq (by rw [h])) (fun h => hrq (by rw [h]))
        · obtain ⟨v, hvd, hv⟩ := key sp hsp sq hsq wp hwp wq hwq hpq
          obtain ⟨x, hxd, hx⟩ := key sr hsr sq hsq wr hwr wq hwq hrq
          have hvx : angle v x ≤ β := by
            split_ifs at hv hx with h1 h2 h2
            · exact absurd ⟨h1, h2⟩ h
            · obtain ⟨j, hj, hv⟩ := hv; exact dirs j hj v x hv hx.2
            · obtain ⟨j, hj, hx⟩ := hx; rw [angle_comm]; exact dirs j hj x v hx hv.2
            · have : wp = wr := by
                simp only [hW, Finset.mem_insert, Finset.mem_singleton] at hwp hwq hwr; grind
              rw [hv.1, hx.1, this, angle_self (sub_ne_zero.2 h2)]
              have : 0 ≤ m * (π / t) := by positivity
              linarith
          rw [angle_comm _ x] at hxd
          linarith [angle_le_angle_add_angle (c • sp + wp - (c • sq + wq)) v
              (c • sr + wr - (c • sq + wq)),
            angle_le_angle_add_angle v x (c • sr + wr - (c • sq + wq))]
  obtain ⟨S, h1, _, h3⟩ := build t le_rfl
  exact ⟨S, h1, h3⟩
