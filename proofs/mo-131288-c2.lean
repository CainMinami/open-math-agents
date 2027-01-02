import OMAStatements.S_mo_131288_c2
open Metric Set OMA.S_mo_131288_c2

private lemma small {n : ℕ} {Ω : Set (E n)} {f : E n → ℝ}
    (hf : ContinuousOn f Ω) {x : E n} {r : ℝ} (hr : 0 < r)
    (h : ball x (2*r) ⊆ Ω) : Bornology.IsBounded (f '' ball x r) :=
  ((isCompact_closedBall x r).image_of_continuousOn
    (hf.mono ((closedBall_subset_ball (by linarith : r < 2*r)).trans h))).isBounded.subset
      (image_mono ball_subset_closedBall)

theorem OMA.solution : type_of% @OMA.S_mo_131288_c2.main := by
  intro n Ω f _ _ hf
  constructor
  · rintro ⟨M, hM, hd⟩
    let q := (2*(M+1))⁻¹
    have hq : 0 < q := by unfold q; positivity
    have he : q * (2*(M+1)) = 1 := inv_mul_cancel₀ (by positivity)
    refine ⟨q, 4*(M+1), hq, ?_, by positivity, ?_⟩
    · nlinarith
    intro x r N hr hΩ hab y hy
    obtain ⟨a, ha, b, hb, hne⟩ := hab
    cases N with
    | zero =>
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ k =>
      have hfirst : ball x (2*r) ⊆ Ω := by
        apply Set.Subset.trans _ hΩ
        apply ball_subset_ball
        rw [pow_succ]
        have ht : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
        nlinarith
      have bs := small hf hr hfirst
      have dp : 0 < diam (f '' ball x r) :=
        (dist_pos.mpr hne).trans_le (dist_le_diam_of_mem bs (mem_image_of_mem f ha)
          (mem_image_of_mem f hb))
      have pair : ∃ u ∈ ball x r, ∃ v ∈ ball x r,
          diam (f '' ball x r) / 2 < dist (f u) (f v) := by
        by_contra! hn
        have hh : diam (f '' ball x r) ≤ diam (f '' ball x r) / 2 := by
          apply diam_le_of_forall_dist_le (by positivity)
          rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
          exact hn u hu v hv
        linarith
      obtain ⟨u,hu,v,hv,huv⟩ := pair
      refine ⟨u,hu,v,hv,?_⟩
      have aux : ∀ (j : ℕ) (s : ℝ) (z : ℕ → E n), 0 < s →
          ball x (2^j*s) ⊆ Ω → 0 < diam (f '' ball x s) →
          (∀ i ≤ j, z i ∈ ball x (2^i*s)) →
          ∑ i ∈ Finset.range j, q^i * dist (f (z i)) (f (z (i+1))) ≤
            2*(M+1)*diam (f '' ball x s) := by
        intro j
        induction j with
        | zero =>
          intro s z hs _ hp _
          simp only [Finset.range_zero, Finset.sum_empty]
          positivity
        | succ j ih =>
          intro s z hs hw hp hz
          rw [pow_succ, mul_assoc] at hw
          have hw' : ball x (2*s) ⊆ Ω :=
            (ball_subset_ball (le_mul_of_one_le_left (by positivity)
              (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))).trans hw
          obtain ⟨bd,le⟩ := hd x s hs hw' hp
          have inc : ball x s ⊆ ball x (2*s) := ball_subset_ball (by linarith)
          have ht := ih (2*s) (fun i => z (i+1)) (by positivity) hw
            (hp.trans_le (diam_mono (image_mono inc) bd)) (by
              intro i hi
              simpa only [pow_succ, mul_assoc] using hz (i+1) (by omega))
          have h0 : z 0 ∈ ball x s := by simpa using hz 0 (by omega)
          have h1 : z 1 ∈ ball x (2*s) := by simpa using hz 1 (by omega)
          have step := dist_le_diam_of_mem bd (mem_image_of_mem f (inc h0))
            (mem_image_of_mem f h1)
          rw [Finset.sum_range_succ', pow_zero, one_mul]
          simp_rw [pow_succ, mul_comm _ q, mul_assoc q]
          rw [← Finset.mul_sum]
          have tail := mul_le_mul_of_nonneg_left ht hq.le
          rw [← mul_assoc q, he, one_mul] at tail
          linarith
      have bound := aux (k+1) r y hr hΩ dp hy
      nlinarith
  · rintro ⟨q,C,hq,_,hc,H⟩
    refine ⟨2*C, by positivity, ?_⟩
    intro x r hr hΩ hp
    have bs := small hf hr hΩ
    have hab : ∃ a ∈ ball x r, ∃ b ∈ ball x r, f a ≠ f b := by
      by_contra! hn
      apply hp.not_ge
      apply diam_le_of_forall_dist_le le_rfl
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      simp [hn a ha b hb]
    have point : ∀ a ∈ ball x (2*r), dist (f x) (f a) ≤ C * diam (f '' ball x r) := by
      intro a ha
      obtain ⟨u,hu,v,hv,h⟩ := H x r 1 hr (by simpa using hΩ) hab
        (fun i => if i = 0 then x else a) (by
          intro i hi
          interval_cases i
          · simpa using (mem_ball_self hr : x ∈ ball x r)
          · simpa using ha)
      simp at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (dist_le_diam_of_mem bs (mem_image_of_mem f hu) (mem_image_of_mem f hv)) hc)
    have all : ∀ a ∈ f '' ball x (2*r), ∀ b ∈ f '' ball x (2*r),
        dist a b ≤ 2*C*diam (f '' ball x r) := by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      linarith [dist_triangle_left (f a) (f b) (f x), point a ha, point b hb,
        dist_comm (f a) (f x), dist_comm (f b) (f x)]
    exact ⟨isBounded_iff.mpr ⟨_, fun _ ha _ hb => all _ ha _ hb⟩,
      diam_le_of_forall_dist_le (by positivity) all⟩
