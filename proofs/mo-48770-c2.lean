import OMAStatements.S_mo_48770_c2

open Metric Filter Topology OMA.S_mo_48770_c2

theorem OMA.solution : type_of% @OMA.S_mo_48770_c2.main := by
  intro d D S F f h _ _ _ _ hf hHaus hF hb
  let X := EuclideanSpace ℝ (Fin d)
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pair (x : X) (hx : x ∈ D) (y : X) (hy : y ∈ D) :
      |f x| ≤ h ∧ |f x - f y| ≤ h * dist x y := by
    have step (k : ℕ) : ∃ n : ℕ, ∃ a b : X, a ∈ S n ∧ b ∈ S n ∧
        dist a x < r k ∧ dist b y < r k ∧
        |F n a - f a| ≤ r k ∧ |F n b - f b| ≤ r k := by
      have pos : 0 < r k := by unfold r; positivity
      have small : r k ≤ 1 := by
        unfold r
        exact div_le_self (by norm_num) (by simp)
      obtain ⟨n, hn, he⟩ := ((hHaus.eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.mpr pos))).and
        ((hF _ (isCompact_closedBall x 1) _ pos).and
          (hF _ (isCompact_closedBall y 1) _ pos))).exists
      have H : hausdorffEDist D (S n) < ENNReal.ofReal (r k) := by
        rw [hausdorffEDist_comm]
        exact hn
      obtain ⟨a, ha, da⟩ := exists_edist_lt_of_hausdorffEDist_lt hx H
      obtain ⟨b, hb', db⟩ := exists_edist_lt_of_hausdorffEDist_lt hy H
      have ax := (dist_comm a x).trans_lt (edist_lt_ofReal.mp da)
      have by' := (dist_comm b y).trans_lt (edist_lt_ofReal.mp db)
      exact ⟨n, a, b, ha, hb', ax, by',
        he.1.1 a (mem_closedBall.mpr (ax.le.trans small)),
        he.2.1 b (mem_closedBall.mpr (by'.le.trans small))⟩
    choose n a b H using step
    have lim (u : ℕ → X) (z : X) (du : ∀ k, dist (u k) z < r k)
        (eu : ∀ k, |F (n k) (u k) - f (u k)| ≤ r k) :
        Tendsto u atTop (𝓝 z) ∧ Tendsto (fun k => F (n k) (u k)) atTop (𝓝 (f z)) := by
      have hu : Tendsto u atTop (𝓝 z) := Metric.tendsto_nhds.mpr fun ε ep =>
        (hr.eventually (gt_mem_nhds ep)).mono fun k hk => (du k).trans hk
      have he : Tendsto (fun k => F (n k) (u k) - f (u k)) atTop (𝓝 0) := by
        apply Metric.tendsto_nhds.mpr
        intro ε ep
        filter_upwards [hr.eventually (gt_mem_nhds ep)] with k hk
        rw [Real.dist_eq, sub_zero]
        exact (eu k).trans_lt hk
      exact ⟨hu, by simpa [Function.comp_def] using he.add ((hf.tendsto z).comp hu)⟩
    obtain ⟨ha, fa⟩ := lim a x (fun k => (H k).2.2.1) (fun k => (H k).2.2.2.2.1)
    obtain ⟨hc, fb⟩ := lim b y (fun k => (H k).2.2.2.1) (fun k => (H k).2.2.2.2.2)
    exact ⟨le_of_tendsto fa.abs (Eventually.of_forall fun k => (hb (n k)).1 _ (H k).1),
      le_of_tendsto_of_tendsto (fa.sub fb).abs (tendsto_const_nhds.mul (ha.dist hc))
        (Eventually.of_forall fun k => (hb (n k)).2 _ (H k).1 _ (H k).2.1)⟩
  exact ⟨fun x hx => (pair x hx x hx).1, fun x hx y hy => (pair x hx y hy).2⟩
