import OMAStatements.S_mo_360815_c2

open Set Metric Bornology OMA.S_mo_360815_c2

private theorem oval_of_convex (g : Plane → ℝ) (c : ℝ)
    (hg : Continuous g) (hc : ConvexOn ℝ univ g)
    (hb : IsBounded {x | g x ≤ c}) (hne : ∃ x, g x < c) : Oval g c := by
  let U := {x | g x < c}
  let K := {x | g x ≤ c}
  have hu : IsOpen U := isOpen_lt hg continuous_const
  have hk : IsClosed K := isClosed_le hg continuous_const
  have cu : Convex ℝ U := by simpa only [sep_univ] using hc.convex_lt c
  have ck : Convex ℝ K := by simpa only [sep_univ] using hc.convex_le c
  have ne : (interior U).Nonempty := hu.interior_eq.symm ▸ (show U.Nonempty from hne)
  have clos : closure U = K := by
    refine Subset.antisymm (closure_minimal (show U ⊆ K from fun x hx => (show g x < c from hx).le) hk) ?_
    obtain ⟨p, hp⟩ := hne
    intro q hq
    change g q ≤ c at hq
    have sub : openSegment ℝ p q ⊆ U := by
      rintro _ ⟨a, b, ha, hb', hab, rfl⟩
      refine lt_of_le_of_lt (hc.2 (mem_univ p) (mem_univ q) ha.le hb'.le hab) ?_
      simp only [smul_eq_mul]
      calc
        _ < a * c + b * c := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hp ha) (mul_le_mul_of_nonneg_left hq hb'.le)
        _ = c := by rw [← add_mul, hab, one_mul]
    exact closure_mono sub (segment_subset_closure_openSegment (right_mem_segment ..))
  have hi : interior K = U := by
    rw [← clos, cu.interior_closure_eq_interior_of_nonempty_interior ne, hu.interior_eq]
  have fr : frontier K = {x | g x = c} := by
    rw [frontier, hk.closure_eq, hi]
    ext x
    change (g x ≤ c ∧ ¬ g x < c) ↔ g x = c
    exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2), fun h => ⟨h.le, h.not_lt⟩⟩
  obtain ⟨h, h₁, h₂, h₃⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall ck
      (by rw [hi]; exact hne) hb
  rw [hi] at h₁
  rw [hk.closure_eq] at h₂
  rw [fr] at h₃
  exact ⟨ck, fr, h, h₁, h₂, h₃⟩

theorem OMA.solution : type_of% @OMA.S_mo_360815_c2.main := by
  intro n hn P c
  suffices general : ∀ f : (Fin n → ℝ) → ℝ, ContinuousOn f (Ici 0) →
      ConvexOn ℝ (Ici 0) f → MonotoneOn f (Ici 0) →
      (∃ r : ℝ, 0 ≤ r ∧ c < f (fun _ => r)) →
      (∃ x, f (radii P x) < c) → Oval (fun x => f (radii P x)) c by
    refine ⟨general, general (fun v => ∑ i, v i) ?_ ?_ ?_ ?_⟩
    · exact (continuous_finsetSum _ (fun i _ => continuous_apply i)).continuousOn
    · refine ⟨convex_Ici _, ?_⟩
      intro x _ y _ a b _ _ _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum, le_refl]
    · intro x _ y _ h
      exact Finset.sum_le_sum fun i _ => h i
    · let r := max 0 c + 1
      have hr : 0 ≤ r := by unfold r; linarith [le_max_left (0 : ℝ) c]
      refine ⟨r, hr, lt_of_lt_of_le (show c < r by unfold r; linarith [le_max_right (0 : ℝ) c]) ?_⟩
      exact Finset.single_le_sum (f := fun _ : Fin n => r) (fun _ _ => hr)
        (Finset.mem_univ (0 : Fin n))
  rintro f hf hc hm ⟨r, hr, hrc⟩ hne
  have pos (x : Plane) : radii P x ∈ Ici 0 := fun i => dist_nonneg
  refine oval_of_convex _ _ (hf.comp_continuous ?_ pos) ⟨convex_univ, ?_⟩ ?_ hne
  · exact continuous_pi fun i => continuous_id.dist (continuous_const (y := P i))
  · intro x _ y _ a b ha hb hab
    refine le_trans (hm (pos _) (hc.1 (pos x) (pos y) ha hb hab) ?_)
      (hc.2 (pos x) (pos y) ha hb hab)
    intro i
    exact (convexOn_univ_dist (P i)).2 (mem_univ x) (mem_univ y) ha hb hab
  · obtain ⟨M, hM⟩ := Finite.bddAbove_range (fun i => dist (P i) 0)
    refine (isBounded_iff_subset_closedBall 0).2 ⟨r + M, ?_⟩
    intro x hx
    rw [mem_closedBall]
    by_contra! h
    apply (not_lt_of_ge (show f (radii P x) ≤ c from hx))
    refine lt_of_lt_of_le hrc (hm (fun _ => hr) (pos x) ?_)
    intro i
    change r ≤ dist x (P i)
    linarith [dist_triangle x (P i) 0, show dist (P i) 0 ≤ M from hM (mem_range_self i)]
