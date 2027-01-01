import OMAStatements.S_mo_422274_c2

open Metric Set OMA.S_mo_422274_c2
open scoped NNReal

private theorem finiteDbl {X : Type} [MetricSpace X] {B : Set X}
    (h : B.Finite) : Doubling B := by
  obtain ⟨n, hn⟩ := h.exists_encard_eq_coe
  exact ⟨n, fun _ _ _ _ => (coveringNumber_le_encard_self _).trans
    ((encard_mono inter_subset_left).trans hn.le)⟩

private theorem lowerZero {X : Type} [MetricSpace X] (A : Set X) (P : Set X → Prop) :
    0 ∈ lowerBounds (distances A P) := by
  rintro _ ⟨_, _, _, _, _, rfl⟩
  exact hausdorffDist_nonneg

private theorem upper {X : Type} [MetricSpace X] {A : Set X}
    (ha : IsCompact A) (hne : A.Nonempty) (C d : ℝ) :
    ∃ e : ℝ, IsGLB (distances A (fun B => CoverBound A B C d)) e ∧
      0 ≤ e ∧ e ≤ diam A := by
  obtain ⟨x, hx⟩ := hne
  have sub : {x} ⊆ A := singleton_subset_iff.mpr hx
  have mem : hausdorffDist A {x} ∈ distances A (fun B => CoverBound A B C d) := by
    refine ⟨{x}, sub, singleton_nonempty _, finiteDbl (finite_singleton _), ?_, rfl⟩
    intro r hr h
    rw [diam_singleton] at h
    exact False.elim ((not_lt_of_ge h) (by exact_mod_cast hr))
  have g := isGLB_csInf ⟨_, mem⟩ ⟨0, lowerZero _ _⟩
  refine ⟨_, g, g.2 (lowerZero _ _), (g.1 mem).trans ?_⟩
  simpa only [union_eq_self_of_subset_right sub] using
    hausdorffDist_le_diam ⟨x,hx⟩ ha.isBounded (singleton_nonempty x) (ha.isBounded.subset sub)

private theorem sharp {X : Type} [MetricSpace X] [Fintype X] [Nontrivial X]
    (C d D : ℝ) (hD : 0 < D) (sep : ∀ x y : X, x ≠ y → dist x y = D)
    (big : C * (D / (D / 2)) ^ d < (Fintype.card X : ℝ)) :
    (univ : Set X).Nonempty ∧ diam (univ : Set X) = D ∧
    IsGLB (distances (univ : Set X) (fun B => CoverBound univ B C d)) D := by
  have compact : IsCompact (univ : Set X) := (finite_univ).isCompact
  have hd : diam (univ : Set X) = D := by
    obtain ⟨x,y,hxy⟩ := exists_pair_ne X
    refine le_antisymm (diam_le_of_forall_dist_le hD.le ?_) ?_
    · intro a _ b _
      rcases eq_or_ne a b with h | h
      · simpa [h] using hD.le
      · exact (sep a b h).le
    · exact (sep x y hxy).ge.trans (dist_le_diam_of_mem compact.isBounded
        (mem_univ x) (mem_univ y))
  obtain ⟨e,g,_,he⟩ := upper compact univ_nonempty C d
  refine ⟨univ_nonempty, hd, ?_, fun _ h => (g.2 h).trans (he.trans hd.le)⟩
  rintro _ ⟨B, sub, hn, _, bound, rfl⟩
  by_contra! h
  have full : B = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_univ x) h
      (hausdorffEDist_ne_top_of_nonempty_of_bounded univ_nonempty hn
        compact.isBounded (compact.isBounded.subset sub))
    by_cases eq : x = y
    · exact eq.symm ▸ hy
    · exact False.elim ((sep x y eq).not_lt hxy)
  subst B
  let r : ℝ≥0 := ⟨D / 2, (half_pos hD).le⟩
  obtain ⟨k,hk,hk'⟩ := bound r (show 0 < D / 2 from half_pos hD)
    ((half_lt_self hD).le.trans hd.ge)
  obtain ⟨T,_,_,cov,ct⟩ := exists_set_encard_eq_coveringNumber
    (ne_top_of_le_ne_top (by simp) hk)
  have ht : T = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy⟩ := mem_iUnion.mp (isCover_iff_subset_iUnion_closedBall.mp cov (mem_univ x))
    obtain ⟨yt,hy⟩ := mem_iUnion.mp hy
    by_cases eq : x = y
    · exact eq.symm ▸ yt
    · have bad : dist x y ≤ D / 2 := mem_closedBall.mp hy
      rw [sep x y eq] at bad
      exact False.elim ((half_lt_self hD).not_ge bad)
  rw [ht, encard_univ, ENat.card_eq_coe_fintype_card] at ct
  have small : Fintype.card X ≤ k := by exact_mod_cast ct.le.trans hk
  rw [hd] at hk'
  exact big.not_ge ((Nat.cast_le.mpr small).trans hk')

theorem OMA.solution : type_of% @OMA.S_mo_422274_c2.main := by
  intro C d _ _
  constructor
  · intro X inst sep A ha hn
    refine ⟨⟨lowerZero _ _, ?_⟩, upper ha hn C d⟩
    intro b hb
    by_contra! h
    obtain ⟨T,sub,fin,cov⟩ := finite_cover_balls_of_compact ha (half_pos h)
    have near : ∀ x ∈ A, ∃ y ∈ T, dist x y ≤ b / 2 := by
      intro x hx
      obtain ⟨y,hy⟩ := mem_iUnion.mp (cov hx)
      obtain ⟨yt,hy⟩ := mem_iUnion.mp hy
      exact ⟨y,yt,(mem_ball.mp hy).le⟩
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy,_⟩ := near x hx
    have le : b ≤ hausdorffDist A T := hb ⟨T,sub,⟨y,hy⟩,finiteDbl fin,trivial,rfl⟩
    exact (half_lt_self h).not_ge (le.trans (hausdorffDist_le_of_mem_dist
      (half_pos h).le near (fun z hz => ⟨z,sub hz,by simpa using (half_pos h).le⟩)))
  · intro D hD
    obtain ⟨n,hn⟩ := exists_nat_gt (C * (D / (D / 2)) ^ d)
    let m : MetricSpace (Fin (n + 2)) :=
      { dist x y := if x = y then 0 else D
        dist_self x := by simp
        dist_comm x y := by simp [eq_comm]
        dist_triangle x y z := by
          split_ifs <;> first | linarith | grind
        eq_of_dist_eq_zero := by
          intro x y h
          split at h
          · assumption
          · exact False.elim (hD.ne' h) }
    refine ⟨Fin (n + 2), m, inferInstance, sharp C d D hD ?_ ?_⟩
    · intro x y h
      exact if_neg h
    · rw [Fintype.card_fin]
      push_cast
      linarith
