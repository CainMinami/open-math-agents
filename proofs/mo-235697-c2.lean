import OMAStatements.S_mo_235697_c2

open Finset OMA.S_mo_235697_c2

namespace BallSearch
variable {d k n : ℕ} [NeZero k] [NeZero n]
  (b : Fin n → Point d) (p : Fin k → Fin n → Point d)

private theorem attained (x : Pick k n) :
    ∃ c, radius b p x c = score b p x := by
  have hc : Continuous (radius b p x) := by
    unfold radius
    apply Continuous.max (continuous_const.dist continuous_id)
    have h := Continuous.finset_sup' (s := (univ : Finset (Fin k)))
      (f := fun i (c : Point d) => dist (p i (x.2 i)) c)
      univ_nonempty (fun _ _ => continuous_const.dist continuous_id)
    have he : (fun c : Point d => univ.sup' univ_nonempty
        (fun i => dist (p i (x.2 i)) c)) =
        univ.sup' univ_nonempty (fun i (c : Point d) => dist (p i (x.2 i)) c) := by
      funext c
      rw [Finset.sup'_apply]
    rw [he]
    exact h
  let a := b x.1
  have ha : a ∈ Metric.closedBall a (radius b p x a) := by
    rw [Metric.mem_closedBall]
    exact le_max_left _ _
  obtain ⟨c, _, h⟩ := (isCompact_closedBall a (radius b p x a)).exists_isMinOn
    ⟨a, ha⟩ hc.continuousOn
  refine ⟨c, Eq.symm (ciInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_
    (fun _ hw => ⟨c, hw⟩))⟩
  intro z
  by_cases hz : z ∈ Metric.closedBall a (radius b p x a)
  · exact h hz
  rw [Metric.mem_closedBall, dist_comm, not_le] at hz
  exact (h ha).trans (hz.le.trans (le_max_left _ _))

private theorem keep (x : Pick k n) (c : Point d)
    (h : radius b p x c ≤ bound b p) : x ∈ candidates b p := by
  refine mem_biUnion.mpr ⟨x.1, mem_univ _, mem_image.mpr ⟨x.2,
    Fintype.mem_piFinset.mpr ?_, rfl⟩⟩
  intro i
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  refine mem_filter.mpr ⟨mem_univ _, (dist_triangle _ c _).trans ?_⟩
  rw [two_mul, dist_comm c]
  exact add_le_add h₁ ((le_sup' (fun j => dist (p j (x.2 j)) c) (mem_univ i)).trans h₂)

private theorem seed :
    ∃ x : Pick k n, radius b p x (b x.1) ≤ bound b p := by
  let D := fun a i => univ.inf' univ_nonempty fun j => dist (b a) (p i j)
  obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty
    (fun a => univ.sup' univ_nonempty (D a))
  have h : ∀ i, ∃ j, D a i = dist (b a) (p i j) := by
    intro i
    obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => dist (b a) (p i j))
    exact ⟨j, hj⟩
  choose f hf using h
  have hl (i) : dist (p i (f i)) (b a) ≤ bound b p := by
    rw [dist_comm, ← hf i]
    exact (le_sup' (D a) (mem_univ i)).trans ha.ge
  refine ⟨(a,f), max_le ?_ (sup'_le _ _ (fun i _ => hl i))⟩
  simp only [dist_self]
  exact dist_nonneg.trans (hl 0)

end BallSearch

theorem OMA.solution : type_of% @OMA.S_mo_235697_c2.main := by
  intro d k n hk hn b p
  obtain ⟨s, hs⟩ := BallSearch.seed b p
  have hmem := BallSearch.keep b p s _ hs
  have lower (x : Pick k n) (c) : score b p x ≤ radius b p x c :=
    ciInf_le (show BddBelow (Set.range (radius b p x)) from by
      refine ⟨0, ?_⟩
      rintro _ ⟨z,rfl⟩
      exact dist_nonneg.trans (le_max_left _ _)) c
  have count : (candidates b p).card ≤ ∑ a, ∏ i, (nearby b p a i).card := by
    unfold candidates
    refine card_biUnion_le.trans (sum_le_sum fun a _ => ?_)
    rw [← Fintype.card_piFinset]
    exact card_image_le
  refine ⟨BallSearch.attained b p, ⟨s,hmem⟩, ?_, count, ?_⟩
  · intro x _ hx
    obtain ⟨c,hc⟩ := BallSearch.attained b p x
    refine ⟨c, fun y z => ?_⟩
    rw [hc]
    rcases le_total (radius b p y z) (bound b p) with h | h
    · exact (hx y (BallSearch.keep b p y z h)).trans (lower y z)
    · exact (hx s hmem).trans ((lower s _).trans (hs.trans h))
  · intro m hm
    have h : (candidates b p).card ≤ n * m ^ k := by
      refine count.trans ?_
      calc
        _ ≤ ∑ _a : Fin n, ∏ _i : Fin k, m :=
          sum_le_sum fun a _ => prod_le_prod' fun i _ => hm a i
        _ = _ := by simp
    refine ⟨h, fun hmn => h.trans_lt ?_⟩
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hmn (Nat.zero_le _) (NeZero.ne k))
      (NeZero.pos n)
