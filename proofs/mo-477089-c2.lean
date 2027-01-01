import OMAStatements.S_mo_477089_c2

open OMA.S_mo_477089_c2 Set Metric AffineSubspace

namespace VoronoiProof
variable {n : ℕ} {L : AddSubgroup (Space n)}

lemma translate (x : Space n) (t : L) :
    x ∈ tile L t ↔ ∃ p ∈ sites L, x ∈ cell L (p + t) := by
  constructor
  · rintro ⟨p, hp, hx⟩
    refine ⟨p, hp, fun q => ?_⟩
    have h := hx (q - t)
    rw [AddSubgroup.coe_sub, dist_sub_right] at h
    rw [← dist_sub_right x (↑(p + t)) (↑t),
      AddSubgroup.coe_add, add_sub_cancel_right]
    exact h
  · rintro ⟨p, hp, hx⟩
    refine ⟨p, hp, fun q => ?_⟩
    have h := hx (q + t)
    simpa only [AddSubgroup.coe_add, dist_sub_eq_dist_add_left] using h

variable [DiscreteTopology L]

lemma finSites (R : ℝ) (hr : ∀ x : Space n, ∃ p : L, dist x (p : Space n) ≤ R) :
    (sites L).Finite := by
  have hc : IsClosed (L : Set (Space n)) := AddSubgroup.isClosed_of_discrete
  apply (hc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall 0 (R + R))).finite_of_discrete.subset
  intro p hp
  change dist (p : Space n) 0 ≤ R + R
  rcases hp with h | ⟨_, x, he, r, hr', h⟩
  · obtain ⟨q, hq⟩ := hr 0
    have := dist_nonneg.trans hq
    rw [h, AddSubgroup.coe_zero, dist_self]
    linarith
  · obtain ⟨q, hq⟩ := hr x
    have hx := (h x (mem_ball_self hr') he).1 q
    rw [AddSubgroup.coe_zero] at hx
    exact (dist_triangle _ x _).trans (add_le_add
      (by rw [dist_comm, ← he]; exact hx.trans hq) (hx.trans hq))

lemma nearest (L : AddSubgroup (Space n)) [DiscreteTopology L] (x : Space n) :
    ∃ p : L, x ∈ cell L p := by
  have hc : IsClosed (L : Set (Space n)) := AddSubgroup.isClosed_of_discrete
  obtain ⟨p, hp, he⟩ := hc.exists_infDist_eq_dist ⟨0, L.zero_mem⟩ x
  exact ⟨⟨p, hp⟩, fun q => he ▸ infDist_le_dist_of_mem q.property⟩

lemma center (p : L) : (p : Space n) ∈ interior (cell L p) := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_singleton_iff.mp (isOpen_discrete ({p} : Set L))
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨r / 2, by positivity, ?_⟩
  intro x hx q
  by_contra! h
  have he : q = p := hs q (by
    change dist (q : Space n) (p : Space n) < r
    have ht := dist_triangle (q : Space n) x (p : Space n)
    rw [dist_comm _ x] at ht
    rw [mem_ball] at hx
    linarith)
  exact (lt_irrefl _) (he ▸ h)

lemma genericPoint (L : AddSubgroup (Space n)) [DiscreteTopology L]
    (U : Set (Space n)) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, Function.Injective (fun p : L => dist x (p : Space n)) := by
  let : Countable L := countable_of_Lindelof_of_discrete
  let I := {z : L × L // z.1 ≠ z.2}
  let D := fun i : I => {x : Space n | dist x (i.val.1 : Space n) ≠ dist x (i.val.2 : Space n)}
  have hd : Dense (⋂ i, D i) := by
    apply dense_iInter_of_isOpen
    · intro i
      exact isOpen_ne_fun (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)
    intro i
    rw [dense_iff_inter_open]
    intro V hv hn
    by_contra h
    have sub : affineSpan ℝ V ≤ perpBisector (i.val.1 : Space n) (i.val.2 : Space n) := by
      apply affineSpan_le.mpr
      intro x hx
      exact mem_perpBisector_iff_dist_eq.mpr (Classical.byContradiction fun e => h ⟨x, hx, e⟩)
    rw [hv.affineSpan_eq_top hn] at sub
    exact i.property (Subtype.ext (perpBisector_eq_top.mp (top_unique sub)))
  obtain ⟨x, hx, hg⟩ := hd.inter_open_nonempty U ho hne
  refine ⟨x, hx, fun p q he => ?_⟩
  by_contra h
  exact (mem_iInter.mp hg ⟨(p,q), h⟩) he

lemma inside (t p : L) (hp : p ∈ sites L) :
    (↑(p + t) : Space n) ∈ interior (tile L t) := by
  apply interior_mono _ (center (p + t))
  exact fun x hx => (translate x t).mpr ⟨p, hp, hx⟩

lemma labels (H : AddSubgroup L) (ht : tiles L H) :
    Function.Bijective (fun p : sites L => QuotientAddGroup.mk' H p.val) := by
  constructor
  · intro p q he
    have hm : -p.val + q.val ∈ H := QuotientAddGroup.eq.mp he
    have hi := inside (-p.val + q.val) p.val p.property
    rw [show p.val + (-p.val + q.val) = q.val by abel] at hi
    have hj := inside 0 q.val q.property
    rw [add_zero] at hj
    have h := ht.2 _ hm 0 H.zero_mem _ hi hj
    exact Subtype.ext (neg_add_eq_zero.mp h)
  · intro a
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective H a
    obtain ⟨t, ht', hz⟩ := ht.1 (z : Space n)
    obtain ⟨p, hp, hc⟩ := (translate _ t).mp hz
    have hz' : z = p + t := Subtype.ext (dist_eq_zero.mp
      (le_antisymm ((hc z).trans (dist_self _).le) dist_nonneg))
    refine ⟨⟨p, hp⟩, QuotientAddGroup.eq.mpr ?_⟩
    change -p + z ∈ H
    rwa [hz', neg_add_cancel_left]

lemma fromLabels {A : Type} [AddCommGroup A] (f : L →+ A)
    (hf : Function.Bijective (fun p : sites L => f p.val)) : tiles L f.ker := by
  constructor
  · intro x
    obtain ⟨z, hz⟩ := nearest L x
    obtain ⟨p, hp⟩ := hf.2 (f z)
    change f p.val = f z at hp
    refine ⟨z - p.val, ?_, (translate x _).mpr ⟨p.val, p.property, ?_⟩⟩
    · change f (z - p.val) = 0
      rw [map_sub, hp, sub_self]
    · rwa [add_sub_cancel]
  · intro t ht u hu x hxt hxu
    obtain ⟨y, ⟨hyt, hyu⟩, hy⟩ := genericPoint L _
      (isOpen_interior.inter isOpen_interior) ⟨x, hxt, hxu⟩
    obtain ⟨p, hp, h₁⟩ := (translate y t).mp (interior_subset hyt)
    obtain ⟨q, hq, h₂⟩ := (translate y u).mp (interior_subset hyu)
    have he : p + t = q + u := hy (le_antisymm (h₁ _) (h₂ _))
    have hm := congrArg f he
    change f t = 0 at ht
    change f u = 0 at hu
    rw [map_add, map_add, ht, hu, add_zero, add_zero] at hm
    have hpq : p = q := congrArg Subtype.val (hf.1 (a₁ := ⟨p,hp⟩) (a₂ := ⟨q,hq⟩) hm)
    rw [hpq] at he
    exact add_left_cancel he

end VoronoiProof

open VoronoiProof

theorem OMA.solution : type_of% @OMA.S_mo_477089_c2.main := by
  intro n L inst hr
  obtain ⟨R, hR⟩ := hr
  refine ⟨finSites R hR, ?_, ?_⟩
  · rintro ⟨H, hH, ht⟩
    exact ⟨L ⧸ H, inferInstance, AddSubgroup.finiteIndex_iff_finite_quotient.mp hH,
      QuotientAddGroup.mk' H, labels H ht⟩
  · rintro ⟨A, g, hA, f, hf⟩
    exact ⟨f.ker, AddSubgroup.finiteIndex_ker f, fromLabels f hf⟩
