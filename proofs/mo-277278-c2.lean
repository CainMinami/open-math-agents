import OMAStatements.S_mo_277278_c2

open OMA.S_mo_277278_c2 Filter Topology

namespace CardinalityCut
variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {s : Finset (Row m n)} {x y z : X n} {q : Bool} {t : ℝ}

private lemma box (hx : x ∈ base A b) (j : Fin n) : 0 ≤ x j ∧ x j ≤ 1 := by
  have h : -x j ≤ 0 := hx (.inr (.inr j))
  exact ⟨neg_nonpos.mp h, hx (.inr (.inl j))⟩

private lemma bounds :
    BddBelow (weight '' face A b s) ∧ BddAbove (weight '' face A b s) := by
  constructor
  · refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [weight, LinearMap.sum_apply]
    exact Finset.sum_nonneg fun j _ => (box hu.1 j).1
  · refine ⟨∑ _j : Fin n, (1 : ℝ), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [weight, LinearMap.sum_apply]
    exact Finset.sum_le_sum fun j _ => (box hu.1 j).2

private lemma cap (h : t ∈ levels q (weight x)) : weight x ≤ t := by
  cases q <;> simp [levels] at h <;> linarith

private lemma atLevel (h : weight x = t) : t ∈ levels q (weight x) := by
  cases q <;> simp [levels, h]

private lemma tight {a c u v r : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : a + c = 1)
    (hu : u ≤ r) (hv : v ≤ r) (he : a*u + c*v = r) : u = r := by
  by_contra h
  nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hu h) ha,
    mul_le_mul_of_nonneg_left hv hc.le, congrArg (· * r) hs]

private lemma inheritFace (hx : x ∈ face A b s) (hy : y ∈ base A b)
    (hz : z ∈ base A b) (h : x ∈ openSegment ℝ y z) : y ∈ face A b s := by
  obtain ⟨a,c,ha,hc,hs,rfl⟩ := h
  refine ⟨hy, fun i hi => tight ha hc hs (hy i) (hz i) ?_⟩
  simpa only [map_add, map_smul, smul_eq_mul] using hx.2 i hi

private lemma edgeBad (hne : (face A b s).Nonempty) (hin : Set.InjOn weight (face A b s))
    (ht : t ∈ Set.Ioo (sInf (weight '' face A b s)) (sSup (weight '' face A b s))) :
    ∃ x ∈ (poly A b q t).extremePoints ℝ, ¬ binary x := by
  have hb := bounds (A := A) (b := b) (s := s)
  obtain ⟨_,⟨u,hu,rfl⟩,hlt⟩ := (csInf_lt_iff hb.1 (hne.image weight)).mp ht.1
  obtain ⟨_,⟨v,hv,rfl⟩,hgt⟩ := (lt_csSup_iff hb.2 (hne.image weight)).mp ht.2
  let a := (weight v - t) / (weight v - weight u)
  let c := (t - weight u) / (weight v - weight u)
  have hd : 0 < weight v - weight u := by linarith
  have ha : 0 < a := div_pos (sub_pos.mpr hgt) hd
  have hc : 0 < c := div_pos (sub_pos.mpr hlt) hd
  have hs : a + c = 1 := by
    unfold a c
    rw [← add_div, div_eq_iff hd.ne']
    ring
  let w := a • u + c • v
  have hw : weight w = t := by
    simp only [w, map_add, map_smul, smul_eq_mul, a, c]
    field_simp
    ring
  have hf : w ∈ face A b s := by
    constructor
    · intro i
      simp only [w, map_add, map_smul, smul_eq_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hu.1 i) ha.le)
        (mul_le_mul_of_nonneg_left (hv.1 i) hc.le)).trans_eq (by rw [← add_mul, hs, one_mul])
    · intro i hi
      simp only [w, map_add, map_smul, smul_eq_mul, hu.2 i hi, hv.2 i hi, ← add_mul, hs, one_mul]
  refine ⟨w, ⟨⟨hf.1, atLevel hw⟩, ?_⟩, ?_⟩
  · intro y hy z hz h
    apply hin (inheritFace hf hy.1 hz.1 h) hf
    rw [hw]
    obtain ⟨p,r,hp,hr,hs',he⟩ := h
    apply tight hp hr hs' (cap hy.2) (cap hz.2)
    simpa only [map_add, map_smul, smul_eq_mul] using (congrArg weight he).trans hw
  · intro hbin
    have he : u = w := by
      funext j
      have ew : a * u j + c * v j = w j := rfl
      rcases hbin j with hj | hj
      · have h := tight ha hc hs (neg_nonpos.mpr (box hu.1 j).1)
          (neg_nonpos.mpr (box hv.1 j).1) (by linarith)
        linarith
      · exact (tight ha hc hs (box hu.1 j).2 (box hv.1 j).2 (ew.trans hj)).trans hj.symm
    exact hlt.ne ((congrArg weight he).trans hw)

private lemma perturb (hx : x ∈ base A b)
    (hs : ∀ i, i ∈ s ↔ row A i x = rhs b i)
    (d : X n) (hd : ∀ i ∈ s, row A i d = 0) :
    ∀ᶠ e : ℝ in 𝓝 0, x + e • d ∈ face A b s := by
  have h : ∀ᶠ e : ℝ in 𝓝 0, ∀ i, row A i x + e * row A i d ≤ rhs b i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ s
    · exact Eventually.of_forall fun e => by simp [hd i hi, (hs i).mp hi]
    · have hlt := lt_of_le_of_ne (hx i) (mt (hs i).mpr hi)
      have hc : Continuous (fun e : ℝ => row A i x + e * row A i d) := by fun_prop
      exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hlt))).mono
        fun _ he => le_of_lt he
  filter_upwards [h] with e he
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · simpa only [map_add, map_smul, smul_eq_mul] using he i
  · simp [hd i hi, (hs i).mp hi]

private lemma obstruction (hx : x ∈ (poly A b q t).extremePoints ℝ)
    (hs : ∀ i, i ∈ s ↔ row A i x = rhs b i)
    (hy : y ∈ face A b s) (hz : z ∈ face A b s) (hne : y ≠ z) :
    weight x = t ∧ weight y ≠ weight z ∧
    t ∈ Set.Ioo (sInf (weight '' face A b s)) (sSup (weight '' face A b s)) := by
  let d := y - z
  have hd : ∀ i ∈ s, row A i d = 0 := fun i hi => by
    simp [d, hy.2 i hi, hz.2 i hi]
  have h := perturb hx.1.1 hs d hd
  have hn := (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  rw [neg_zero] at hn
  have hp : ∀ᶠ e : ℝ in 𝓝 0, x + e • d ∈ face A b s ∧ x + (-e) • d ∈ face A b s :=
    h.and (hn.eventually h)
  have impossible : (∀ᶠ e : ℝ in 𝓝 0, t ∈ levels q (weight (x + e • d))) → False := by
    intro hg
    have hh := hp.and (hg.and (hn.eventually hg))
    obtain ⟨e,⟨⟨h₁,h₂⟩,g₁,g₂⟩,he⟩ :=
      ((hh.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and
        eventually_mem_nhdsWithin).exists
    have he' : 0 < e := he
    have heq := hx.2 (x₁ := x + e • d) ⟨h₁.1,g₁⟩ (x₂ := x + (-e) • d) ⟨h₂.1,g₂⟩
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
    have hzero : e • d = 0 := add_left_cancel (heq.trans (add_zero x).symm)
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left he'.ne'))
  have hw : weight x = t := by
    by_contra hne'
    apply impossible
    have hlt := lt_of_le_of_ne (cap hx.1.2) hne'
    cases q with
    | true => exact False.elim (hne' (by simpa [levels, eq_comm] using hx.1.2))
    | false =>
      have hc : Continuous (fun e : ℝ => weight x + e * weight d) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simpa using hlt))] with e he
      simpa [levels] using (show weight x + e * weight d ≤ t from le_of_lt he)
  have hw' : weight y ≠ weight z := by
    intro he
    apply impossible
    exact Eventually.of_forall fun e => atLevel (by simp [d, he, hw])
  refine ⟨hw, hw', ?_⟩
  obtain ⟨e,⟨h₁,h₂⟩,he⟩ :=
    ((hp.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and
      eventually_mem_nhdsWithin).exists
  have he' : 0 < e := he
  have hb := bounds (A := A) (b := b) (s := s)
  have h₃ := csInf_le hb.1 (Set.mem_image_of_mem weight h₁)
  have h₄ := csInf_le hb.1 (Set.mem_image_of_mem weight h₂)
  have h₅ := le_csSup hb.2 (Set.mem_image_of_mem weight h₁)
  have h₆ := le_csSup hb.2 (Set.mem_image_of_mem weight h₂)
  simp only [map_add, map_smul, smul_eq_mul, hw, neg_mul] at h₃ h₄ h₅ h₆
  have hnd : weight d ≠ 0 := by rw [show d = y - z from rfl, map_sub]; exact sub_ne_zero.mpr hw'
  rcases lt_or_gt_of_ne (mul_ne_zero he'.ne' hnd) with hh | hh <;> constructor <;> linarith

private lemma classify :
    t ∈ forbidden A b q ↔ ∃ x ∈ (poly A b q t).extremePoints ℝ, ¬ binary x := by
  classical
  constructor
  · rintro ⟨s, ⟨x,hf,hb,ht⟩ | ⟨hne,hi,ht⟩⟩
    · obtain ⟨hx,hu⟩ := Set.eq_singleton_iff_unique_mem.mp hf
      exact ⟨x, ⟨⟨hx.1,ht⟩, fun _ hy _ hz h => hu _ (inheritFace hx hy.1 hz.1 h)⟩, hb⟩
    · exact edgeBad hne hi ht
  · rintro ⟨x,hx,hb⟩
    let s := Finset.univ.filter (fun i => row A i x = rhs b i)
    have hs : ∀ i, i ∈ s ↔ row A i x = rhs b i := by simp [s]
    have hf : x ∈ face A b s := ⟨hx.1.1, fun i hi => (hs i).mp hi⟩
    refine ⟨s, ?_⟩
    by_cases h : (face A b s).Subsingleton
    · exact Or.inl ⟨x,h.eq_singleton_of_mem hf,hb,hx.1.2⟩
    · obtain ⟨y,hy,z,hz,hne⟩ := Set.not_subsingleton_iff.mp h
      refine Or.inr ⟨⟨x,hf⟩, ?_, (obstruction hx hs hy hz hne).2.2⟩
      intro u hu v hv he
      by_contra huv
      exact (obstruction hx hs hu hv huv).2.1 he

end CardinalityCut

theorem OMA.solution : type_of% @OMA.S_mo_277278_c2.main := by
  intro m n A b q
  ext t
  change (∀ x ∈ (poly A b q t).extremePoints ℝ, binary x) ↔ t ∉ forbidden A b q
  constructor
  · intro h ht
    obtain ⟨x,hx,hn⟩ := CardinalityCut.classify.mp ht
    exact hn (h x hx)
  · intro ht x hx
    by_contra hn
    exact ht (CardinalityCut.classify.mpr ⟨x,hx,hn⟩)
