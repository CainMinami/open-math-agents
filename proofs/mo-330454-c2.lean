import OMAStatements.S_mo_330454_c2

namespace OMA.S_mo_330454_c2

open World
variable {U : Type} [World U]

theorem bigSub {y f : U} (h : ∀ i, mem i omega → Sub (ev f i) y) : Sub (big f) y :=
  fun z hz => let ⟨i, hi, hz⟩ := (mem_big ..).1 hz; h i hi z hz

theorem generatedNull (h : Generated U) : NoProbability U := by
  intro x d p _ hp
  have hz : Generates x (fiber d p zero) := by
    refine ⟨(mem_fiber ..).2 hp.empty_null,
      fun z hz => (mem_fiber ..).2 (hp.point_null z hz), fun f hf => ?_⟩
    have hm i hi := ((mem_fiber ..).1 (hf i hi)).1
    have hu := hp.unions f hm
    refine (mem_fiber ..).2 ⟨hu, le_zero _ (hp.range_unit _ hu) ?_⟩
    rw [← sum_zero (comp p f) fun i hi => (ev_comp p f i hi).trans ((mem_fiber ..).1 (hf i hi)).2]
    exact hp.subadd f hm
  exact distinct (((mem_fiber ..).1 (h x _ hz)).2.symm.trans hp.normalized)

/- The hereditary core of a union-closed family. Intersecting the
whole sequence with a fixed subset avoids any appeal to choice. -/
structure IdealOn (y s : U) : Prop where
  subsets : ∀ a, mem a s → Sub a y
  down : ∀ {a b}, Sub a b → mem b s → mem a s
  gen : Generates y s
  proper : ¬ mem y s

theorem coreIdeal {x d : U} (hd : Generates x d) (hn : ¬ mem x (core x d)) :
    IdealOn x (core x d) := by
  have hc a : mem a (core x d) ↔ Sub a x ∧ ∀ b, Sub b a → mem b d := by
    simp only [mem_core, mem_power, Sub]
  have hs a (ha : mem a (core x d)) := ((hc a).1 ha).1
  have h0 b (h : ∀ t, ¬ mem t b) : mem b d :=
    (show empty = b from ext fun t => iff_of_false (mem_empty t) (h t)) ▸ hd.1
  refine ⟨hs, fun hab hb => (hc _).2 ⟨fun z hz => hs _ hb z (hab z hz),
      fun c h => ((hc _).1 hb).2 c fun z hz => hab z (h z hz)⟩,
    ⟨(hc _).2 ⟨fun z hz => (mem_empty z hz).elim,
        fun b hb => h0 b fun t ht => mem_empty t (hb t ht)⟩,
      fun z hz => (hc _).2 ⟨fun t ht => (mem_sing ..).1 ht ▸ hz, fun b hb => ?_⟩,
      fun f hf => (hc _).2 ⟨bigSub fun i hi => hs _ (hf i hi), fun b hb => ?_⟩⟩, hn⟩
  · by_cases h : mem z b
    · exact (show sing z = b from ext fun t => ⟨((mem_sing ..).1 · ▸ h), hb t⟩) ▸ hd.2.1 z hz
    · exact h0 b fun t ht => h ((mem_sing ..).1 (hb t ht) ▸ ht)
  · obtain ⟨g, hg⟩ := slice f b
    rw [show b = big g from ext fun z => by grind [Sub, mem_big, mem_inter]]
    exact hd.2.2 g fun i hi => hg i hi ▸ ((hc _).1 (hf i hi)).2 _ fun _ h => ((mem_inter ..).1 h).1

theorem uncounted {y s : U} (h : IdealOn y s) : ¬ Counted y := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg⟩ := singles f
  obtain ⟨k, hk⟩ := slice g y
  refine h.proper (h.down (fun z hz => ?_) (h.gen.2.2 k fun i hi => ?_))
  · obtain ⟨i, hi, he⟩ := hf z hz
    exact (mem_big ..).2 ⟨i, hi, by simp [hk i hi, hg i hi, he, mem_inter, mem_sing, hz]⟩
  · rw [hk i hi, hg i hi]
    by_cases hm : mem (ev f i) y
    · exact h.down (fun _ ht => ((mem_inter ..).1 ht).1) (h.gen.2.1 _ hm)
    · exact h.down (fun t ht => by grind [mem_inter, mem_sing]) h.gen.1

def twice (x : U) := join (copy false x) (copy true x)

theorem copySub (x : U) (b : Bool) : Sub (copy b x) (twice x) :=
  fun _ h => (mem_join ..).2 (by cases b <;> simp [h])

theorem lifted {x d : U} (hd : Generates x d) :
    Generates (twice x) (liftProj (twice x) d) := by
  have hl a b (h : Sub a (twice x)) (e : b = proj a) (k : mem b d) : mem a (liftProj (twice x) d) :=
    (mem_lift ..).2 ⟨(mem_power ..).2 h, e ▸ k⟩
  refine ⟨hl _ _ (fun z h => (mem_empty z h).elim) (ext fun _ => by simp [mem_proj, mem_empty]) hd.1,
    fun z hz => hl _ _ (fun _ h => (mem_sing ..).1 h ▸ hz)
      (ext fun _ => by simp [mem_proj, mem_sing, eq_comm]) (hd.2.1 (fst z) ?_), fun f hf => ?_⟩
  · obtain h | h := (mem_join ..).1 hz <;> obtain ⟨t, ht, rfl⟩ := (mem_copy ..).1 h <;> rwa [untag]
  · obtain ⟨g, hg⟩ := project f
    exact hl _ _ (bigSub fun i hi => (mem_power ..).1 ((mem_lift ..).1 (hf i hi)).1)
      (ext fun _ => by grind [mem_proj, mem_big])
      (hd.2.2 g fun i hi => hg i hi ▸ ((mem_lift ..).1 (hf i hi)).2)

/- On the small and co-small sets, use the indicator of the sets which are not small. -/
def dom (y s : U) := join s (flipSets y s)
def weight (y s : U) := indicator (dom y s) (diff (dom y s) s)

theorem memDom {y s a : U} : mem a (dom y s) ↔ mem a s ∨ Sub a y ∧ mem (diff y a) s := by
  simp only [dom, mem_join, mem_flip, mem_power, Sub]

theorem smallZero {y s a : U} (ha : mem a s) : ev (weight y s) a = zero :=
  ind_no _ _ _ (memDom.2 (.inl ha)) fun h => ((mem_diff ..).1 h).2 ha

theorem largeOne {y s a : U} (ha : mem a (dom y s)) (hn : ¬ mem a s) : ev (weight y s) a = one :=
  ind_yes _ _ _ ha ((mem_diff ..).2 ⟨ha, hn⟩)

theorem weightUnit {y s a : U} (ha : mem a (dom y s)) : mem (ev (weight y s) a) unit := by
  if hn : mem a s then exact smallZero hn ▸ zero_unit
  else exact largeOne ha hn ▸ one_unit

theorem idealProbability {y s : U} (h : IdealOn y s) :
    Probability y (dom y s) (weight y s) := by
  have full : mem y (dom y s) := memDom.2 (.inr ⟨fun _ h => h,
    h.down (fun _ h => by simp [mem_diff] at h) h.gen.1⟩)
  have domSub a (ha : mem a (dom y s)) : Sub a y := (memDom.1 ha).elim (h.subsets a) And.left
  have key f (hf : ∀ i, mem i omega → mem (ev f i) (dom y s)) :
      mem (big f) (dom y s) ∧ le (ev (weight y s) (big f)) (total (comp (weight y s) f)) ∧
      (DisjointSeq f → ev (weight y s) (big f) = total (comp (weight y s) f)) := by
    have hv i (hi : mem i omega) : mem (ev (comp (weight y s) f) i) unit :=
      ev_comp (weight y s) f i hi ▸ weightUnit (hf i hi)
    by_cases he : ∀ i, mem i omega → mem (ev f i) s
    · have hb := h.gen.2.2 f he
      rw [smallZero hb]
      exact ⟨memDom.2 (.inl hb), zero_le_sum _ hv, fun _ =>
        (sum_zero _ fun i hi => (ev_comp _ _ _ hi).trans (smallZero (he i hi))).symm⟩
    · push Not at he
      obtain ⟨i, hi, hn⟩ := he
      have ht : Sub (ev f i) (big f) := fun z hz => (mem_big ..).2 ⟨i, hi, hz⟩
      have hc := ((memDom.1 (hf i hi)).resolve_left hn).2
      have hb : mem (big f) (dom y s) := memDom.2 (.inr ⟨bigSub fun j hj => domSub _ (hf j hj),
        h.down (fun z hz => (mem_diff ..).2 (((mem_diff ..).1 hz).imp_right (mt (ht z)))) hc⟩)
      have h1 : ev (comp (weight y s) f) i = one :=
        (ev_comp _ _ _ hi).trans (largeOne (hf i hi) hn)
      rw [largeOne hb (hn <| h.down ht ·)]
      refine ⟨hb, term_one_le _ hv i hi h1, fun hd => (sum_single _ i hi h1 fun j hj hji => ?_).symm⟩
      exact (ev_comp _ _ _ hj).trans (smallZero (h.down (fun z hz => (mem_diff ..).2
        ⟨domSub _ (hf j hj) z hz, (hd i hi j hj hji z · hz)⟩) hc))
  refine ⟨domSub, full, fun a ha => ?_, fun f hf => (key f hf).1, fun _ => weightUnit,
    largeOne full h.proper, ⟨memDom.2 (.inl h.gen.1), smallZero h.gen.1⟩,
    fun z hz => ⟨memDom.2 (.inl (h.gen.2.1 z hz)), smallZero (h.gen.2.1 z hz)⟩,
    fun f hf => (key f hf).2.1, fun f hf => (key f hf).2.2⟩
  by_cases hn : mem a s
  · refine memDom.2 (.inr ⟨fun _ h => ((mem_diff ..).1 h).1, h.down (fun z hz => ?_) hn⟩)
    simp only [mem_diff] at hz
    tauto
  · exact memDom.2 (.inl ((memDom.1 ha).resolve_left hn).2)

theorem forcesGeneration (hp : ProposalTwo U) : Generated U := by
  intro x d hd
  by_contra hn
  have wide (b) a (hb : Sub (copy b x) a) : ¬ mem a (core (twice x) (liftProj (twice x) d)) :=
    fun h => hn <| (show proj (copy b x) = x from ext fun _ => by simp [mem_proj, mem_copy, untag]) ▸
      ((mem_lift ..).1 (((mem_core ..).1 h).2 _ ((mem_power ..).2 hb))).2
  have k := coreIdeal (lifted hd) (wide _ _ (copySub x false))
  obtain ⟨a, b, ha, hb, hal, hlb, he⟩ :=
    hp _ _ _ (uncounted k) (idealProbability k) _ (copySub x false)
  have has : mem a (core (twice x) (liftProj (twice x) d)) := by
    by_contra hna
    refine wide true _ (fun z hz => (mem_diff ..).2 ⟨copySub x true z hz, fun hza => ?_⟩)
      ((memDom.1 ha).resolve_left hna).2
    obtain ⟨v, _, hv⟩ := (mem_copy ..).1 (hal z hza)
    obtain ⟨w, _, hw⟩ := (mem_copy ..).1 hz
    exact tags v w (hv.trans hw.symm)
  exact distinct ((smallZero has).symm.trans (he.trans (largeOne hb (wide _ _ hlb))))

theorem memCountables {a x : U} : mem a (countables x) ↔ Sub a x ∧ Counted a := by
  simp only [mem_countables, mem_power, lists_spec, Sub, Counted]

/- Only here do we use countable choice, explicitly inside the model.
Choose one enumeration per set and flatten the resulting double sequence. -/
theorem countableUnions (hc : CountableChoice U) (x : U) :
    Generates x (countables x) := by
  refine ⟨memCountables.2 ⟨fun z h => (mem_empty z h).elim, x, fun z h => (mem_empty z h).elim⟩,
    fun z hz => memCountables.2 ⟨fun _ h => (mem_sing ..).1 h ▸ hz, ?_⟩, fun f hf => ?_⟩
  · obtain ⟨f, _, hf⟩ := binary z z
    obtain ⟨i, hi⟩ := inhabited_omega (U := U)
    exact ⟨f, fun _ h => ⟨i, hi, ((hf i hi).elim id id).trans ((mem_sing ..).1 h).symm⟩⟩
  · obtain ⟨k, hk⟩ := listSeq f
    obtain ⟨g, hg⟩ := hc k fun i hi => hk i hi ▸ ((mem_countables ..).1 (hf i hi)).2
    obtain ⟨r, hr⟩ := flatten g
    refine memCountables.2 ⟨bigSub fun i hi => (memCountables.1 (hf i hi)).1, r, fun z hz => ?_⟩
    obtain ⟨i, hi, hzi⟩ := (mem_big ..).1 hz
    obtain ⟨j, hj, hjz⟩ := lists_sound _ _ (hk i hi ▸ hg i hi) z hzi
    obtain ⟨n, hn, he⟩ := hr i hi j hj
    exact ⟨n, hn, he.trans hjz⟩

theorem cantor (hc : CountableChoice U) (h : Generated U) : False := by
  obtain ⟨f, hf⟩ := (memCountables.1 (h (power omega) _ (countableUnions hc _))).2
  obtain ⟨a, ha⟩ := diag f
  obtain ⟨i, hi, he⟩ := hf a ((mem_power ..).2 fun i h => ((ha i).1 h).1)
  have hd := ha i
  rw [he] at hd
  have hn : ¬ mem i a := fun h => (hd.1 h).2 h
  exact hn (hd.2 ⟨hi, hn⟩)

end OMA.S_mo_330454_c2

theorem OMA.solution : type_of% @OMA.S_mo_330454_c2.main := by
  intro U _
  exact ⟨⟨S_mo_330454_c2.forcesGeneration,
      fun h x d p hn hp => (S_mo_330454_c2.generatedNull h x d p hn hp).elim⟩,
    ⟨fun h => S_mo_330454_c2.generatedNull (S_mo_330454_c2.forcesGeneration h),
      fun h x d p hn hp => (h x d p hn hp).elim⟩,
    fun hc hp => S_mo_330454_c2.cantor hc (S_mo_330454_c2.forcesGeneration hp)⟩
