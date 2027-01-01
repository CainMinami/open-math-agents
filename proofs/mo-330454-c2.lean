import OMAStatements.S_mo_330454_c2

namespace OMA.S_mo_330454_c2

open World
variable {U : Type} [World U]

private theorem subRefl (a : U) : Sub a a := fun _ h => h

private theorem subTrans {a b c : U} (h : Sub a b) (k : Sub b c) : Sub a c :=
  fun x hx => k x (h x hx)

private theorem subDiff (a b : U) : Sub (diff a b) a :=
  fun _ hx => ((mem_diff ..).mp hx).1

private theorem doubleDiff {a y : U} (h : Sub a y) : diff y (diff y a) = a := by
  apply World.ext
  intro z
  rw [mem_diff, mem_diff]
  exact ⟨fun hz => Classical.byContradiction fun hn => hz.2 ⟨hz.1, hn⟩,
    fun hz => ⟨h z hz, fun hn => hn.2 hz⟩⟩

private theorem closedJoin {d a b : U} (h : Closed d) (ha : mem a d) (hb : mem b d) :
    mem (join a b) d := by
  obtain ⟨f, hf, ht⟩ := binary a b
  rw [← hf]
  apply h
  intro i hi
  rcases ht i hi with e | e
  · exact e.symm ▸ ha
  · exact e.symm ▸ hb

private theorem generatedNull (h : Generated U) : NoProbability U := by
  intro x d p _ hp
  have hz : Generates x (fiber d p zero) := by
    refine ⟨(mem_fiber ..).mpr hp.empty_null, fun z hzx =>
      (mem_fiber ..).mpr (hp.point_null z hzx), ?_⟩
    intro f hf
    have hm i hi := ((mem_fiber ..).mp (hf i hi)).1
    have hu := hp.unions f hm
    refine (mem_fiber ..).mpr ⟨hu, le_zero _ (hp.range_unit _ hu) ?_⟩
    have he : total (comp p f) = zero := by
      apply sum_zero
      intro i hi
      rw [ev_comp p f i hi]
      exact ((mem_fiber ..).mp (hf i hi)).2
    rw [← he]
    exact hp.subadd f hm
  exact distinct (((mem_fiber ..).mp (h x _ hz)).2.symm.trans hp.normalized)

/- The hereditary core of a union-closed family. Intersecting the
whole sequence with a fixed subset avoids any appeal to choice. -/
private structure IdealOn (y s : U) : Prop where
  subsets : ∀ a, mem a s → Sub a y
  down : ∀ {a b}, Sub a b → mem b s → mem a s
  gen : Generates y s
  proper : ¬ mem y s

private theorem subSingleton {a z : U} (h : Sub a (sing z)) :
    a = empty ∨ a = sing z := by
  by_cases hz : mem z a
  · right
    apply World.ext
    intro t
    exact ⟨h t, fun ht => ((mem_sing ..).mp ht).symm ▸ hz⟩
  · left
    apply World.ext
    intro t
    exact ⟨fun ht => False.elim (hz (((mem_sing ..).mp (h t ht)) ▸ ht)),
      fun ht => False.elim (mem_empty t ht)⟩

private theorem coreIdeal {x d : U} (hd : Generates x d) (hn : ¬ mem x d) :
    IdealOn x (core x d) := by
  have hs : ∀ a, mem a (core x d) → Sub a x :=
    fun _ ha => (mem_power ..).mp ((mem_core ..).mp ha).1
  refine ⟨hs, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b hab hb
    refine (mem_core ..).mpr ⟨(mem_power ..).mpr (subTrans hab (hs b hb)), ?_⟩
    intro c hc
    exact ((mem_core ..).mp hb).2 c ((mem_power ..).mpr (subTrans ((mem_power ..).mp hc) hab))
  · refine (mem_core ..).mpr ⟨(mem_power ..).mpr (fun z hz => (mem_empty z hz).elim), ?_⟩
    intro b hb
    have e : b = empty := by
      apply World.ext
      exact fun z => ⟨(mem_power ..).mp hb z, fun hz => (mem_empty z hz).elim⟩
    rw [e]
    exact hd.1
  · intro z hz
    refine (mem_core ..).mpr ⟨(mem_power ..).mpr (fun t ht =>
      ((mem_sing ..).mp ht).symm ▸ hz), ?_⟩
    intro b hb
    rcases subSingleton ((mem_power ..).mp hb) with e | e
    · rw [e]
      exact hd.1
    · rw [e]
      exact hd.2.1 z hz
  · intro f hf
    apply (mem_core ..).mpr
    constructor
    · apply (mem_power ..).mpr
      intro z hz
      obtain ⟨i, hi, hzi⟩ := (mem_big ..).mp hz
      exact hs _ (hf i hi) z hzi
    · intro b hb
      obtain ⟨g, hg⟩ := slice f b
      have he : b = big g := by
        apply World.ext
        intro z
        rw [mem_big]
        constructor
        · intro hz
          obtain ⟨i, hi, hzi⟩ := (mem_big ..).mp ((mem_power ..).mp hb z hz)
          exact ⟨i, hi, by rw [hg i hi, mem_inter]; exact ⟨hzi, hz⟩⟩
        · rintro ⟨i, hi, hzi⟩
          rw [hg i hi, mem_inter] at hzi
          exact hzi.2
      rw [he]
      apply hd.2.2
      intro i hi
      rw [hg i hi]
      exact ((mem_core ..).mp (hf i hi)).2 _ ((mem_power ..).mpr fun _ ht =>
        ((mem_inter ..).mp ht).1)
  · intro h
    exact hn (((mem_core ..).mp h).2 _ ((mem_power ..).mpr (subRefl x)))

private theorem uncounted {y s : U} (h : IdealOn y s) : ¬ Counted y := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg⟩ := singles f
  obtain ⟨k, hk⟩ := slice g y
  apply h.proper
  apply h.down (b := big k)
  · intro z hz
    obtain ⟨i, hi, he⟩ := hf z hz
    apply (mem_big ..).mpr
    refine ⟨i, hi, ?_⟩
    rw [hk i hi, hg i hi, he, mem_inter, mem_sing]
    exact ⟨rfl, hz⟩
  · apply h.gen.2.2
    intro i hi
    rw [hk i hi, hg i hi]
    rcases subSingleton (a := inter (sing (ev f i)) y) (z := ev f i)
      (fun _ ht => ((mem_inter ..).mp ht).1) with e | e
    · rw [e]
      exact h.gen.1
    · rw [e]
      apply h.gen.2.1
      have ht : mem (ev f i) (inter (sing (ev f i)) y) := by
        rw [e, mem_sing]
      exact ((mem_inter ..).mp ht).2

private def twice (x : U) := join (copy false x) (copy true x)

private theorem copySub (x : U) (b : Bool) : Sub (copy b x) (twice x) := by
  intro z hz
  apply (mem_join ..).mpr
  cases b
  · exact Or.inl hz
  · exact Or.inr hz

private theorem fstMem {x z : U} (hz : mem z (twice x)) : mem (fst z) x := by
  rcases (mem_join ..).mp hz with hl | hr
  · obtain ⟨t, ht, rfl⟩ := (mem_copy ..).mp hl
    rwa [untag]
  · obtain ⟨t, ht, rfl⟩ := (mem_copy ..).mp hr
    rwa [untag]

private theorem projMono {a b : U} (h : Sub a b) : Sub (proj a) (proj b) := by
  intro z hz
  obtain ⟨t, ht, he⟩ := (mem_proj ..).mp hz
  exact (mem_proj ..).mpr ⟨t, h t ht, he⟩

private theorem wide {x s a : U} (h : IdealOn x s) (b : Bool) (ha : Sub (copy b x) a) :
    ¬ mem a (liftProj (twice x) s) := by
  intro hh
  apply h.proper
  apply h.down _ ((mem_lift ..).mp hh).2
  intro z hz
  exact (mem_proj ..).mpr ⟨tag b z, ha _ ((mem_copy ..).mpr ⟨z, hz, rfl⟩), untag b z⟩

private theorem liftedIdeal {x s : U} (h : IdealOn x s) :
    IdealOn (twice x) (liftProj (twice x) s) := by
  have hs : ∀ a, mem a (liftProj (twice x) s) → Sub a (twice x) :=
    fun _ ha => (mem_power ..).mp ((mem_lift ..).mp ha).1
  refine ⟨hs, ?_, ⟨?_, ?_, ?_⟩, wide h false (copySub x false)⟩
  · intro a b hab hb
    exact (mem_lift ..).mpr ⟨(mem_power ..).mpr (subTrans hab (hs b hb)),
      h.down (projMono hab) ((mem_lift ..).mp hb).2⟩
  · refine (mem_lift ..).mpr ⟨(mem_power ..).mpr (fun t ht => (mem_empty t ht).elim),
      h.down ?_ h.gen.1⟩
    intro t ht
    obtain ⟨z, hz, _⟩ := (mem_proj ..).mp ht
    exact (mem_empty z hz).elim
  · intro z hz
    refine (mem_lift ..).mpr ⟨(mem_power ..).mpr (fun _ ht =>
      ((mem_sing ..).mp ht).symm ▸ hz), h.down ?_ (h.gen.2.1 (fst z) (fstMem hz))⟩
    intro t ht
    obtain ⟨w, hw, rfl⟩ := (mem_proj ..).mp ht
    rw [(mem_sing ..).mp hw, mem_sing]
  · intro f hf
    apply (mem_lift ..).mpr
    constructor
    · apply (mem_power ..).mpr
      intro z hz
      obtain ⟨i, hi, hzi⟩ := (mem_big ..).mp hz
      exact hs _ (hf i hi) z hzi
    · obtain ⟨g, hg⟩ := project f
      apply h.down (b := big g)
      · intro z hz
        obtain ⟨t, ht, he⟩ := (mem_proj ..).mp hz
        obtain ⟨i, hi, hti⟩ := (mem_big ..).mp ht
        exact (mem_big ..).mpr ⟨i, hi, by rw [hg i hi]; exact (mem_proj ..).mpr ⟨t, hti, he⟩⟩
      · apply h.gen.2.2
        intro i hi
        rw [hg i hi]
        exact ((mem_lift ..).mp (hf i hi)).2

/- On the small and co-small sets, use the indicator of co-smallness. -/
private def dom (y s : U) := join s (flipSets y s)
private def weight (y s : U) := indicator (dom y s) (flipSets y s)

private theorem smallMem {y s a : U} (ha : mem a s) : mem a (dom y s) :=
  (mem_join ..).mpr (Or.inl ha)

private theorem largeMem {y s a : U} (ha : Sub a y) (hc : mem (diff y a) s) :
    mem a (dom y s) :=
  (mem_join ..).mpr (Or.inr ((mem_flip ..).mpr ⟨(mem_power ..).mpr ha, hc⟩))

private theorem domSub {y s a : U} (h : IdealOn y s) (ha : mem a (dom y s)) : Sub a y := by
  rcases (mem_join ..).mp ha with hl | hr
  · exact h.subsets a hl
  · exact (mem_power ..).mp ((mem_flip ..).mp hr).1

private theorem coSmall {y s a : U} (ha : mem a (dom y s)) (hn : ¬ mem a s) :
    mem (diff y a) s :=
  ((mem_flip ..).mp (((mem_join ..).mp ha).resolve_left hn)).2

private theorem smallZero {y s a : U} (h : IdealOn y s) (ha : mem a s) :
    ev (weight y s) a = zero := by
  apply ind_no _ _ _ (smallMem ha)
  intro hc
  apply h.proper
  apply h.down _ (closedJoin h.gen.2.2 ha ((mem_flip ..).mp hc).2)
  intro z hz
  apply (mem_join ..).mpr
  by_cases hza : mem z a
  · exact Or.inl hza
  · exact Or.inr ((mem_diff ..).mpr ⟨hz, hza⟩)

private theorem largeOne {y s a : U} (ha : mem a (dom y s)) (hn : ¬ mem a s) :
    ev (weight y s) a = one :=
  ind_yes _ _ _ ha (((mem_join ..).mp ha).resolve_left hn)

private theorem weightUnit {y s a : U} (h : IdealOn y s) (ha : mem a (dom y s)) :
    mem (ev (weight y s) a) unit := by
  by_cases hn : mem a s
  · rw [smallZero h hn]
    exact zero_unit
  · rw [largeOne ha hn]
    exact one_unit

private theorem bigSub {y s f : U} (h : IdealOn y s)
    (hf : ∀ i, mem i omega → mem (ev f i) (dom y s)) : Sub (big f) y := by
  intro z hz
  obtain ⟨i, hi, hzi⟩ := (mem_big ..).mp hz
  exact domSub h (hf i hi) z hzi

private theorem bigLarge {y s f i : U} (h : IdealOn y s)
    (hf : ∀ j, mem j omega → mem (ev f j) (dom y s))
    (hi : mem i omega) (hn : ¬ mem (ev f i) s) :
    mem (big f) (dom y s) ∧ ¬ mem (big f) s := by
  have ht : Sub (ev f i) (big f) := fun z hz => (mem_big ..).mpr ⟨i, hi, hz⟩
  refine ⟨largeMem (bigSub h hf) (h.down ?_ (coSmall (hf i hi) hn)),
    fun hb => hn (h.down ht hb)⟩
  intro z hz
  rw [mem_diff] at hz ⊢
  exact ⟨hz.1, fun hzi => hz.2 (ht z hzi)⟩

private theorem smallAll {s f : U} (hn : ¬ ∃ i, mem i omega ∧ ¬ mem (ev f i) s) :
    ∀ i, mem i omega → mem (ev f i) s :=
  fun i hi => Classical.byContradiction fun h => hn ⟨i, hi, h⟩

private theorem idealProbability {y s : U} (h : IdealOn y s) :
    Probability y (dom y s) (weight y s) := by
  have full : mem y (dom y s) := by
    apply largeMem (subRefl y)
    apply h.down _ h.gen.1
    intro z hz
    rw [mem_diff] at hz
    exact (hz.2 hz.1).elim
  refine ⟨fun _ ha => domSub h ha, full, ?_, ?_, fun _ ha => weightUnit h ha,
    largeOne full h.proper, ⟨smallMem h.gen.1, smallZero h h.gen.1⟩,
    fun z hz => ⟨smallMem (h.gen.2.1 z hz), smallZero h (h.gen.2.1 z hz)⟩, ?_, ?_⟩
  · intro a ha
    by_cases hn : mem a s
    · apply largeMem (subDiff y a)
      rwa [doubleDiff (domSub h ha)]
    · exact smallMem (coSmall ha hn)
  · intro f hf
    by_cases he : ∃ i, mem i omega ∧ ¬ mem (ev f i) s
    · obtain ⟨i, hi, hn⟩ := he
      exact (bigLarge h hf hi hn).1
    · exact smallMem (h.gen.2.2 f (smallAll he))
  · intro f hf
    have hv : ∀ i, mem i omega → mem (ev (comp (weight y s) f) i) unit := by
      intro i hi
      rw [ev_comp _ _ _ hi]
      exact weightUnit h (hf i hi)
    by_cases he : ∃ i, mem i omega ∧ ¬ mem (ev f i) s
    · obtain ⟨i, hi, hn⟩ := he
      obtain ⟨hb, hnb⟩ := bigLarge h hf hi hn
      rw [largeOne hb hnb]
      apply term_one_le _ hv i hi
      rw [ev_comp _ _ _ hi]
      exact largeOne (hf i hi) hn
    · rw [smallZero h (h.gen.2.2 f (smallAll he))]
      exact zero_le_sum _ hv
  · intro f hf hd
    by_cases he : ∃ i, mem i omega ∧ ¬ mem (ev f i) s
    · obtain ⟨i, hi, hn⟩ := he
      obtain ⟨hb, hnb⟩ := bigLarge h hf hi hn
      rw [largeOne hb hnb]
      symm
      apply sum_single _ i hi
      · rw [ev_comp _ _ _ hi]
        exact largeOne (hf i hi) hn
      · intro j hj hji
        rw [ev_comp _ _ _ hj]
        apply smallZero h
        apply h.down _ (coSmall (hf i hi) hn)
        intro z hz
        exact (mem_diff ..).mpr ⟨domSub h (hf j hj) z hz,
          fun hzi => hd i hi j hj hji z hzi hz⟩
    · rw [smallZero h (h.gen.2.2 f (smallAll he))]
      symm
      apply sum_zero
      intro i hi
      rw [ev_comp _ _ _ hi]
      exact smallZero h (smallAll he i hi)

private theorem forcesGeneration (hp : ProposalTwo U) : Generated U := by
  intro x d hd
  by_contra hn
  have h := coreIdeal hd hn
  have k := liftedIdeal h
  obtain ⟨a, b, ha, hb, hal, hlb, he⟩ :=
    hp _ _ _ (uncounted k) (idealProbability k) _ (copySub x false)
  have has : mem a (liftProj (twice x) (core x d)) := by
    by_contra hna
    apply wide h true _ (coSmall ha hna)
    intro z hz
    refine (mem_diff ..).mpr ⟨copySub x true z hz, ?_⟩
    intro hza
    obtain ⟨v, _, hv⟩ := (mem_copy ..).mp (hal z hza)
    obtain ⟨w, _, hw⟩ := (mem_copy ..).mp hz
    exact tags v w (hv.trans hw.symm)
  rw [smallZero k has, largeOne hb (wide h false hlb)] at he
  exact distinct he

/- Only here do we use countable choice, explicitly inside the model.
Choose one enumeration per set and flatten the resulting double sequence. -/
private theorem countableUnions (hc : CountableChoice U) (x : U) :
    Generates x (countables x) := by
  refine ⟨?_, ?_, ?_⟩
  · apply (mem_countables ..).mpr
    exact ⟨(mem_power ..).mpr (fun z hz => (mem_empty z hz).elim),
      (lists_spec _).mpr ⟨x, fun z hz => (mem_empty z hz).elim⟩⟩
  · intro z hz
    apply (mem_countables ..).mpr
    refine ⟨(mem_power ..).mpr (fun _ ht => ((mem_sing ..).mp ht).symm ▸ hz),
      (lists_spec _).mpr ?_⟩
    obtain ⟨f, _, hf⟩ := binary z z
    obtain ⟨i, hi⟩ := inhabited_omega (U := U)
    exact ⟨f, fun _ ht => ⟨i, hi, (Or.elim (hf i hi) id id).trans ((mem_sing ..).mp ht).symm⟩⟩
  · intro f hf
    apply (mem_countables ..).mpr
    constructor
    · apply (mem_power ..).mpr
      intro z hz
      obtain ⟨i, hi, hzi⟩ := (mem_big ..).mp hz
      exact (mem_power ..).mp ((mem_countables ..).mp (hf i hi)).1 z hzi
    · obtain ⟨k, hk⟩ := listSeq f
      have hne : ∀ i, mem i omega → ∃ t, mem t (ev k i) := by
        intro i hi
        rw [hk i hi]
        exact ((mem_countables ..).mp (hf i hi)).2
      obtain ⟨g, hg⟩ := hc k hne
      obtain ⟨r, hr⟩ := flatten g
      apply (lists_spec _).mpr
      refine ⟨r, ?_⟩
      intro z hz
      obtain ⟨i, hi, hzi⟩ := (mem_big ..).mp hz
      have he := hg i hi
      rw [hk i hi] at he
      obtain ⟨j, hj, hjz⟩ := lists_sound _ _ he z hzi
      obtain ⟨n, hn, heq⟩ := hr i hi j hj
      exact ⟨n, hn, heq.trans hjz⟩

private theorem cantor (hc : CountableChoice U) (h : Generated U) : False := by
  have hm := h (power omega) _ (countableUnions hc _)
  obtain ⟨f, hf⟩ := (lists_spec _).mp ((mem_countables ..).mp hm).2
  obtain ⟨a, ha⟩ := diag f
  have hs : mem a (power omega) := (mem_power ..).mpr fun i hi => ((ha i).mp hi).1
  obtain ⟨i, hi, he⟩ := hf a hs
  have hd := ha i
  rw [he] at hd
  have hn : ¬ mem i a := fun ht => ((hd.mp ht).2 ht)
  exact hn (hd.mpr ⟨hi, hn⟩)

end OMA.S_mo_330454_c2

open OMA.S_mo_330454_c2

theorem OMA.solution : type_of% @OMA.S_mo_330454_c2.main := by
  intro U inst
  have vacuous : NoProbability U → ProposalTwo U :=
    fun h x d p hn hp => (h x d p hn hp).elim
  exact ⟨⟨forcesGeneration, fun h => vacuous (generatedNull h)⟩,
    ⟨fun h => generatedNull (forcesGeneration h), vacuous⟩,
    fun hc hp => cantor hc (forcesGeneration hp)⟩
