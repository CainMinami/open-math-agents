import OMAReductions.R_mo_444014_c2_R1

-- Credit: @PythonProgrammer77
-- MO 444014, https://mathoverflow.net/questions/444014
-- The oriented link relation is from @qadmium's corrected statement.
namespace OMA.P_mo_444014_c2_R1_H1

open OMA.S_mo_444014_c2 Set Filter Topology

/- To compare two isotopies H and G starting at the same drawing, use
G(t) after the inverse of H(t). The subtlety is that each orientation
test supplies only one small subinterval of each edge. We first build
an increasing local coordinate on the target trace even at vertices.
The sign in this coordinate is locally constant along an open source
edge, so the given witness fixes it everywhere. We can then restrict
both maps to the same sufficiently small piece of a source edge. -/

variable {D E F : Drawing} {e f : Edge} {s t : ℝ} {x : Space} {g : ℝ → Space}

lemma atZero (e : Edge) : along e 0 = e.1 := by simp [along]

lemma atOne (e : Edge) : along e 1 = e.2 := by simp [along]

lemma contEdge (e : Edge) : Continuous (along e) := by
  unfold along
  fun_prop

lemma injEdge (hD : Diagram D) (he : e ∈ D) : Function.Injective (along e) := by
  have hn : e.2 - e.1 ≠ 0 := sub_ne_zero.mpr fun h =>
    (hD.2.2.2.2.2.2.1 e he).1 (congrArg Prod.fst h.symm)
  have heq (t : ℝ) : along e t = e.1 + t • (e.2 - e.1) := by
    rw [along, sub_smul, one_smul, smul_sub]
    abel
  intro a b hab
  rw [heq, heq, add_right_inj] at hab
  exact smul_left_injective ℝ hn hab

-- At a transverse projected crossing, the pair of parameters is unique.
lemma crossUnique (h : turn e f ≠ 0) {a b c d : ℝ}
    (h₁ : (along e a).1 = (along f b).1) (h₂ : (along e c).1 = (along f d).1) :
    a = c ∧ b = d := by
  have p := congrArg Prod.fst h₁
  have q := congrArg Prod.snd h₁
  have r := congrArg Prod.fst h₂
  have u := congrArg Prod.snd h₂
  simp [along] at p q r u
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a-c) * turn e f = 0 from ?_)).resolve_right h
    simp [turn, -mul_eq_zero]
    linear_combination (f.2.1.2 - f.1.1.2) * p - (f.2.1.1 - f.1.1.1) * q -
      (f.2.1.2 - f.1.1.2) * r + (f.2.1.1 - f.1.1.1) * u
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (b-d) * turn e f = 0 from ?_)).resolve_right h
    simp [turn, -mul_eq_zero]
    linear_combination (e.2.1.2 - e.1.1.2) * p - (e.2.1.1 - e.1.1.1) * q -
      (e.2.1.2 - e.1.1.2) * r + (e.2.1.1 - e.1.1.1) * u

lemma noMeet (h : turn e f ≠ 0) (hb : below e f)
    (heq : along e s = along f t) : False := by
  obtain ⟨a, _, b, _, hp, hl⟩ := hb
  obtain ⟨rfl, rfl⟩ := crossUnique h hp (congrArg Prod.fst heq)
  rw [heq] at hl
  exact (lt_irrefl _) hl

lemma interiorUnique (hD : Diagram D) (he : e ∈ D) (hf : f ∈ D)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : along e s = along f t) : e = f := by
  have hi : interior e (along f t).1 := ⟨s, hs, congrArg Prod.fst h⟩
  have hnv := (hD.2.2.2.2.2.2.1 e he).2
  rcases ht.1.eq_or_lt with h₀ | h₀
  · rw [← h₀, atZero] at hi
    exact (hnv f hf hi).elim
  rcases ht.2.eq_or_lt with h₁ | h₁
  · rw [h₁, atOne] at hi
    have hg0 : f.2 ∈ Prod.fst '' D := by rw [hD.2.2.1]; exact mem_image_of_mem Prod.snd hf
    obtain ⟨g, hg, hgf⟩ := hg0
    rw [← hgf] at hi
    exact (hnv g hg hi).elim
  by_contra hne
  obtain ⟨hn, hb, _⟩ := hD.2.2.2.2.2.2.2 e he f hf hne _ hi ⟨t, ⟨h₀, h₁⟩, rfl⟩
  rcases hb with h₁ | h₂
  · exact noMeet hn h₁ h
  · have hrev : turn f e = -turn e f := by simp [turn]; ring
    exact noMeet (by rw [hrev]; exact neg_ne_zero.mpr hn) h₂ h.symm

lemma commonEdge (hD : Diagram D) (he : e ∈ D) (hf : f ∈ D)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (heq : along e s = along f t) (hs' : s < 1) (ht' : t < 1) : e = f := by
  rcases hs.1.eq_or_lt with h₀|h₀
  · rcases ht.1.eq_or_lt with h₁|h₁
    · rw [← h₀, ← h₁, atZero, atZero] at heq
      exact hD.2.2.2.1 he hf heq
    · exact (interiorUnique hD hf he ⟨h₁, ht'⟩ hs heq.symm).symm
  · exact interiorUnique hD he hf ⟨h₀, hs'⟩ ht heq

lemma commonIn (hD : Diagram D) (he : e ∈ D) (hf : f ∈ D)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (heq : along e s = along f t) (hs' : 0 < s) (ht' : 0 < t) : e = f := by
  rcases hs.2.eq_or_lt with h₀|h₀
  · rcases ht.2.eq_or_lt with h₁|h₁
    · rw [h₀, h₁, atOne, atOne] at heq
      exact hD.2.2.2.2.1 he hf heq
    · exact (interiorUnique hD hf he ⟨ht', h₁⟩ hs heq.symm).symm
  · exact interiorUnique hD he hf ⟨hs', h₀⟩ ht heq


-- On a neighborhood of x each point of the trace is on an edge through
-- x. Any point other than x in this neighborhood is interior to its edge.
lemma nearPoint (hD : Diagram D) (x : Space) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      ∀ e ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, along e t ∈ U →
        x ∈ along e '' Icc (0 : ℝ) 1 ∧ (along e t = x ∨ t ∈ Ioo (0 : ℝ) 1) := by
  let A := {e ∈ D | x ∉ along e '' Icc (0 : ℝ) 1}
  let K := ⋃ e ∈ A, along e '' Icc (0 : ℝ) 1
  let L := (Prod.fst '' D ∪ Prod.snd '' D) \ {x}
  have hK : IsClosed K := (hD.1.subset (show A ⊆ D from fun _ he => he.1)).isClosed_biUnion
    (fun e _ => (isCompact_Icc.image (contEdge e)).isClosed)
  have hL : IsClosed L := (((hD.1.image Prod.fst).union
    (hD.1.image Prod.snd)).sdiff (t := {x})).isClosed
  refine ⟨(K ∪ L)ᶜ, (hK.union hL).isOpen_compl, ?_, ?_⟩
  · rintro (hx|hx)
    · obtain ⟨e, he, he'⟩ := mem_iUnion₂.mp hx
      exact he.2 he'
    · exact hx.2 rfl
  intro e he t ht hu
  constructor
  · by_contra h
    exact hu (Or.inl (mem_iUnion₂.mpr ⟨e, ⟨he, h⟩, t, ht, rfl⟩))
  by_cases heq : along e t = x
  · exact Or.inl heq
  right
  constructor
  · refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    exact hu (Or.inr ⟨Or.inl ⟨e, he, (atZero e).symm⟩, heq⟩)
  · refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    exact hu (Or.inr ⟨Or.inr ⟨e, he, (atOne e).symm⟩, heq⟩)

-- Subtract the parameter of x on each incident edge. Closed sets in
-- this coordinate pull back to finite unions of compact edge pieces.
lemma makeCoord (hD : Diagram D) (U : Set Space) (r : Edge → ℝ)
    (h : ∀ e ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, along e t ∈ U →
      ∀ f ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, along e t = along f s → t - r e = s - r f) :
    ∃ q : Space → ℝ, ContinuousOn q (traceOf D ∩ U) ∧
      ∀ e ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, along e t ∈ U → q (along e t) = t - r e := by
  classical
  have aux : ∀ y : Space, ∃ u : ℝ, y ∈ U →
      ∀ e ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, along e t = y → u = t - r e := by
    intro y
    by_cases hy : y ∈ traceOf D
    · obtain ⟨e, he, t, ht, rfl⟩ := hy
      exact ⟨t - r e, fun hu f hf s hs heq => h e he t ht hu f hf s hs heq.symm⟩
    · exact ⟨0, fun _ e he t ht heq => (hy ⟨e, he, t, ht, heq⟩).elim⟩
  choose q hq using aux
  refine ⟨q, continuousOn_iff_isClosed.mpr ?_, fun e he t ht hu => hq _ hu e he t ht rfl⟩
  intro S hS
  let K := fun e : Edge => Icc (0 : ℝ) 1 ∩ (fun t => t - r e) ⁻¹' S
  refine ⟨⋃ e ∈ D, along e '' K e, hD.1.isClosed_biUnion ?_, ?_⟩
  · intro e _
    have hk : IsCompact (K e) :=
      isCompact_Icc.inter_right (hS.preimage (continuous_id.sub continuous_const))
    exact (hk.image (contEdge e)).isClosed
  ext y
  constructor
  · rintro ⟨hy, htr, hu⟩
    refine ⟨?_, htr, hu⟩
    obtain ⟨e, he, t, ht, rfl⟩ := htr
    exact mem_iUnion₂.mpr ⟨e, he, t, ⟨ht, show t - r e ∈ S by rw [← hq _ hu e he t ht rfl]; exact hy⟩, rfl⟩
  · rintro ⟨hy, htr, hu⟩
    refine ⟨?_, htr, hu⟩
    obtain ⟨e, he, t, ht, rfl⟩ := mem_iUnion₂.mp hy
    show q (along e t) ∈ S
    rw [hq _ hu e he t ht.1 rfl]
    exact ht.2

lemma localCoord (hD : Diagram D) (x : Space) :
    ∃ (U : Set Space) (q : Space → ℝ), IsOpen U ∧ x ∈ U ∧
      ContinuousOn q (traceOf D ∩ U) ∧ InjOn q (traceOf D ∩ U) ∧
      ∀ e ∈ D, ∃ c : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, along e t ∈ U →
        q (along e t) = t - c := by
  classical
  obtain ⟨U, ho, hx, hu⟩ := nearPoint hD x
  have aux (e : Edge) : ∃ a : ℝ, x ∈ along e '' Icc (0 : ℝ) 1 →
      a ∈ Icc (0 : ℝ) 1 ∧ along e a = x := by
    by_cases he : x ∈ along e '' Icc (0 : ℝ) 1
    · obtain ⟨t, ht, heq⟩ := he
      exact ⟨t, fun _ => ⟨ht, heq⟩⟩
    · exact ⟨0, fun h => (he h).elim⟩
  choose r hr using aux
  have hv (e) (he : e ∈ D) (t) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : along e t ∈ U) :=
    hr e (hu e he t ht ht').1
  have hc : ∀ e ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, along e t ∈ U →
      ∀ f ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, along e t = along f s → t - r e = s - r f := by
    intro e he t ht ht' f hf s hs heq
    rcases (hu e he t ht ht').2 with h|h
    · have ht₀ := injEdge hD he (h.trans (hv e he t ht ht').2.symm)
      have hs₀ := injEdge hD hf (heq.symm.trans
        (h.trans (hv f hf s hs (heq ▸ ht')).2.symm))
      rw [ht₀, hs₀, sub_self, sub_self]
    · obtain rfl := interiorUnique hD he hf h hs heq
      rw [injEdge hD he heq]
  obtain ⟨q, hq, hqe⟩ := makeCoord hD U r hc
  refine ⟨U, q, ho, hx, hq, ?_, fun e he => ⟨r e, hqe e he⟩⟩
  rintro _ ⟨⟨e, he, t, ht, rfl⟩, ht'⟩ _ ⟨⟨f, hf, s, hs, rfl⟩, hs'⟩ heq
  rw [hqe e he t ht ht', hqe f hf s hs hs'] at heq
  obtain ⟨her, hrx⟩ := hv e he t ht ht'
  obtain ⟨hfr, hsx⟩ := hv f hf s hs hs'
  rcases lt_trichotomy t (r e) with hl|hl|hl
  · have h := commonIn hD he hf her hfr (hrx.trans hsx.symm)
      (ht.1.trans_lt hl) (hs.1.trans_lt (by linarith))
    subst f
    rw [sub_left_inj.mp heq]
  · have hs₀ : s = r f := by linarith
    rw [hl, hs₀, hrx, hsx]
  · have h := commonEdge hD he hf her hfr (hrx.trans hsx.symm)
      (hl.trans_le ht.2) ((show r f < s by linarith).trans_le hs.2)
    subst f
    rw [sub_left_inj.mp heq]

-- A direction test compares two times in a small open interval
-- whenever their images lie on the same edge.
def direction (D : Drawing) (g : ℝ → Space) (r : ℝ → ℝ → Prop) : Set ℝ :=
  {t | ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ V ⊆ Ioo (0 : ℝ) 1 ∧
    ∀ u ∈ V, ∀ v ∈ V, u < v → ∀ e ∈ D,
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        g u = along e a → g v = along e b → r a b}


lemma directionOpen (D : Drawing) (g : ℝ → Space) (r : ℝ → ℝ → Prop) :
    IsOpen (direction D g r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨V, ho, ht, hv, he⟩
  exact mem_of_superset (ho.mem_nhds ht) fun y hy => ⟨V, ho, hy, hv, he⟩

lemma directionDisjoint (hD : Diagram D) (hg : MapsTo g (Ioo (0 : ℝ) 1) (traceOf D)) :
    Disjoint (direction D g (· < ·)) (direction D g (· > ·)) := by
  classical
  apply Set.disjoint_left.mpr
  rintro t ⟨V, hV, ht, hv, h₁⟩ ⟨W, hW, ht', _, h₂⟩
  obtain ⟨l, r, ⟨hl, hr⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hV.inter hW).mem_nhds (show t ∈ V ∩ W from ⟨ht, ht'⟩))
  have aux : ∀ u : ℝ, u ∈ Ioo l r →
      ∃ e ∈ D, ∃ a ∈ Icc (0 : ℝ) 1, along e a = g u :=
    fun u hu => hg (hv (h hu).1)
  choose! e he a ha heq using aux
  obtain ⟨u, hu, v, hv', hne, huv⟩ :=
    (Ioo_infinite (hl.trans hr)).exists_ne_map_eq_of_mapsTo
      (show MapsTo e (Ioo l r) D from fun _ hi => he _ hi) hD.1
  have bad (i j : ℝ) (hi : i ∈ Ioo l r) (hj : j ∈ Ioo l r)
      (hij : i < j) (hee : e i = e j) : False := by
    have hj' : g j = along (e i) (a j) := by rw [hee, heq j hj]
    exact (h₁ i (h hi).1 j (h hj).1 hij _ (he i hi) _ (ha i hi) _
      (ha j hj) (heq i hi).symm hj').not_ge
      (h₂ i (h hi).2 j (h hj).2 hij _ (he i hi) _ (ha i hi) _
        (ha j hj) (heq i hi).symm hj').le
  rcases hne.lt_or_gt with hh|hh
  · exact bad u v hu hv' hh huv
  · exact bad v u hv' hu hh huv.symm

lemma directionCover (hD : Diagram D) (hg : MapsTo g (Ioo (0 : ℝ) 1) (traceOf D))
    (hgc : Continuous g) (hgi : Function.Injective g) :
    Ioo (0 : ℝ) 1 ⊆ direction D g (· < ·) ∪ direction D g (· > ·) := by
  intro t ht
  obtain ⟨U, q, ho, hx, hc, hi, he⟩ := localCoord hD (g t)
  obtain ⟨l, r, ht', h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_Ioo.inter (ho.preimage hgc)).mem_nhds
      (show t ∈ Ioo (0 : ℝ) 1 ∩ g ⁻¹' U from ⟨ht, hx⟩))
  have hv : Ioo l r ⊆ Ioo (0 : ℝ) 1 := fun _ hy => (h hy).1
  have hm : MapsTo g (Ioo l r) (traceOf D ∩ U) := fun _ hy => ⟨hg (hv hy), (h hy).2⟩
  have hq : ContinuousOn (q ∘ g) (Ioo l r) := hc.comp hgc.continuousOn hm
  have hinj : InjOn (q ∘ g) (Ioo l r) := hi.comp hgi.injOn hm
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (ht'.1.trans ht'.2) hq hinj with hp|hn
  · refine Or.inl ⟨Ioo l r, isOpen_Ioo, ht', hv, ?_⟩
    intro u hu v hv' huv e he' a ha b hb h₁ h₂
    obtain ⟨c, hce⟩ := he e he'
    have hh : q (g u) < q (g v) := hp hu hv' huv
    rw [h₁, h₂, hce a ha (h₁ ▸ (hm hu).2), hce b hb (h₂ ▸ (hm hv').2)] at hh
    linarith only [hh]
  · refine Or.inr ⟨Ioo l r, isOpen_Ioo, ht', hv, ?_⟩
    intro u hu v hv' huv e he' a ha b hb h₁ h₂
    obtain ⟨c, hce⟩ := he e he'
    have hh : q (g v) < q (g u) := hn hu hv' huv
    rw [h₁, h₂, hce a ha (h₁ ▸ (hm hu).2), hce b hb (h₂ ▸ (hm hv').2)] at hh
    linarith only [hh]

def Witness (D : Drawing) (g : ℝ → Space) : Prop :=
  ∃ f ∈ D, ∃ a b c d : ℝ,
    0 < a ∧ a < b ∧ b < 1 ∧ 0 < c ∧ c < d ∧ d < 1 ∧
    g a = along f c ∧ g b = along f d ∧
    ∀ t ∈ Icc a b, ∃ s ∈ Icc c d, g t = along f s

-- The orientation witness rules out a decreasing chart at its first
-- point. Connectedness then rules it out on the entire open edge.
lemma witnessDirection (hD : Diagram D) (hg : MapsTo g (Ioo (0 : ℝ) 1) (traceOf D))
    (hgc : Continuous g) (hgi : Function.Injective g) (hw : Witness D g) :
    Ioo (0 : ℝ) 1 ⊆ direction D g (· < ·) := by
  have hc := directionCover hD hg hgc hgi
  refine isPreconnected_Ioo.subset_left_of_subset_union (directionOpen _ _ _)
    (directionOpen _ _ _) (directionDisjoint hD hg) hc ?_
  obtain ⟨f, hf, a, b, c, d, ha, hab, hb, hc', hcd, hd, heq, _, hw'⟩ := hw
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  refine ⟨a, ha', ?_⟩
  rcases hc ha' with hp|⟨V, ho, hv, _, hn⟩
  · exact hp
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hv)
  obtain ⟨v, hav, hvb⟩ := exists_between (lt_min hab hlr.2)
  obtain ⟨s, hs, he⟩ := hw' v ⟨hav.le, (lt_min_iff.mp hvb).1.le⟩
  have hh : s < c := hn a hv v (hsub ⟨hlr.1.trans hav, (lt_min_iff.mp hvb).2⟩) hav f hf c
    ⟨hc'.le, (hcd.trans hd).le⟩ s ⟨hc'.le.trans hs.1, hs.2.trans hd.le⟩ heq he
  exact (hh.not_ge hs.1).elim


-- Choose an interior point away from the finite vertex set. Around
-- that point the edge parameter stays in any prescribed neighborhood.
lemma spot (hD : Diagram D) (hg : MapsTo g (Ioo (0 : ℝ) 1) (traceOf D))
    (hgc : Continuous g) (hgi : Function.Injective g)
    {V : Set ℝ} (ho : IsOpen V) (hne : V.Nonempty) (hv : V ⊆ Ioo (0 : ℝ) 1) :
    ∃ t ∈ V, ∃ e ∈ D, ∃ a ∈ Ioo (0 : ℝ) 1, g t = along e a ∧
      ∀ W : Set ℝ, IsOpen W → a ∈ W → ∃ N : Set ℝ, IsOpen N ∧ t ∈ N ∧ N ⊆ V ∧
        ∀ u ∈ N, ∃ b ∈ W, g u = along e b := by
  classical
  obtain ⟨v, hvt⟩ := hne
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hvt)
  have hi : (g '' Ioo l r).Infinite :=
    (Ioo_infinite (hlr.1.trans hlr.2)).image hgi.injOn
  have hf := (hD.1.image Prod.fst).union (hD.1.image Prod.snd)
  have hns : ¬ g '' Ioo l r ⊆ Prod.fst '' D ∪ Prod.snd '' D :=
    fun h => hi (hf.subset h)
  obtain ⟨_, ⟨t, ht, rfl⟩, hn⟩ := Set.not_subset.mp hns
  have ht' := hsub ht
  obtain ⟨e, he, a, ha, heq⟩ := hg (hv ht')
  have ha' : a ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · refine lt_of_le_of_ne ha.1 ?_
      rintro rfl
      exact hn (Or.inl ⟨e, he, (atZero e).symm.trans heq⟩)
    · refine lt_of_le_of_ne ha.2 ?_
      rintro rfl
      exact hn (Or.inr ⟨e, he, (atOne e).symm.trans heq⟩)
  refine ⟨t, ht', e, he, a, ha', heq.symm, ?_⟩
  intro W hw haw
  let K := ⋃ f ∈ D \ {e}, along f '' Icc (0 : ℝ) 1
  let L := along e '' (Icc (0 : ℝ) 1 ∩ Wᶜ)
  have hk : IsClosed K := (hD.1.sdiff (t := {e})).isClosed_biUnion
    fun f _ => (isCompact_Icc.image (contEdge f)).isClosed
  have hl : IsClosed L :=
    ((isCompact_Icc.inter_right hw.isClosed_compl).image (contEdge e)).isClosed
  refine ⟨V ∩ g ⁻¹' (K ∪ L)ᶜ, ho.inter ((hk.union hl).isOpen_compl.preimage hgc),
    ⟨ht', ?_⟩, inter_subset_left, ?_⟩
  · rintro (h|⟨b, hb, hb'⟩)
    · obtain ⟨f, hf', b, hb, hb'⟩ := mem_iUnion₂.mp h
      exact hf'.2 (interiorUnique hD he hf'.1 ha' hb (heq.trans hb'.symm)).symm
    · exact hb.2 (injEdge hD he (heq.trans hb'.symm) ▸ haw)
  rintro u ⟨hu, hu'⟩
  obtain ⟨f, hf', b, hb, he'⟩ := hg (hv hu)
  by_cases hfe : f = e
  · subst f
    refine ⟨b, ?_, he'.symm⟩
    by_contra h
    exact hu' (Or.inr ⟨b, ⟨hb, h⟩, he'⟩)
  · exact (hu' (Or.inl (mem_iUnion₂.mpr ⟨f, ⟨hf', hfe⟩, b, hb, he'⟩))).elim

-- A single positive chart suffices to construct an orientation witness.
lemma getWitness (hD : Diagram D) (hg : MapsTo g (Ioo (0 : ℝ) 1) (traceOf D))
    (hgc : Continuous g) (hgi : Function.Injective g)
    (hp : (direction D g (· < ·)).Nonempty) : Witness D g := by
  obtain ⟨t, V, ho, ht, hv, hpos⟩ := hp
  obtain ⟨u, _, e, he, a, ha, _, hn⟩ := spot hD hg hgc hgi ho ⟨t, ht⟩ hv
  obtain ⟨N, hN, hu, hsub, hw⟩ := hn (Ioo 0 1) isOpen_Ioo ha
  obtain ⟨l, r, hlr, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hN.mem_nhds hu)
  obtain ⟨v, huv, hvr⟩ := exists_between hlr.2
  have hv' : v ∈ N := h ⟨hlr.1.trans huv, hvr⟩
  obtain ⟨c, hc, hec⟩ := hw u hu
  obtain ⟨d, hd, hed⟩ := hw v hv'
  have hcd := hpos u (hsub hu) v (hsub hv') huv e he c
    (Ioo_subset_Icc_self hc) d (Ioo_subset_Icc_self hd) hec hed
  refine ⟨e, he, u, v, c, d, (hv (hsub hu)).1, huv, (hv (hsub hv')).2, hc.1,
    hcd, hd.2, hec, hed, ?_⟩
  intro z hz
  rcases hz.1.eq_or_lt with h₀|h₀
  · exact ⟨c, ⟨le_rfl, hcd.le⟩, h₀ ▸ hec⟩
  rcases hz.2.eq_or_lt with h₁|h₁
  · exact ⟨d, ⟨hcd.le, le_rfl⟩, h₁.symm ▸ hed⟩
  have hz' : z ∈ N := h ⟨hlr.1.trans h₀, h₁.trans hvr⟩
  obtain ⟨s, hs, he'⟩ := hw z hz'
  refine ⟨s, ⟨?_, ?_⟩, he'⟩
  · exact (hpos u (hsub hu) z (hsub hz') h₀ e he c (Ioo_subset_Icc_self hc)
      s (Ioo_subset_Icc_self hs) hec he').le
  · exact (hpos z (hsub hz') v (hsub hv') h₁ e he s (Ioo_subset_Icc_self hs)
      d (Ioo_subset_Icc_self hd) he' hed).le

-- Both ambient maps start from the same drawing. Pull a short piece of
-- an E-edge back to a D-edge, then compare both maps on that D-edge.
lemma transfer (hD : Diagram D) (hE : Diagram E) (hF : Diagram F)
    (H G : Space ≃ₜ Space)
    (hH : H '' traceOf D = traceOf E) (hG : G '' traceOf D = traceOf F)
    (h₁ : ∀ e ∈ D, Witness E (H ∘ along e))
    (h₂ : ∀ e ∈ D, Witness F (G ∘ along e))
    (f : Edge) (hf : f ∈ E) : Witness F (G ∘ H.symm ∘ along f) := by
  have hback : MapsTo (H.symm ∘ along f) (Ioo (0 : ℝ) 1) (traceOf D) := by
    intro t ht
    have ht' : along f t ∈ H '' traceOf D := by
      rw [hH]
      exact ⟨f, hf, t, Ioo_subset_Icc_self ht, rfl⟩
    obtain ⟨x, hx, heq⟩ := ht'
    change H.symm (along f t) ∈ traceOf D
    rw [← heq, H.symm_apply_apply]
    exact hx
  have hc := H.symm.continuous.comp (contEdge f)
  have hi := H.symm.injective.comp (injEdge hE hf)
  have hm : MapsTo (G ∘ H.symm ∘ along f) (Ioo (0 : ℝ) 1) (traceOf F) := by
    rw [← hG]
    exact fun t ht => mem_image_of_mem G (hback ht)
  apply getWitness hF hm (G.continuous.comp hc) (G.injective.comp hi)
  obtain ⟨t, ht, e, he, a, ha, _, hn⟩ := spot hD hback hc hi isOpen_Ioo
    (nonempty_Ioo.mpr zero_lt_one) (Subset.refl _)
  have hh : MapsTo (H ∘ along e) (Ioo (0 : ℝ) 1) (traceOf E) := by
    rw [← hH]
    exact fun u hu => mem_image_of_mem H ⟨e, he, u, Ioo_subset_Icc_self hu, rfl⟩
  have hg : MapsTo (G ∘ along e) (Ioo (0 : ℝ) 1) (traceOf F) := by
    rw [← hG]
    exact fun u hu => mem_image_of_mem G ⟨e, he, u, Ioo_subset_Icc_self hu, rfl⟩
  obtain ⟨V, ho, hv, _, hp⟩ := witnessDirection hE hh (H.continuous.comp (contEdge e))
    (H.injective.comp (injEdge hD he)) (h₁ e he) ha
  obtain ⟨W, ho', hw, _, hp'⟩ := witnessDirection hF hg (G.continuous.comp (contEdge e))
    (G.injective.comp (injEdge hD he)) (h₂ e he) ha
  obtain ⟨N, hN, ht', hsub, hpiece⟩ := hn (V ∩ W) (ho.inter ho') ⟨hv, hw⟩
  refine ⟨t, N, hN, ht', hsub, ?_⟩
  intro u hu v hv' huv k hk b hb c hc' hu' hv''
  obtain ⟨p, hpv, hep⟩ := hpiece u hu
  obtain ⟨q, hqv, heq⟩ := hpiece v hv'
  have hu₀ : H (along e p) = along f u := by
    rw [← hep, Function.comp_apply, H.apply_symm_apply]
  have hv₀ : H (along e q) = along f v := by
    rw [← heq, Function.comp_apply, H.apply_symm_apply]
  have hpq : p < q := by
    rcases lt_trichotomy p q with hl|hl|hl
    · exact hl
    · subst q
      exact (huv.ne (injEdge hE hf (hu₀.symm.trans hv₀))).elim
    · have hlt := hp q hqv.1 p hpv.1 hl f hf v (Ioo_subset_Icc_self (hsub hv'))
        u (Ioo_subset_Icc_self (hsub hu)) hv₀ hu₀
      exact (hlt.not_ge huv.le).elim
  refine hp' p hpv.2 q hqv.2 hpq k hk b hb c hc' ?_ ?_
  · exact (congrArg G hep.symm).trans hu'
  · exact (congrArg G heq.symm).trans hv''

lemma commonSource (hD : Diagram D) (hE : Diagram E) (hF : Diagram F)
    (h : SameLink D E) (h' : SameLink D F) : SameLink E F := by
  obtain ⟨H, h₀, hc, hci, hH, h₁⟩ := h
  obtain ⟨G, g₀, gc, gci, hG, h₂⟩ := h'
  refine ⟨fun t => (H t).symm.trans (G t), ?_, ?_, ?_, ?_, ?_⟩
  · change (H 0).symm.trans (G 0) = Homeomorph.refl Space
    rw [h₀, g₀]
    rfl
  · exact gc.comp (continuous_fst.prodMk hci)
  · exact hc.comp (continuous_fst.prodMk gci)
  · rw [← hH, Set.image_image]
    have heq : ((H 1).symm.trans (G 1)) ∘ (H 1) = (G 1 : Space → Space) := by
      ext x : 1
      exact congrArg (G 1) ((H 1).symm_apply_apply x)
    exact (congrArg (fun m : Space → Space => m '' traceOf D) heq).trans hG
  · exact transfer hD hE hF (H 1) (G 1) hH hG h₁ h₂

lemma sameSelf (D : Drawing) : SameLink D D := by
  refine ⟨fun _ => Homeomorph.refl _, rfl, continuous_snd, continuous_snd, ?_, ?_⟩
  · exact Set.image_id _
  · intro e he
    refine ⟨e, he, 1/3, 2/3, 1/3, 2/3, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, rfl, rfl, ?_⟩
    exact fun t ht => ⟨t, ht, rfl⟩

end OMA.P_mo_444014_c2_R1_H1

open OMA.P_mo_444014_c2_R1_H1
theorem OMA.solution : OMA.R_mo_444014_c2_R1.H1 := by
  intro X Y Z hx hy hz h
  exact ⟨commonSource hx hy hz h,
    commonSource hy hx hz (commonSource hx hy hx h (sameSelf X))⟩
