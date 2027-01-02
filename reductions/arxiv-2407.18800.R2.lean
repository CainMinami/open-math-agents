import OMAStatements.S_arxiv_2407_18800
/-!
# Five-list-colorability on the torus, reduction arxiv-2407.18800.R2

Credit: @PythonProgrammer77
Source: https://arxiv.org/abs/2407.18800

We prove a refinement of the small pot argument. For any nonempty
subpalette D some color in D has independence number on its support
at most the number of vertices seeing D minus the size of D. Take a
smallest subpalette B with no larger excess. After using one color on
a large independent set, Hall's theorem matches all remaining vertices
seeing B into the remaining colors of B. A Hall violation would give
an even smaller choice of B.

Maximizing the palette among bad assignments of a vertex-minimal
counterexample also makes every color support connected. The two
remaining cases split at six colors, where lists omit just one color.
-/
namespace OMA.R_arxiv_2407_18800_R2

open OMA.S_arxiv_2407_18800 SimpleGraph Finset Classical

/-- Six colors in all, so each list omits just one. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Toroidal G → G.Colorable 5 →
    ∀ L : Fin n → Finset ℕ, (∀ v, (L v).card = 5) →
    let P := univ.biUnion L
    let A := fun c : ℕ => univ.filter (fun v => c ∈ L v)
    let N := fun D : Finset ℕ => univ.filter (fun v => ∃ c ∈ D, c ∈ L v)
    P.card = 6 → P.card < n →
    (∀ S : Finset (Fin n), S ≠ univ →
      ∃ f : Fin n → ℕ, (∀ v ∈ S, f v ∈ L v) ∧
        ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) →
    (∀ c ∈ P, ∀ Y ⊆ A c, Y.Nonempty → Y ≠ A c →
      ∃ u ∈ Y, ∃ v ∈ A c \ Y, G.Adj u v) →
    (∀ D ⊆ P, D.Nonempty → ∃ c ∈ D, ∀ I ⊆ A c,
      (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) → D.card + I.card ≤ (N D).card) →
    ∃ f : Fin n → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v

/-- At least seven colors, with a strict upper bound in terms of the order. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Toroidal G → G.Colorable 5 →
    ∀ L : Fin n → Finset ℕ, (∀ v, (L v).card = 5) →
    let P := univ.biUnion L
    let A := fun c : ℕ => univ.filter (fun v => c ∈ L v)
    let N := fun D : Finset ℕ => univ.filter (fun v => ∃ c ∈ D, c ∈ L v)
    7 ≤ P.card → P.card < n →
    (∀ S : Finset (Fin n), S ≠ univ →
      ∃ f : Fin n → ℕ, (∀ v ∈ S, f v ∈ L v) ∧
        ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) →
    (∀ c ∈ P, ∀ Y ⊆ A c, Y.Nonempty → Y ≠ A c →
      ∃ u ∈ Y, ∃ v ∈ A c \ Y, G.Adj u v) →
    (∀ D ⊆ P, D.Nonempty → ∃ c ∈ D, ∀ I ⊆ A c,
      (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) → D.card + I.card ≤ (N D).card) →
    ∃ f : Fin n → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Restrict a drawing along any injective numbering of the new vertices. -/
lemma restrictDrawing {m : ℕ} (h : Toroidal G) (p : Fin m → Fin n)
    (hp : Function.Injective p) : Toroidal (G.comap p) := by
  obtain ⟨pos, arc, hv, he, hve, hee⟩ := h
  have hm : ∀ e ∈ (G.comap p).edgeSet, Sym2.map p e ∈ G.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | _ a b => exact fun hab => (G.mem_edgeSet).mpr ((G.comap p).mem_edgeSet.mp hab)
  let F : (G.comap p).edgeSet → G.edgeSet := fun e => ⟨_, hm _ e.property⟩
  have hF : Function.Injective F := by
    intro e f hef
    exact Subtype.ext (Sym2.map.injective hp (congrArg Subtype.val hef))
  refine ⟨pos ∘ p, arc ∘ F, hv.comp hp, ?_, ?_, ?_⟩
  · intro e
    refine ⟨(he (F e)).1, ?_⟩
    rw [← Sym2.map_map]
    exact (he (F e)).2
  · exact fun e t ht v => hve (F e) t ht (p v)
  · exact fun e f hne => hee (F e) (F f) (hF.ne hne)

private lemma onProperSets (ht : Toroidal G) (hg : G.Colorable 5)
    (ih : ∀ m < n, ∀ H : SimpleGraph (Fin m), Toroidal H → H.Colorable 5 → ListColorable H 5)
    (L : Fin n → Finset ℕ) (hl : ∀ v, (L v).card = 5)
    (S : Finset (Fin n)) (hs : S ≠ univ) :
    ∃ f : Fin n → ℕ, (∀ v ∈ S, f v ∈ L v) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v := by
  let p : Fin S.card → Fin n := fun j => (S.equivFin.symm j).val
  have hp : Function.Injective p := Subtype.val_injective.comp S.equivFin.symm.injective
  have hlt : S.card < n := by simpa using (card_lt_iff_ne_univ S).mpr hs
  obtain ⟨g, hmem, hcol⟩ := ih _ hlt _ (restrictDrawing ht p hp)
    (Colorable.of_hom (Hom.comap p G) hg) (L ∘ p) (fun i => hl (p i))
  have hback (v : Fin n) (hv : v ∈ S) : p (S.equivFin ⟨v, hv⟩) = v := by simp [p]
  refine ⟨fun v => if h : v ∈ S then g (S.equivFin ⟨v, h⟩) else 0, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos hv]
    simpa only [Function.comp_apply, hback] using hmem (S.equivFin ⟨v, hv⟩)
  · intro u hu v hv huv
    simp only [dif_pos hu, dif_pos hv]
    apply hcol
    change G.Adj (p _) (p _)
    rwa [hback, hback]


/-- Match vertices into B minus c when every proper nonempty subpalette
has strictly greater excess than B. -/
private lemma matchRest (L : Fin n → Finset ℕ) (N : Finset ℕ → Finset (Fin n))
    (hn : ∀ v D, v ∈ N D ↔ ∃ a ∈ D, a ∈ L v)
    (B : Finset ℕ) (c : ℕ) (hc : c ∈ B)
    (hmin : ∀ M ⊆ B, M.Nonempty → M.card < B.card →
      (N B).card + M.card < (N M).card + B.card)
    (T : Finset (Fin n)) (ht : T ⊆ N B) (hlt : T.card < B.card) :
    ∃ f : T → ℕ, Function.Injective f ∧ ∀ v : T, f v ∈ L v ∩ B.erase c := by
  let t := fun v : T => L v ∩ B.erase c
  apply (all_card_le_biUnion_card_iff_existsInjective' t).mp
  intro S
  let U := S.biUnion t
  let R := S.image Subtype.val
  have hR : R.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hrt : R ⊆ T := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := mem_image.mp hv
    exact w.property
  have hub : insert c U ⊆ B := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hc
    obtain ⟨w, _, hw⟩ := mem_biUnion.mp ha
    exact (mem_erase.mp (mem_inter.mp hw).2).2
  by_contra! h
  change U.card < S.card at h
  let M := B \ insert c U
  have hM : M.card + (insert c U).card = B.card := card_sdiff_add_card_eq_card hub
  have h1 := card_insert_le c U
  have h2 : 0 < (insert c U).card := card_pos.mpr ⟨c, mem_insert_self _ _⟩
  have h3 := card_le_card hrt
  have h4 := hmin M sdiff_subset (card_pos.mp (by omega)) (by omega)
  have hsub : N M ⊆ N B \ R := by
    intro v hv
    obtain ⟨a, ha, hav⟩ := (hn _ _).mp hv
    obtain ⟨hab, hout⟩ := mem_sdiff.mp ha
    refine mem_sdiff.mpr ⟨(hn _ _).mpr ⟨a, hab, hav⟩, ?_⟩
    intro hvR
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hvR
    have hac : a ≠ c := fun e => hout (mem_insert.mpr (.inl e))
    exact hout (mem_insert_of_mem (mem_biUnion.mpr
      ⟨w, hw, mem_inter.mpr ⟨hav, mem_erase.mpr ⟨hac, hab⟩⟩⟩))
  have h5 := card_le_card hsub
  have h6 := card_sdiff_add_card_eq_card (hrt.trans ht)
  omega


/-- Use c on I, match the remaining vertices seeing B, and use
minimality on the vertices which see none of B. -/
private lemma pasteColors (L : Fin n → Finset ℕ)
    (hproper : ∀ S : Finset (Fin n), S ≠ univ →
      ∃ f : Fin n → ℕ, (∀ v ∈ S, f v ∈ L v) ∧
        ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v)
    (B : Finset ℕ) (V : Finset (Fin n))
    (hv : ∀ v, v ∈ V ↔ ∃ a ∈ B, a ∈ L v) (hne : V.Nonempty)
    (c : ℕ) (hc : c ∈ B) (I : Finset (Fin n))
    (hi : ∀ v ∈ I, c ∈ L v) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v)
    (g : ↥(V \ I) → ℕ) (hg : Function.Injective g)
    (hmem : ∀ v : ↥(V \ I), g v ∈ L v ∩ B.erase c) :
    ∃ f : Fin n → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  have hstrict : univ \ V ≠ univ := by
    obtain ⟨v, hv'⟩ := hne
    intro he
    have hh : v ∈ univ \ V := he.symm ▸ (mem_univ v)
    exact (mem_sdiff.mp hh).2 hv'
  obtain ⟨d, hd, hd'⟩ := hproper _ hstrict
  let f := fun v => if h : v ∈ V \ I then g ⟨v, h⟩ else if v ∈ I then c else d v
  have outside (v) (h : v ∉ V) : f v = d v := by
    have ho : v ∉ I := fun h' => h ((hv v).mpr ⟨c, hc, hi v h'⟩)
    simp [f, h, ho]
  have hin (v) (h : v ∈ V) : f v ∈ L v ∩ B := by
    by_cases he : v ∈ I
    · simpa [f, he] using (show c ∈ L v ∩ B from mem_inter.mpr ⟨hi v he, hc⟩)
    have hh : v ∈ V \ I := mem_sdiff.mpr ⟨h, he⟩
    simp only [f, dif_pos hh]
    obtain ⟨ha, hb⟩ := mem_inter.mp (hmem ⟨v, hh⟩)
    exact mem_inter.mpr ⟨ha, (mem_erase.mp hb).2⟩
  have hout (v) (h : v ∉ V) : f v ∈ L v ∧ f v ∉ B := by
    have hl : f v ∈ L v := by
      rw [outside _ h]
      exact hd _ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    exact ⟨hl, fun hb => h ((hv v).mpr ⟨_, hb, hl⟩)⟩
  have mixed (u v) (hu : u ∈ V) (hiu : u ∉ I) (hiv : v ∈ I) : f u ≠ f v := by
    have hh : u ∈ V \ I := mem_sdiff.mpr ⟨hu, hiu⟩
    have he := (mem_erase.mp (mem_inter.mp (hmem ⟨u, hh⟩)).2).1
    simp only [f, dif_pos hh]
    simpa [hiv] using he
  refine ⟨f, fun v => ?_, ?_⟩
  · by_cases h : v ∈ V
    · exact (mem_inter.mp (hin v h)).1
    · exact (hout v h).1
  intro u v huv
  by_cases hu : u ∈ V <;> by_cases hw : v ∈ V
  · by_cases hui : u ∈ I <;> by_cases hvi : v ∈ I
    · exact (hind u hui v hvi huv).elim
    · exact (mixed v u hw hvi hui).symm
    · exact mixed u v hu hui hvi
    have a : u ∈ V \ I := mem_sdiff.mpr ⟨hu, hui⟩
    have b : v ∈ V \ I := mem_sdiff.mpr ⟨hw, hvi⟩
    simp only [f, dif_pos a, dif_pos b]
    exact fun he => huv.ne (congrArg Subtype.val (hg he))
  · exact fun he => (hout v hw).2 (he ▸ (mem_inter.mp (hin u hu)).2)
  · exact fun he => (hout u hu).2 (he.symm ▸ (mem_inter.mp (hin v hw)).2)
  · rw [outside u hu, outside v hw]
    exact hd' _ (mem_sdiff.mpr ⟨mem_univ _, hu⟩) _ (mem_sdiff.mpr ⟨mem_univ _, hw⟩) huv

/-- A color-side expansion bound with the independence number as surplus. -/
lemma paletteSurplus (L : Fin n → Finset ℕ)
    (hbad : ¬∃ f : Fin n → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v)
    (hproper : ∀ S : Finset (Fin n), S ≠ univ →
      ∃ f : Fin n → ℕ, (∀ v ∈ S, f v ∈ L v) ∧
        ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v)
    (D : Finset ℕ) (hd : D ⊆ univ.biUnion L) (hne : D.Nonempty) :
    ∃ c ∈ D, ∀ I ⊆ univ.filter (fun v => c ∈ L v),
      (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) →
      D.card + I.card ≤ (univ.filter (fun v => ∃ a ∈ D, a ∈ L v)).card := by
  let N := fun E : Finset ℕ => univ.filter (fun v => ∃ a ∈ E, a ∈ L v)
  have hn (v) (E) : v ∈ N E ↔ ∃ a ∈ E, a ∈ L v := by simp [N]
  let F := D.powerset.filter (fun B => B.Nonempty ∧ (N B).card + D.card ≤ (N D).card + B.card)
  have hD : D ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (by rfl), hne, le_rfl⟩
  obtain ⟨B, hB, hmin⟩ := exists_min_image F card ⟨D, hD⟩
  obtain ⟨hbd, ⟨c, hc⟩, hsur⟩ := mem_filter.mp hB
  have hb := mem_powerset.mp hbd
  have hm : ∀ M ⊆ B, M.Nonempty → M.card < B.card →
      (N B).card + M.card < (N M).card + B.card := by
    intro M hM hne' hlt
    by_contra! he
    exact (not_le.mpr hlt) (hmin M (mem_filter.mpr
      ⟨mem_powerset.mpr (hM.trans hb), hne', by omega⟩))
  obtain ⟨v, _, hv⟩ := mem_biUnion.mp (hd (hb hc))
  have hnb : (N B).Nonempty := ⟨v, (hn _ _).mpr ⟨c, hc, hv⟩⟩
  refine ⟨c, hb hc, ?_⟩
  intro I hi hind
  have hI (u) (hu : u ∈ I) := (mem_filter.mp (hi hu)).2
  have his : I ⊆ N B := fun u hu => (hn u _).mpr ⟨c, hc, hI u hu⟩
  change D.card + I.card ≤ (N D).card
  by_contra! he
  have hcard := card_sdiff_add_card_eq_card his
  obtain ⟨g, hg, hg'⟩ := matchRest L N hn B c hc hm (N B \ I) sdiff_subset (by omega)
  exact hbad (pasteColors L hproper B (N B) (fun u => hn u B) hnb c hc I hI hind g hg hg')


/-- Splitting a disconnected color into two fresh names cannot create
a valid coloring, since any conflict after merging has to cross the cut. -/
lemma unsplittable (L : Fin n → Finset ℕ) (hl : ∀ v, (L v).card = 5)
    (hbad : ¬∃ f : Fin n → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v)
    (hmax : ∀ K : Fin n → Finset ℕ, (∀ v, (K v).card = 5) →
      (¬∃ f : Fin n → ℕ, (∀ v, f v ∈ K v) ∧ ∀ u v, G.Adj u v → f u ≠ f v) →
      (univ.biUnion K).card ≤ (univ.biUnion L).card)
    (c : ℕ) (Y : Finset (Fin n)) (hy : Y ⊆ univ.filter (fun v => c ∈ L v))
    (hne : Y.Nonempty) (hlt : Y ≠ univ.filter (fun v => c ∈ L v)) :
    ∃ u ∈ Y, ∃ v ∈ univ.filter (fun v => c ∈ L v) \ Y, G.Adj u v := by
  by_contra hcut
  let P := univ.biUnion L
  let a := P.sup id + 1
  have ha : a ∉ P := by
    intro ha
    have hh : a ≤ P.sup id := le_sup (f := id) ha
    exact (Nat.not_succ_le_self _) hh
  have fresh (v) : a ∉ L v := fun h => ha (mem_biUnion.mpr ⟨v, mem_univ _, h⟩)
  let K := fun v => if v ∈ Y then insert a ((L v).erase c) else L v
  have hc (v) (hv : v ∈ Y) := (mem_filter.mp (hy hv)).2
  have hk (v) : (K v).card = 5 := by
    by_cases hv : v ∈ Y
    · have hf : a ∉ (L v).erase c := fun h => fresh v (mem_erase.mp h).2
      simp only [K, if_pos hv, card_insert_of_notMem hf, card_erase_of_mem (hc v hv), hl]
    · simpa [K, hv] using hl v
  have hlt' : P ⊂ univ.biUnion K := by
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨v, _, hxv⟩ := mem_biUnion.mp hx
      by_cases hxc : x = c
      · have he : ¬univ.filter (fun v => c ∈ L v) ⊆ Y :=
          fun hs => hlt (Subset.antisymm hy hs)
        obtain ⟨u, hu, hno⟩ := not_subset.mp he
        refine mem_biUnion.mpr ⟨u, mem_univ _, ?_⟩
        simpa [K, hno, hxc] using (mem_filter.mp hu).2
      · refine mem_biUnion.mpr ⟨v, mem_univ _, ?_⟩
        by_cases h : v ∈ Y
        · simp only [K, if_pos h]
          exact mem_insert_of_mem (mem_erase.mpr ⟨hxc, hxv⟩)
        · simpa [K, h] using hxv
    · intro h
      obtain ⟨u, hu⟩ := hne
      exact ha (h (mem_biUnion.mpr ⟨u, mem_univ _, by simp [K, hu]⟩))
  refine (not_le.mpr (card_lt_card hlt')) (hmax K hk ?_)
  rintro ⟨f, hf, hcolor⟩
  have hnew (v) (h : f v = a) : v ∈ Y := by
    by_contra hv
    exact fresh v (by simpa [K, hv, h] using hf v)
  have hold (v) (h : f v ≠ a) : f v ∈ L v ∧ (f v = c → v ∉ Y) := by
    by_cases hy' : v ∈ Y
    · have hh : f v ≠ c ∧ f v ∈ L v := by simpa [K, hy', h] using hf v
      exact ⟨hh.2, fun he => (hh.1 he).elim⟩
    · exact ⟨by simpa [K, hy'] using hf v, fun _ => hy'⟩
  have cross (u v) (huv : G.Adj u v) (hu : f u = a) (hv : f v ≠ a) : c ≠ f v := by
    intro he
    have hv' := hold v hv
    exact hcut ⟨u, hnew _ hu, v, mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, he.symm ▸ hv'.1⟩, hv'.2 he.symm⟩, huv⟩
  refine hbad ⟨fun v => if f v = a then c else f v, ?_, ?_⟩
  · intro v
    dsimp only
    split
    · exact hc _ (hnew _ ‹_›)
    · exact (hold _ ‹_›).1
  · intro u v huv
    dsimp only
    split <;> split
    · exact (hcolor u v huv ((show f u = a from ‹_›).trans (show f v = a from ‹_›).symm)).elim
    · exact cross u v huv ‹_› ‹_›
    · exact (cross v u huv.symm ‹_› ‹_›).symm
    · exact hcolor _ _ huv


private lemma enough (hg : G.Colorable 5) (L : Fin n → Finset ℕ) (hl : ∀ v, (L v).card = 5)
    (h : (univ.biUnion L).card ≤ 5) :
    ∃ f : Fin n → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  by_cases hn : n = 0
  · subst n
    exact ⟨fun _ => 0, fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩
  have he (v) : L v = univ.biUnion L := eq_of_subset_of_card_le
    (fun _ ha => mem_biUnion.mpr ⟨v, mem_univ _, ha⟩) (by rw [hl]; exact h)
  have hp : (univ.biUnion L).card = 5 := by
    have h0 := hl ⟨0, Nat.pos_of_ne_zero hn⟩
    rwa [he] at h0
  let e := (equivFinOfCardEq hp).symm
  obtain ⟨C⟩ := hg
  refine ⟨fun v => (e (C v)).val, ?_, ?_⟩
  · intro v
    rw [he v]
    exact (e (C v)).property
  · intro u v huv heq
    exact C.valid huv (e.injective (Subtype.ext heq))

private lemma sufficesCases (h₁ : H1) (h₂ : H2) (m : ℕ)
    (H : SimpleGraph (Fin m)) (ht : Toroidal H) (hg : H.Colorable 5) :
    ListColorable H 5 := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    intro L₀ hl₀
    by_contra hbad₀
    let Bad := fun t : ℕ => ∃ L : Fin n → Finset ℕ, (∀ v, (L v).card = 5) ∧
      (¬∃ f : Fin n → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, H.Adj u v → f u ≠ f v) ∧
      (univ.biUnion L).card = t
    have bound (K : Fin n → Finset ℕ) (hk : ∀ v, (K v).card = 5) :
        (univ.biUnion K).card ≤ n * 5 := by
      apply card_biUnion_le.trans
      simp [hk]
    have start : Bad (univ.biUnion L₀).card := ⟨L₀, hl₀, hbad₀, rfl⟩
    obtain ⟨L, hl, hbad, he⟩ := Nat.findGreatest_spec (bound L₀ hl₀) start
    have hmax : ∀ K : Fin n → Finset ℕ, (∀ v, (K v).card = 5) →
        (¬∃ f : Fin n → ℕ, (∀ v, f v ∈ K v) ∧ ∀ u v, H.Adj u v → f u ≠ f v) →
        (univ.biUnion K).card ≤ (univ.biUnion L).card := by
      intro K hk hnk
      rw [he]
      exact Nat.le_findGreatest (bound K hk) (show Bad _ from ⟨K, hk, hnk, rfl⟩)
    have proper := onProperSets ht hg ih L hl
    have connected := unsplittable L hl hbad hmax
    have excess := paletteSurplus L hbad proper
    let P := univ.biUnion L
    have lower : 5 < P.card := lt_of_not_ge (fun h => hbad (enough hg L hl h))
    have upper : P.card < n := by
      obtain ⟨c, hc, h⟩ := excess P (by rfl) (card_pos.mp (by omega))
      obtain ⟨v, _, hv⟩ := mem_biUnion.mp hc
      have hk := h {v} (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hv⟩))
        (by simp)
      rw [card_singleton] at hk
      exact hk.trans (by simpa using (card_le_univ
        (univ.filter (fun w => ∃ a ∈ P, a ∈ L w))))
    by_cases heq : P.card = 6
    · exact hbad (h₁ n H ht hg L hl heq upper proper (fun c _ => connected c) excess)
    · have hge : 7 ≤ P.card := by omega
      exact hbad (h₂ n H ht hg L hl hge upper proper (fun c _ => connected c) excess)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_18800.main := by
  intro h₁ h₂ n G ht
  refine ⟨?_, sufficesCases h₁ h₂ n G ht⟩
  intro hl
  obtain ⟨f, hf, hc⟩ := hl (fun _ => range 5) (fun _ => card_range _)
  exact ⟨Coloring.mk (fun v => ⟨f v, mem_range.mp (hf v)⟩)
    (fun {_ _} h he => hc _ _ h (congrArg Fin.val he))⟩

end OMA.R_arxiv_2407_18800_R2
