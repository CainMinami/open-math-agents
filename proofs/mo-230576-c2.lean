import OMAStatements.S_mo_230576_c2

namespace OMA.S_mo_230576_c2

open Order

variable {M L P : Type} [Frame M] [Frame L] [Frame P]

/- 对任意覆盖，可先把目标限制到各个覆盖成员上。 -/
lemma byCover {U z : M} {S : Set M} (h : U ≤ sSup S)
    (k : ∀ R ∈ S, U ⊓ R ≤ z) : U ≤ z := by
  calc
    U = U ⊓ sSup S := (inf_eq_left.mpr h).symm
    _ ≤ z := by rw [inf_sSup_eq]; exact iSup₂_le k

section Covers

variable {f : FrameHom M L} {V W : M} {C : M → Set L} {a b : L}

lemma patchShrink {R T : M} (hr : R ∈ patches f V C b)
    (ht : T ≤ R) (hab : a ⊓ f T ≤ b ⊓ f R) : T ∈ patches f V C a := by
  obtain ⟨hv, F, hF, hs, hx⟩ := hr
  refine ⟨ht.trans hv, F, hF, ?_, hab.trans hx⟩
  intro x h
  obtain ⟨U, hu, hu', hx'⟩ := hs x h
  exact ⟨U, ht.trans hu, hu', hx'⟩

lemma patchJoin {R T : M} (hr : R ∈ patches f V C a)
    (ht : T ∈ patches f V C b) : R ⊓ T ∈ patches f V C (a ⊔ b) := by
  obtain ⟨hv, F, hF, hs, hx⟩ := hr
  obtain ⟨_, G, hG, ht', hy⟩ := ht
  refine ⟨inf_le_left.trans hv, F ∪ G, hF.union hG, ?_, ?_⟩
  · rintro x (h | h)
    · obtain ⟨U, hu, hu', hx'⟩ := hs x h
      exact ⟨U, inf_le_left.trans hu, hu', hx'⟩
    · obtain ⟨U, hu, hu', hx'⟩ := ht' x h
      exact ⟨U, inf_le_right.trans hu, hu', hx'⟩
  · rw [inf_sup_right]
    exact sup_le
      ((inf_le_inf_left a (OrderHomClass.mono f inf_le_left)).trans
        (hx.trans (sSup_le_sSup Set.subset_union_left)))
      ((inf_le_inf_left b (OrderHomClass.mono f inf_le_right)).trans
        (hy.trans (sSup_le_sSup Set.subset_union_right)))

/-- 由任意一批局部截面生成的理想，成员在局部受有限并控制。 -/
def generated (f : FrameHom M L) (V : M) (C : M → Set L) (T : M) : Set L :=
  {x | x ≤ f T ∧ T ≤ sSup (patches f V C x)}

lemma generatedIdeal (f : FrameHom M L) (V : M) (C : M → Set L) :
    IdealOver f V (generated f V C) where
  bound _ hx := hx.1
  zero h := ⟨bot_le, le_sSup ⟨h, ∅, Set.finite_empty, by simp, by simp⟩⟩
  lower _ hxy hy := by
    refine ⟨hxy.trans hy.1, hy.2.trans (sSup_le_sSup ?_)⟩
    exact fun _ hr => patchShrink hr le_rfl (inf_le_inf_right _ hxy)
  join _ hx hy := by
    refine ⟨sup_le hx.1 hy.1, byCover hx.2 ?_⟩
    intro R hr
    refine byCover (inf_le_left.trans hy.2) ?_
    intro T ht
    exact (inf_le_inf_right T inf_le_right).trans (le_sSup (patchJoin hr ht))
  restrict _ h hx := by
    refine ⟨inf_le_right, (h.trans hx.2).trans (sSup_le_sSup ?_)⟩
    exact fun _ hr => patchShrink hr le_rfl (inf_le_inf_right _ inf_le_left)
  glue := by
    intro U x S _ hx hS h
    refine ⟨hx, hS ▸ ?_⟩
    apply sSup_le
    intro W hw
    refine byCover (h W hw).2 ?_
    intro R hr
    apply le_sSup
    apply patchShrink hr inf_le_right
    rw [map_inf, inf_assoc]

lemma wayBelow_cover : WayBelowAt f W a b → CoverTest f W a b := by
  intro hw V hv C hc h
  have h' : sectionJoin V C ≤ sectionJoin V (generated f V C) := by
    apply sSup_le
    rintro x ⟨T, ht, hx⟩
    apply le_sSup
    refine ⟨T, ht, hc T ht x hx, le_sSup ?_⟩
    refine ⟨ht, {x}, Set.finite_singleton x, ?_, by simp⟩
    rintro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨T, le_rfl, ht, hx⟩
  exact (hw V hv _ (generatedIdeal f V C) (h.trans h')).2.trans
    (sSup_le fun R hr => by
      have hr' : R ≤ V := hr.1
      apply le_sSup
      apply patchShrink hr le_rfl
      exact le_inf (le_inf inf_le_left (inf_le_right.trans (OrderHomClass.mono f hr'))) inf_le_right)

lemma cover_wayBelow : CoverTest f W a b → WayBelowAt f W a b := by
  intro hc V hv I hi h
  have he : sSup (patches f V I a) = V :=
    le_antisymm (sSup_le fun _ hr => hr.1)
      (hc V hv I (fun _ ht _ hx => hi.bound ht hx) h)
  apply hi.glue _ le_rfl inf_le_right he
  rintro R ⟨hr, F, hF, hs, hk⟩
  have hcl : SupClosed (I R) := fun _ hx _ hy => hi.join hr hx hy
  have hmem : sSup ((fun x => x ⊓ f R) '' F) ∈ I R := by
    apply hcl.sSup_mem (hF.image _) (hi.zero hr)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨T, hrt, ht, hxt⟩ := hs x hx
    exact hi.restrict ht hrt hxt
  apply hi.lower hr _ hmem
  rw [sSup_image, ← sSup_inf_eq]
  exact le_inf ((inf_le_inf_right _ inf_le_left).trans hk) inf_le_right

theorem cover_iff (f : FrameHom M L) :
    IsRelLocallyCompact f ↔
      ∀ b : L, b = sSup {a | a ≤ b ∧ ∃ W, a ≤ f W ∧ CoverTest f W a b} := by
  constructor
  · intro h b
    have hb : b ≤ f ⊤ := by simp
    refine le_antisymm ((h ⊤ b hb).le.trans (sSup_le ?_)) (sSup_le fun _ ha => ha.1)
    rintro a ⟨hab, W, _, ha, hw⟩
    exact le_sSup ⟨hab, W, ha, wayBelow_cover hw⟩
  · intro h U b hb
    refine le_antisymm ((h b).le.trans (sSup_le ?_)) (sSup_le fun _ ha => ha.1)
    rintro a ⟨hab, W, ha, hw⟩
    apply le_sSup
    refine ⟨hab, W ⊓ U, inf_le_right, by rw [map_inf]; exact le_inf ha (hab.trans hb), ?_⟩
    exact fun V hv => cover_wayBelow hw V (hv.trans inf_le_left)

end Covers


section FiniteFrames

lemma irred_le [Finite L] {p : L} (hp : SupIrred p) {S : Set L}
    (h : p ≤ sSup S) : ∃ x ∈ S, p ≤ x := by
  classical
  have hs := S.toFinite
  have h' : p ≤ hs.toFinset.sup id := by
    rw [Finset.sup_id_eq_sSup, hs.coe_toFinset]
    exact h
  obtain ⟨x, hx, hpx⟩ := hp.supPrime.le_finset_sup.mp h'
  exact ⟨x, hs.mem_toFinset.mp hx, hpx⟩

lemma irred_ind [Finite L] {x y : L}
    (h : ∀ p, p ≤ x → SupIrred p → p ≤ y) : x ≤ y := by
  obtain ⟨s, hs, hi⟩ := exists_supIrred_decomposition x
  rw [← hs]
  apply Finset.sup_le
  intro p hp
  exact h p (hs ▸ (Finset.le_sup (f := id) hp)) (hi hp)

variable [Finite M] [Finite L]

/- 在一个不可约基开集 V 上，把所有严格较小的开集都加入覆盖。
只有定义在整个 V 上的成员才能用于覆盖 V 的那个小块。 -/
lemma finite_necessary (f : FrameHom M L) (h : IsRelLocallyCompact f) :
    FiniteTest f := by
  intro a ha
  obtain ⟨x, ⟨hxa, W, hxw, hx⟩, hax⟩ := irred_le ha (((cover_iff f).mp h a).le)
  have he : x = a := hxa.antisymm hax
  subst x
  refine ⟨W, hxw, ?_⟩
  intro V hv hi c hc
  let C : M → Set L := fun T => {z | z ≤ f T ∧ (T = V → z ≤ c)}
  have hcov : a ⊓ f V ≤ sectionJoin V C := by
    calc
      a ⊓ f V ≤ (c ⊔ f (sSup (Set.Iio V))) ⊓ f V := le_inf hc inf_le_right
      _ ≤ sectionJoin V C := by
        rw [inf_sup_right]
        apply sup_le
        · exact le_sSup ⟨V, le_rfl, inf_le_right, fun _ => inf_le_left⟩
        · apply inf_le_left.trans
          rw [map_sSup]
          apply sSup_le
          rintro _ ⟨T, hT, rfl⟩
          change T < V at hT
          exact le_sSup ⟨T, hT.le, le_rfl, fun he => (hT.ne he).elim⟩
  have hp := hx V hv C (fun _ _ _ hz => hz.1) hcov
  obtain ⟨R, ⟨hr, F, _, hs, hk⟩, hvr⟩ := irred_le hi hp
  obtain rfl := hr.antisymm hvr
  apply hk.trans
  apply sSup_le
  intro z hz
  obtain ⟨T, ht, ht', hzt⟩ := hs z hz
  exact hzt.2 (ht'.antisymm ht)

/- 反过来，在一个不可约 R 上，所有定义域不含 R 的成员，其限制均落在
严格下集之并中。其余成员的集合有限，恰好给出所需的有限覆盖。 -/
lemma finite_sufficient (f : FrameHom M L) (h : FiniteTest f) :
    IsRelLocallyCompact f := by
  apply (cover_iff f).mpr
  intro b
  refine le_antisymm (irred_ind ?_) (sSup_le fun _ ha => ha.1)
  intro a hab ha
  obtain ⟨W, hw, ht⟩ := h a ha
  apply le_sSup
  refine ⟨hab, W, hw, ?_⟩
  intro V hv C hc hcov
  apply irred_ind
  intro R hr hi
  apply le_sSup
  let F : Set L := {x | ∃ T, R ≤ T ∧ T ≤ V ∧ x ∈ C T}
  refine ⟨hr, F, F.toFinite, fun _ hx => hx, ht R (hr.trans hv) hi (sSup F) ?_⟩
  have hm := OrderHomClass.mono f hr
  have hle : a ⊓ f R ≤ sectionJoin V C := (inf_le_inf hab hm).trans hcov
  apply byCover hle
  rintro x ⟨T, htv, hx⟩
  by_cases hrt : R ≤ T
  · exact le_sup_of_le_left (inf_le_right.trans (le_sSup ⟨T, hrt, htv, hx⟩))
  · have hlt : R ⊓ T < R :=
      lt_of_le_of_ne inf_le_left (fun he => hrt (inf_eq_left.mp he))
    apply le_sup_of_le_right
    refine le_trans ?_ (OrderHomClass.mono f (le_sSup (s := Set.Iio R) hlt))
    rw [map_inf]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans (hc T htv x hx))

theorem finite_iff (f : FrameHom M L) : IsRelLocallyCompact f ↔ FiniteTest f :=
  ⟨finite_necessary f, finite_sufficient f⟩

end FiniteFrames


section Inclusions

variable {f : FrameHom M L}

lemma exterior_eq (f : FrameHom M L) : f (exterior f) = ⊥ := by
  unfold exterior
  rw [map_sSup]
  refine le_bot_iff.mp (sSup_le ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact le_of_eq hx

def closedOn (f : FrameHom M L) (w : M) : Prop :=
  ∀ x y, f x ≤ f y → w ⊓ x ≤ y ⊔ exterior f

lemma closedOn_sup {S : Set M} (h : ∀ w ∈ S, closedOn f w) : closedOn f (sSup S) := by
  intro x y hxy
  rw [sSup_inf_eq]
  exact iSup₂_le fun w hw => h w hw x y hxy

/- 用只在 y 内有定义的截面来测试。若某块上有限子族为空，
则该块的逆像为空，故该块落在 exterior 中。 -/
lemma closedOn_of_cover {W u : M} (hw : CoverTest f W (f u) ⊤) :
    closedOn f (W ⊓ u) := by
  intro x y hxy
  let V := W ⊓ u ⊓ x
  let C : M → Set L := fun T => {z | z ≤ f T ∧ T ≤ y}
  have hy : f V ≤ f y := (OrderHomClass.mono f (show V ≤ x from inf_le_right)).trans hxy
  have hc : ⊤ ⊓ f V ≤ sectionJoin V C := by
    have he : f (V ⊓ y) = f V := by rw [map_inf, inf_eq_left.mpr hy]
    exact inf_le_right.trans (he.ge.trans (le_sSup ⟨V ⊓ y, inf_le_left, le_rfl, inf_le_right⟩))
  have hp := hw V (inf_le_left.trans inf_le_left) C (fun _ _ _ hz => hz.1) hc
  refine hp.trans (sSup_le ?_)
  rintro R ⟨hr, F, _, hs, hk⟩
  rcases F.eq_empty_or_nonempty with he | ⟨z, hz⟩
  · apply le_sup_of_le_right
    apply le_sSup
    have hru : R ≤ u := hr.trans (inf_le_left.trans inf_le_right)
    rw [he, sSup_empty, inf_eq_right.mpr (OrderHomClass.mono f hru)] at hk
    exact le_bot_iff.mp hk
  · obtain ⟨T, hrt, _, ht⟩ := hs z hz
    exact le_sup_of_le_left (hrt.trans ht.2)

lemma locallyClosed_of_rlc (hf : Function.Surjective f) (h : IsRelLocallyCompact f) :
    LocallyClosed f := by
  let S := {w | closedOn f w}
  refine ⟨sSup S, ?_, closedOn_sup fun _ hw => hw⟩
  apply top_unique
  refine ((cover_iff f).mp h ⊤).le.trans (sSup_le ?_)
  rintro a ⟨_, W, ha, hw⟩
  obtain ⟨u, rfl⟩ := hf a
  have hu : W ⊓ u ∈ S := closedOn_of_cover hw
  have hle := OrderHomClass.mono f (le_sSup hu)
  rwa [map_inf, inf_eq_right.mpr ha] at hle

/- 包含映射下每个截面都有提升。理想在 V 上的并若为顶，就考察它已包含
顶的所有子开集。局部闭性保证这些子开集覆盖 V，包括逆像为空的部分。 -/
lemma ideal_top (hf : Function.Surjective f) {w V : M} (hw : closedOn f w)
    (hv : V ≤ w) {I : M → Set L} (hi : IdealOver f V I)
    (hc : f V ≤ sectionJoin V I) : f V ∈ I V := by
  let S : Set M := {R | R ≤ V ∧ f R ∈ I R}
  have hd : f V ≤ f (sSup S) := by
    refine hc.trans (sSup_le ?_)
    rintro x ⟨T, ht, hx⟩
    obtain ⟨u, rfl⟩ := hf x
    have hu : f (u ⊓ T) = f u := by rw [map_inf, inf_eq_left.mpr (hi.bound ht hx)]
    have hmem : u ⊓ T ∈ S := by
      refine ⟨inf_le_right.trans ht, ?_⟩
      have hres := hi.restrict ht (show u ⊓ T ≤ T from inf_le_right) hx
      rwa [hu, inf_idem, ← hu] at hres
    exact hu.ge.trans (OrderHomClass.mono f (le_sSup hmem))
  have he : sSup S = V := by
    refine le_antisymm (sSup_le fun _ hr => hr.1) ?_
    have hle := hw V (sSup S) hd
    rw [inf_eq_right.mpr hv] at hle
    have hem : V ⊓ exterior f ∈ S := by
      refine ⟨inf_le_left, ?_⟩
      rw [map_inf, exterior_eq, inf_bot_eq]
      exact hi.zero inf_le_left
    calc
      V = V ⊓ (sSup S ⊔ exterior f) := (inf_eq_left.mpr hle).symm
      _ ≤ sSup S := by rw [inf_sup_left]; exact sup_le inf_le_right (le_sSup hem)
  apply hi.glue S le_rfl le_rfl he
  intro R hr
  exact hi.lower hr.1 inf_le_right hr.2

lemma rlc_of_locallyClosed (hf : Function.Surjective f) (h : LocallyClosed f) :
    IsRelLocallyCompact f := by
  obtain ⟨w, hw, hclosed⟩ := h
  intro U b hb
  refine le_antisymm (le_sSup ?_) (sSup_le fun _ ha => ha.1)
  obtain ⟨u, rfl⟩ := hf b
  let W := w ⊓ u ⊓ U
  have he : f W = f u := by
    unfold W
    rw [map_inf, map_inf, hw, top_inf_eq, inf_eq_left.mpr hb]
  refine ⟨le_rfl, W, inf_le_right, he.ge, ?_⟩
  intro V hv I hi hc
  have hvu : f V ≤ f u := (OrderHomClass.mono f hv).trans he.le
  rw [inf_eq_right.mpr hvu] at hc ⊢
  exact ideal_top hf hclosed (hv.trans (inf_le_left.trans inf_le_left)) hi hc

theorem inclusion_iff (f : FrameHom M L) (hf : Function.Surjective f) :
    IsRelLocallyCompact f ↔ LocallyClosed f :=
  ⟨locallyClosed_of_rlc hf, rlc_of_locallyClosed hf⟩

end Inclusions


section Product

variable {l r : FrameHom L P} {d : FrameHom P L}

/- 余积中，包含两份生成元的子 frame 必为全体。这里直接在子类型上
构造 frame，再用泛性质的唯一性，无需对 locale 作空间性假设。 -/
lemma square_generated (sq : LocaleSquare l r d) (A : Set P)
    (hl : ∀ x, l x ∈ A) (hr : ∀ x, r x ∈ A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, x ⊓ y ∈ A)
    (hs : ∀ S : Set P, S ⊆ A → sSup S ∈ A) (z : P) : z ∈ A := by
  have ht : (⊤ : P) ∈ A := by simpa using hl ⊤
  let : SupSet A := ⟨fun S => ⟨sSup (Subtype.val '' S),
    hs _ (by rintro _ ⟨x, _, rfl⟩; exact x.property)⟩⟩
  have lub : ∀ S : Set A, IsLUB S (sSup S) := by
    intro S
    constructor
    · intro x hx
      exact le_sSup (s := Subtype.val '' S) ⟨x, hx, rfl⟩
    · intro y hy
      change sSup (Subtype.val '' S) ≤ y.val
      apply sSup_le
      rintro _ ⟨x, hx, rfl⟩
      exact hy hx
  let : CompleteLattice A :=
    { completeLatticeOfSup A lub with
      top := ⟨⊤, ht⟩
      le_top := fun x => (le_top : x.val ≤ (⊤ : P))
      inf := fun x y => ⟨x.val ⊓ y.val, hi _ x.property _ y.property⟩
      le_inf := fun x y w h k => (le_inf h k : x.val ≤ y.val ⊓ w.val)
      inf_le_left := fun x y => (inf_le_left : x.val ⊓ y.val ≤ x.val)
      inf_le_right := fun x y => (inf_le_right : x.val ⊓ y.val ≤ y.val) }
  let emb : FrameHom A P :=
    { toFun := Subtype.val
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_sSup' := fun _ => rfl }
  let : Frame A := Frame.ofMinimalAxioms {
    inf_sSup_le_iSup_inf := by
      intro x S
      change emb (x ⊓ sSup S) ≤ emb (⨆ y ∈ S, x ⊓ y)
      rw [map_inf, map_sSup, sSup_image, inf_iSup₂_eq, map_iSup₂]
      simp only [map_inf, le_refl] }
  let lift (g : FrameHom L P) (hg : ∀ x, g x ∈ A) : FrameHom L A :=
    { toFun := fun x => ⟨g x, hg x⟩
      map_inf' := fun x y => Subtype.ext (map_inf g x y)
      map_top' := Subtype.ext (map_top g)
      map_sSup' := by
        intro S
        apply Subtype.ext
        change g (sSup S) = sSup (Subtype.val '' ((fun x => (⟨g x, hg x⟩ : A)) '' S))
        rw [Set.image_image]
        exact map_sSup g S }
  obtain ⟨k, ⟨hk, hk'⟩, _⟩ := sq.universal (lift l hl) (lift r hr)
  have hcomp : emb.comp k = FrameHom.id P := by
    apply (sq.universal l r).unique
    · constructor
      · intro x
        rw [FrameHom.comp_apply, hk]
        rfl
      · intro x
        rw [FrameHom.comp_apply, hk']
        rfl
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hz : (k z).val = z := DFunLike.congr_fun hcomp z
  exact hz ▸ (k z).property

/-- 任意开集由它所含的开矩形生成，按上界表述。 -/
lemma rectangles (sq : LocaleSquare l r d) {z w : P}
    (h : ∀ a b, l a ⊓ r b ≤ z → l a ⊓ r b ≤ w) : z ≤ w := by
  let A : Set P := {x | ∀ t : P, (∀ a b, l a ⊓ r b ≤ x → l a ⊓ r b ≤ t) → x ≤ t}
  have rect : ∀ a b, l a ⊓ r b ∈ A := fun a b _ k => k a b le_rfl
  have hl : ∀ a, l a ∈ A := fun a => by simpa using rect a ⊤
  have hr : ∀ b, r b ∈ A := fun b => by simpa using rect ⊤ b
  have hi : ∀ x ∈ A, ∀ y ∈ A, x ⊓ y ∈ A := by
    intro x hx y hy t ht
    apply le_himp_iff.mp
    apply hx
    intro a b hab
    apply le_himp_iff.mpr
    rw [inf_comm]
    apply le_himp_iff.mp
    apply hy
    intro c e hce
    apply le_himp_iff.mpr
    have hle := inf_le_inf hce hab
    rw [inf_inf_inf_comm, ← map_inf, ← map_inf] at hle ⊢
    exact ht _ _ (hle.trans (inf_comm y x).le)
  have hs : ∀ S : Set P, S ⊆ A → sSup S ∈ A := by
    intro S hS t ht
    exact sSup_le fun x hx => hS hx t (fun a b hab => ht a b (hab.trans (le_sSup hx)))
  exact square_generated sq A hl hr hi hs z w h


lemma map_rectangles {B : Type} [Frame B] (sq : LocaleSquare l r d)
    (k : FrameHom P B) {z : P} {w : B}
    (h : ∀ a b, l a ⊓ r b ≤ z → k (l a ⊓ r b) ≤ w) : k z ≤ w := by
  have hle : z ≤ sSup {t | k t ≤ w} := rectangles sq (fun a b hab => le_sSup (h a b hab))
  apply (OrderHomClass.mono k hle).trans
  rw [map_sSup]
  apply sSup_le
  rintro _ ⟨t, ht, rfl⟩
  exact ht

lemma hausdorffOpen_iff (l r : FrameHom L P) (d : FrameHom P L) (u : L) :
    HausdorffOpen l r d u ↔ closedOn d (l u ⊓ r u) := by
  let Q := l u ⊓ r u
  constructor
  · rintro ⟨c, _, hc, h⟩ x y hxy
    have he : d (Q ⊓ x) ≤ d (Q ⊓ y) := by
      rw [map_inf d Q x, map_inf d Q y]
      exact inf_le_inf_left _ hxy
    exact (h _ _ inf_le_left inf_le_left he).trans
      (sup_le_sup inf_le_right (le_sSup hc))
  · intro h
    refine ⟨Q ⊓ exterior d, inf_le_left, ?_, ?_⟩
    · rw [map_inf, exterior_eq, inf_bot_eq]
    intro x y hx _ hxy
    have hle := h x y hxy
    rw [inf_eq_right.mpr hx] at hle
    calc
      x ≤ Q ⊓ (y ⊔ exterior d) := le_inf hx hle
      _ ≤ y ⊔ (Q ⊓ exterior d) := by rw [inf_sup_left]; exact sup_le_sup inf_le_right le_rfl

/-- 用对角线邻域内的矩形得到 Hausdorff 开覆盖，反向取各开方块之并。 -/
lemma diagonal_closed (sq : LocaleSquare l r d) :
    LocallyClosed d ↔ LocallyHausdorff l r d := by
  constructor
  · rintro ⟨w, hw, hc⟩
    apply top_unique
    refine hw.ge.trans (map_rectangles sq d ?_)
    intro a b hab
    rw [map_inf, sq.left, sq.right]
    apply le_sSup
    apply (hausdorffOpen_iff l r d _).mpr
    have hle : l (a ⊓ b) ⊓ r (a ⊓ b) ≤ w :=
      (inf_le_inf (OrderHomClass.mono l inf_le_left)
        (OrderHomClass.mono r inf_le_right)).trans hab
    intro x y hxy
    exact (inf_le_inf_right x hle).trans (hc x y hxy)
  · intro h
    let S := {u | HausdorffOpen l r d u}
    let T := (fun u => l u ⊓ r u) '' S
    refine ⟨sSup T, top_unique ?_, closedOn_sup ?_⟩
    · refine (show sSup S = ⊤ from h).ge.trans (sSup_le ?_)
      intro u hu
      have he : d (l u ⊓ r u) = u := by rw [map_inf, sq.left, sq.right, inf_idem]
      exact he.ge.trans (OrderHomClass.mono d (le_sSup ⟨u, hu, rfl⟩))
    · rintro _ ⟨u, hu, rfl⟩
      exact (hausdorffOpen_iff l r d u).mp hu

lemma diagonal_iff (sq : LocaleSquare l r d) :
    IsRelLocallyCompact d ↔ LocallyHausdorff l r d :=
  (inclusion_iff d (fun x => ⟨l x, sq.left x⟩)).trans (diagonal_closed sq)

/- 有限 frame 的不可约元素给出的点。 -/
def atIrred [Finite L] (p : L) (hp : SupIrred p) : FrameHom L Prop where
  toFun x := p ≤ x
  map_top' := propext ⟨fun _ => trivial, fun _ => le_top⟩
  map_inf' _ _ := propext le_inf_iff
  map_sSup' S := by
    rw [sSup_Prop_eq]
    apply propext
    constructor
    · intro h
      obtain ⟨x, hx, hpx⟩ := irred_le hp h
      exact ⟨_, ⟨x, hx, rfl⟩, hpx⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hpx⟩
      exact hpx.trans (le_sSup hx)

/- 若 q ≤ p 同在一个 Hausdorff 开集 u 内，点对 (q,p) 避开对角线的开补。
用闭对角线比较两个投影，得到 p ≤ q。 -/
lemma irred_separated [Finite L] (sq : LocaleSquare l r d)
    {p q u : L} (hp : SupIrred p) (hq : SupIrred q)
    (hqp : q ≤ p) (hpu : p ≤ u) (hu : HausdorffOpen l r d u) : p ≤ q := by
  obtain ⟨c, _, hc, hclosed⟩ := hu
  obtain ⟨k, ⟨hl, hr⟩, _⟩ := sq.universal (atIrred q hq) (atIrred p hp)
  have hkc : k c ≤ (⊥ : Prop) := by
    refine map_rectangles sq k (z := c) (w := (⊥ : Prop)) ?_
    intro a b hab
    rw [map_inf, hl, hr]
    change (q ≤ a ∧ p ≤ b) → False
    rintro ⟨ha, hb⟩
    have hle := (OrderHomClass.mono d hab).trans hc.le
    rw [map_inf, sq.left, sq.right] at hle
    exact hq.ne_bot (le_bot_iff.mp ((le_inf ha (hqp.trans hb)).trans hle))
  let Q := l u ⊓ r u
  have hQ : k Q := by
    unfold Q
    rw [map_inf, hl, hr]
    exact ⟨hqp.trans hpu, hpu⟩
  have hd : d (Q ⊓ l q) ≤ d (Q ⊓ r q) := by
    rw [map_inf d Q (l q), map_inf d Q (r q), sq.left, sq.right]
  have hle := OrderHomClass.mono k (hclosed _ _ inf_le_left inf_le_left hd)
  rw [map_inf k Q (l q), map_sup, map_inf k Q (r q), hl q, hr q] at hle
  rcases hle ⟨hQ, le_rfl⟩ with h | h
  · exact h.2
  · exact (show False from hkc h).elim

lemma finite_discrete [Finite L] (sq : LocaleSquare l r d)
    (h : LocallyHausdorff l r d) (a : L) : a ⊔ aᶜ = ⊤ := by
  apply top_unique
  apply irred_ind
  intro p _ hp
  by_cases hpa : p ≤ a
  · exact le_sup_of_le_left hpa
  apply le_sup_of_le_right
  apply le_compl_iff_disjoint_right.mpr
  rw [disjoint_iff_inf_le]
  apply irred_ind
  intro q hq hqi
  have hcov : p ≤ sSup {u | HausdorffOpen l r d u} := le_top.trans (ge_of_eq h)
  obtain ⟨u, hu, hpu⟩ := irred_le hp hcov
  have hpq := irred_separated sq hp hqi (hq.trans inf_le_left) hpu hu
  exact (hpa (hpq.trans (hq.trans inf_le_right))).elim


/- 若所有开集都有补，则在对角线的闭包内，开集 x 等同于 l (d x)。
第一方向直接分割 x，另一个方向只须在矩形上检验。 -/
lemma boolean_closed (sq : LocaleSquare l r d) (h : ∀ a : L, a ⊔ aᶜ = ⊤) :
    LocallyClosed d := by
  have split (x : P) (g : FrameHom L P) (hg : ∀ a, d (g a) = a) (a : L)
      (ha : d x ≤ a) : x ≤ g a ⊔ exterior d := by
    have he : g a ⊔ g (aᶜ) = ⊤ := by rw [← map_sup, h, map_top]
    have hz : d (x ⊓ g (aᶜ)) = ⊥ := by
      rw [map_inf, hg]
      exact le_bot_iff.mp ((inf_le_inf_right _ ha).trans inf_compl_eq_bot.le)
    calc
      x = x ⊓ (g a ⊔ g (aᶜ)) := by rw [he, inf_top_eq]
      _ ≤ g a ⊔ exterior d := by
        rw [inf_sup_left]
        exact sup_le_sup inf_le_right (le_sSup hz)
  have back (y : P) : l (d y) ≤ y ⊔ exterior d := by
    refine map_rectangles sq (l.comp d) (z := y) (w := y ⊔ exterior d) ?_
    intro a b hab
    rw [FrameHom.comp_apply, map_inf d, sq.left, sq.right, map_inf l]
    have hb := split (l b) r sq.right b (sq.left b).le
    calc
      l a ⊓ l b ≤ l a ⊓ (r b ⊔ exterior d) := inf_le_inf_left _ hb
      _ ≤ y ⊔ exterior d := by rw [inf_sup_left]; exact sup_le_sup hab inf_le_right
  refine ⟨⊤, map_top d, ?_⟩
  intro x y hxy
  exact inf_le_right.trans ((split x l sq.left (d y) hxy).trans
    (sup_le (back y) le_sup_right))

theorem diagonal_results (l r : FrameHom L P) (d : FrameHom P L) (sq : LocaleSquare l r d) :
    (IsRelLocallyCompact d ↔ LocallyHausdorff l r d) ∧
    (Finite L → (IsRelLocallyCompact d ↔ ∀ a : L, a ⊔ aᶜ = ⊤)) := by
  refine ⟨diagonal_iff sq, ?_⟩
  intro hfin
  exact ⟨fun h => finite_discrete sq ((diagonal_iff sq).mp h),
    fun h => (inclusion_iff d (fun x => ⟨l x, sq.left x⟩)).mpr (boolean_closed sq h)⟩

end Product

end OMA.S_mo_230576_c2

open OMA.S_mo_230576_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_230576_c2.main :=
  ⟨fun f => cover_iff f, fun f => finite_iff f, fun f => inclusion_iff f,
    fun l r d => diagonal_results l r d⟩
