import OMAStatements.S_mo_230576_c2

namespace OMA.S_mo_230576_c2

open Order

variable {M L P : Type} [Frame M] [Frame L] [Frame P]

/- 对任意覆盖，可先把目标限制到各个覆盖成员上。 -/
lemma byCover {U z : M} {S : Set M} (h : U ≤ sSup S)
    (k : ∀ R ∈ S, U ⊓ R ≤ z) : U ≤ z :=
  (le_inf le_rfl h).trans (inf_sSup_eq.le.trans (iSup₂_le k))

variable {f : FrameHom M L} {V W : M} {C : M → Set L} {a b : L}

lemma patchShrink {R T : M} (hr : R ∈ patches f V C b)
    (ht : T ≤ R) (hab : a ⊓ f T ≤ b) : T ∈ patches f V C a := by
  obtain ⟨hv, F, hF, hs, hx⟩ := hr
  exact ⟨ht.trans hv, F, hF, fun x h => let ⟨U, hu, h'⟩ := hs x h; ⟨U, ht.trans hu, h'⟩,
    (le_inf hab (inf_le_right.trans (OrderHomClass.mono f ht))).trans hx⟩

/- 由任意一批局部截面生成的理想，成员在局部受有限并控制。 -/
lemma wayBelow_cover (hw : WayBelowAt f W a b) : CoverTest f W a b := by
  intro V hv C hc h
  refine (hw V hv (fun T => {x | x ≤ f T ∧ T ≤ sSup (patches f V C x)})
    ⟨fun _ hx => hx.1, fun h => ⟨bot_le, le_sSup ⟨h, ∅, Set.finite_empty, by simp, by simp⟩⟩,
      fun _ hxy hy => ⟨hxy.trans hy.1, hy.2.trans (sSup_le_sSup fun _ hr =>
        patchShrink hr le_rfl (inf_le_left.trans hxy))⟩,
      fun _ hx hy => ⟨sup_le hx.1 hy.1, byCover hx.2 fun R hr =>
        byCover (inf_le_left.trans hy.2) fun T ht => ?_⟩,
      fun _ h hx => ⟨inf_le_right, (h.trans hx.2).trans (sSup_le_sSup fun _ hr =>
        patchShrink hr le_rfl (inf_le_left.trans inf_le_left))⟩,
      fun _ _ hx hS h => ⟨hx, hS ▸ sSup_le fun W hw => byCover (h W hw).2 fun R hr =>
        le_sSup (patchShrink hr inf_le_right (inf_le_inf_left _ (OrderHomClass.mono f inf_le_left)))⟩⟩
    (h.trans (sSup_le_sSup fun x ⟨T, ht, hx⟩ => ⟨T, ht, hc T ht x hx,
      le_sSup ⟨ht, {x}, Set.finite_singleton x, fun _ e => e ▸ ⟨T, le_rfl, ht, hx⟩, by simp⟩⟩))).2.trans
    (sSup_le_sSup fun _ hr => patchShrink hr le_rfl (inf_le_inf_left _ (OrderHomClass.mono f hr.1)))
  obtain ⟨hv, F, hF, hs, hk⟩ := patchShrink hr (inf_le_left.trans inf_le_right) inf_le_left
  obtain ⟨_, G, hG, ht', hk'⟩ := patchShrink ht inf_le_right inf_le_left
  exact le_sSup ⟨hv, F ∪ G, hF.union hG, fun z h => h.elim (hs z) (ht' z),
    by rw [inf_sup_right, sSup_union]; exact sup_le_sup hk hk'⟩

lemma cover_wayBelow (hc : CoverTest f W a b) : WayBelowAt f W a b := by
  intro V hv I hi h
  refine hi.glue _ le_rfl inf_le_right ((hc V hv I (fun _ ht _ hx => hi.bound ht hx) h).antisymm'
    (sSup_le fun _ hr => hr.1)) fun R ⟨hr, F, hF, hs, hk⟩ => ?_
  have hcl : SupClosed (I R) := fun _ hx _ hy => hi.join hr hx hy
  refine hi.lower hr ?_ (hcl.sSup_mem (hF.image (· ⊓ f R)) (hi.zero hr)
    (Set.forall_mem_image.2 fun x hx => let ⟨_, hrt, ht, hxt⟩ := hs x hx; hi.restrict ht hrt hxt))
  rw [sSup_image, ← sSup_inf_eq]
  exact le_inf ((inf_le_inf_right _ inf_le_left).trans hk) inf_le_right

theorem cover_iff (f : FrameHom M L) :
    IsRelLocallyCompact f ↔
      ∀ b : L, b = sSup {a | a ≤ b ∧ ∃ W, a ≤ f W ∧ CoverTest f W a b} :=
  ⟨fun h b => le_antisymm ((h ⊤ b (by simp)).le.trans (sSup_le_sSup fun _ ⟨hab, W, _, ha, hw⟩ =>
      ⟨hab, W, ha, wayBelow_cover hw⟩)) (sSup_le fun _ ha => ha.1),
    fun h U b hb => le_antisymm ((h b).le.trans (sSup_le_sSup fun _ ⟨hab, W, ha, hw⟩ =>
      ⟨hab, W ⊓ U, inf_le_right, (le_inf ha (hab.trans hb)).trans (map_inf f W U).ge,
        fun V hv => cover_wayBelow hw V (hv.trans inf_le_left)⟩)) (sSup_le fun _ ha => ha.1)⟩

lemma irred_le [Finite L] {p : L} (hp : SupIrred p) {S : Set L}
    (h : p ≤ sSup S) : ∃ x ∈ S, p ≤ x := by
  have := S.toFinite.fintype
  simpa using (hp.supPrime.le_finset_sup (s := S.toFinset) (f := id)).1
    (by simpa [Finset.sup_id_eq_sSup] using h)

lemma irred_ind [Finite L] {x y : L}
    (h : ∀ p, p ≤ x → SupIrred p → p ≤ y) : x ≤ y := by
  obtain ⟨s, rfl, hi⟩ := exists_supIrred_decomposition x
  exact Finset.sup_le fun p hp => h p (Finset.le_sup (f := id) hp) (hi hp)

/- 在一个不可约基开集 V 上，把所有严格较小的开集都加入覆盖。
只有定义在整个 V 上的成员才能用于覆盖 V 的那个小块。 -/
lemma finite_necessary [Finite M] [Finite L] (f : FrameHom M L) (h : IsRelLocallyCompact f) :
    FiniteTest f := by
  intro a ha
  obtain ⟨x, ⟨hxa, W, hxw, hx⟩, hax⟩ := irred_le ha ((cover_iff f).mp h a).le
  obtain rfl := hxa.antisymm hax
  refine ⟨W, hxw, fun V hv hi c hc => ?_⟩
  let C : M → Set L := fun T => {z | z ≤ f T ∧ (T = V → z ≤ c)}
  have hcov : x ⊓ f V ≤ sectionJoin V C := by
    refine (le_inf hc inf_le_right).trans ?_
    rw [inf_sup_right, map_sSup]
    refine sup_le (le_sSup ⟨V, le_rfl, inf_le_right, fun _ => inf_le_left⟩)
      (inf_le_left.trans (sSup_le ?_))
    rintro _ ⟨T, hT : T < V, rfl⟩
    exact le_sSup ⟨T, hT.le, le_rfl, (absurd · hT.ne)⟩
  obtain ⟨R, ⟨hr, F, _, hs, hk⟩, hvr⟩ := irred_le hi (hx V hv C (fun _ _ _ hz => hz.1) hcov)
  obtain rfl := hr.antisymm hvr
  exact hk.trans (sSup_le fun z hz => let ⟨_, ht, ht', hzt⟩ := hs z hz; hzt.2 (ht'.antisymm ht))

/- 反过来，在一个不可约 R 上，所有定义域不含 R 的成员，其限制均落在
严格下集之并中。其余成员的集合有限，恰好给出所需的有限覆盖。 -/
lemma finite_sufficient [Finite M] [Finite L] (f : FrameHom M L) (h : FiniteTest f) :
    IsRelLocallyCompact f := by
  refine (cover_iff f).mpr fun b => le_antisymm (irred_ind fun a hab ha => ?_) (sSup_le fun _ ha => ha.1)
  obtain ⟨W, hw, ht⟩ := h a ha
  refine le_sSup ⟨hab, W, hw, fun V hv C hc hcov => irred_ind fun R hr hi => le_sSup ?_⟩
  let F : Set L := {x | ∃ T, R ≤ T ∧ T ≤ V ∧ x ∈ C T}
  refine ⟨hr, F, F.toFinite, fun _ hx => hx, ht R (hr.trans hv) hi (sSup F)
    (byCover ((inf_le_inf hab (OrderHomClass.mono f hr)).trans hcov) fun x ⟨T, htv, hx⟩ => ?_)⟩
  by_cases hrt : R ≤ T
  · exact le_sup_of_le_left (inf_le_right.trans (le_sSup ⟨T, hrt, htv, hx⟩))
  · refine le_sup_of_le_right (le_trans ?_
      (OrderHomClass.mono f (le_sSup (s := Set.Iio R) (inf_lt_left.2 hrt))))
    exact (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans (hc T htv x hx))).trans
      (map_inf f R T).ge

lemma exterior_eq (f : FrameHom M L) : f (exterior f) = ⊥ := by
  simp [exterior, map_sSup]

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
  refine (hw V (inf_le_left.trans inf_le_left) (fun T => {z | z ≤ f T ∧ T ≤ y}) (fun _ _ _ hz => hz.1)
    (inf_le_right.trans ((le_inf le_rfl ((OrderHomClass.mono f (inf_le_right : V ≤ x)).trans hxy)).trans
      ((map_inf f V y).ge.trans (le_sSup ⟨V ⊓ y, inf_le_left, le_rfl, inf_le_right⟩))))).trans (sSup_le ?_)
  rintro R ⟨hr, F, _, hs, hk⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact le_sup_of_le_right (le_sSup (le_bot_iff.1 ((le_inf (OrderHomClass.mono f
      (hr.trans (inf_le_left.trans inf_le_right))) le_rfl).trans (hk.trans sSup_empty.le))))
  · obtain ⟨T, hrt, _, ht⟩ := hs z hz
    exact le_sup_of_le_left (hrt.trans ht.2)

lemma locallyClosed_of_rlc (hf : Function.Surjective f) (h : IsRelLocallyCompact f) :
    LocallyClosed f := by
  refine ⟨sSup {w | closedOn f w}, top_unique (((cover_iff f).mp h ⊤).le.trans (sSup_le ?_)),
    closedOn_sup fun _ hw => hw⟩
  rintro a ⟨_, W, ha, hw⟩
  obtain ⟨u, rfl⟩ := hf a
  exact (le_inf ha le_rfl).trans ((map_inf f W u).ge.trans
    (OrderHomClass.mono f (le_sSup (closedOn_of_cover hw))))

/- 包含映射下每个截面都有提升。理想在 V 上的并若为顶，就考察它已包含
顶的所有子开集。局部闭性保证这些子开集覆盖 V，包括逆像为空的部分。 -/
lemma ideal_top (hf : Function.Surjective f) {w V : M} (hw : closedOn f w)
    (hv : V ≤ w) {I : M → Set L} (hi : IdealOver f V I)
    (hc : f V ≤ sectionJoin V I) : f V ∈ I V := by
  let S : Set M := {R | R ≤ V ∧ f R ∈ I R}
  have hd : f V ≤ f (sSup S) := by
    refine hc.trans (sSup_le fun x ⟨T, ht, hx⟩ => ?_)
    obtain ⟨u, rfl⟩ := hf x
    exact ((le_inf le_rfl (hi.bound ht hx)).trans (map_inf f u T).ge).trans (OrderHomClass.mono f
      (le_sSup ⟨inf_le_right.trans ht, hi.lower (inf_le_right.trans ht)
        (le_inf (OrderHomClass.mono f inf_le_left) le_rfl) (hi.restrict ht inf_le_right hx)⟩))
  refine hi.glue S le_rfl le_rfl (le_antisymm (sSup_le fun _ hr => hr.1)
    ((le_inf le_rfl ((le_inf hv le_rfl).trans (hw V _ hd))).trans ?_))
    fun R hr => hi.lower hr.1 inf_le_right hr.2
  rw [inf_sup_left]
  refine sup_le inf_le_right (le_sSup ⟨inf_le_left, ?_⟩)
  rw [map_inf, exterior_eq, inf_bot_eq]
  exact hi.zero inf_le_left

lemma rlc_of_locallyClosed (hf : Function.Surjective f) (h : LocallyClosed f) :
    IsRelLocallyCompact f := by
  obtain ⟨w, hw, hclosed⟩ := h
  intro U b hb
  refine le_antisymm (le_sSup ?_) (sSup_le fun _ ha => ha.1)
  obtain ⟨u, rfl⟩ := hf b
  have he : f (w ⊓ u ⊓ U) = f u := by simp [hw, hb]
  refine ⟨le_rfl, _, inf_le_right, he.ge, fun V hv I hi hc => ?_⟩
  rw [inf_of_le_right ((OrderHomClass.mono f hv).trans he.le)] at hc ⊢
  exact ideal_top hf hclosed (hv.trans (inf_le_left.trans inf_le_left)) hi hc

variable {l r : FrameHom L P} {d : FrameHom P L}

/- 余积中，包含两份生成元的子 frame 必为全体。这里直接在子类型上
构造 frame，再用泛性质的唯一性，无需对 locale 作空间性假设。
因而任意开集由它所含的开矩形生成。 -/
lemma map_rectangles {B : Type} [Frame B] (sq : LocaleSquare l r d)
    (m : FrameHom P B) {z : P} {w : B}
    (h : ∀ a b, l a ⊓ r b ≤ z → m (l a ⊓ r b) ≤ w) : m z ≤ w := by
  let R := Set.range fun p : L × L => l p.1 ⊓ r p.2
  let A : Set P := {x | x ≤ sSup (R ∩ Set.Iic x)}
  have rect (a b) : l a ⊓ r b ∈ A := le_sSup ⟨⟨(a, b), rfl⟩, le_rfl⟩
  have hl (a) : l a ∈ A := by simpa using rect a ⊤
  have hr (b) : r b ∈ A := by simpa using rect ⊤ b
  let : SupSet A := ⟨fun S => ⟨sSup (Subtype.val '' S), sSup_le fun x hx =>
    (Subtype.coe_image_subset A S hx).trans (sSup_le_sSup
      (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 (le_sSup hx))))⟩⟩
  let : CompleteLattice A := {
    Subtype.semilatticeInf (P := (· ∈ A)) fun x y hx hy =>
      (inf_le_inf hx hy).trans (sSup_inf_sSup.le.trans (iSup₂_le fun _ ⟨⟨⟨p, e⟩, h⟩, ⟨⟨q, e'⟩, h'⟩⟩ =>
        le_sSup ⟨⟨p ⊓ q, by simp [← e, ← e', inf_inf_inf_comm]⟩, inf_le_inf h h'⟩)),
    Subtype.orderTop (p := (· ∈ A)) (map_top l ▸ hl ⊤),
    completeLatticeOfSup A fun _ => IsLUB.of_image (f := Subtype.val) Iff.rfl (isLUB_sSup _) with }
  let : Frame A := .ofMinimalAxioms <| Function.frameMinimalAxioms
    (⟨fun _ _ => inf_sSup_eq.le⟩ : Frame.MinimalAxioms P) Subtype.val Iff.rfl (fun _ _ => rfl)
    fun _ => sSup_image
  let emb : FrameHom A P := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, rfl⟩, fun _ => rfl⟩
  let lift (g : FrameHom L P) (hg : ∀ x, g x ∈ A) : FrameHom L A :=
    ⟨⟨⟨fun x => ⟨g x, hg x⟩, fun x y => Subtype.ext (map_inf g x y)⟩, Subtype.ext (map_top g)⟩,
      fun S => Subtype.ext <| (map_sSup g S).trans <| congrArg sSup <| by rw [Set.image_image]⟩
  obtain ⟨k, ⟨hk, hk'⟩, _⟩ := sq.universal (lift l hl) (lift r hr)
  have hz : emb.comp k = FrameHom.id P := (sq.universal l r).unique
    ⟨fun x => congrArg Subtype.val (hk x), fun x => congrArg Subtype.val (hk' x)⟩
    ⟨fun _ => rfl, fun _ => rfl⟩
  have hm : z ≤ sSup (R ∩ Set.Iic z) := (show (k z).1 = z from DFunLike.congr_fun hz z) ▸ (k z).2
  refine (OrderHomClass.mono m hm).trans ((map_sSup m _).le.trans (sSup_le (Set.forall_mem_image.2 ?_)))
  rintro _ ⟨⟨p, rfl⟩, hp⟩
  exact h _ _ hp

lemma hausdorffOpen_iff (l r : FrameHom L P) (d : FrameHom P L) (u : L) :
    HausdorffOpen l r d u ↔ closedOn d (l u ⊓ r u) := by
  constructor
  · rintro ⟨c, _, hc, h⟩ x y hxy
    exact (h _ _ inf_le_left inf_le_left (by simp only [map_inf]; exact inf_le_inf_left _ hxy)).trans
      (sup_le_sup inf_le_right (le_sSup hc))
  · refine fun h => ⟨l u ⊓ r u ⊓ exterior d, inf_le_left, by rw [map_inf, exterior_eq, inf_bot_eq],
      fun x y hx _ hxy => (le_inf hx ((le_inf hx le_rfl).trans (h x y hxy))).trans ?_⟩
    rw [inf_sup_left]
    exact sup_le_sup_right inf_le_right _

/-- 用对角线邻域内的矩形得到 Hausdorff 开覆盖，反向取各开方块之并。 -/
lemma diagonal_closed (sq : LocaleSquare l r d) :
    LocallyClosed d ↔ LocallyHausdorff l r d := by
  constructor
  · rintro ⟨w, hw, hc⟩
    refine top_unique (hw.ge.trans (map_rectangles sq d fun a b hab => ?_))
    rw [map_inf, sq.left, sq.right]
    exact le_sSup ((hausdorffOpen_iff l r d _).2 fun x y hxy => (inf_le_inf_right x ((inf_le_inf
      (OrderHomClass.mono l inf_le_left) (OrderHomClass.mono r inf_le_right)).trans hab)).trans (hc x y hxy))
  · refine fun h => ⟨sSup ((fun u => l u ⊓ r u) '' {u | HausdorffOpen l r d u}),
      top_unique (h.ge.trans (sSup_le fun u hu => ?_)),
      closedOn_sup (Set.forall_mem_image.2 fun u hu => (hausdorffOpen_iff l r d u).1 hu)⟩
    exact (show u = d (l u ⊓ r u) by simp [sq.left, sq.right]).le.trans
      (OrderHomClass.mono d (le_sSup ⟨u, hu, rfl⟩))

/- 有限 frame 的不可约元素给出的点。 -/
def atIrred [Finite L] (p : L) (hp : SupIrred p) : FrameHom L Prop :=
  ⟨⟨⟨(p ≤ ·), fun _ _ => propext le_inf_iff⟩, eq_true le_top⟩, fun _ => propext
    ⟨fun h => let ⟨x, hx, hpx⟩ := irred_le hp h; ⟨_, ⟨x, hx, rfl⟩, hpx⟩,
      fun ⟨_, ⟨_, hx, rfl⟩, hpx⟩ => hpx.trans (le_sSup hx)⟩⟩

/- 若 q ≤ p 同在一个 Hausdorff 开集 u 内，点对 (q,p) 避开对角线的开补。
用闭对角线比较两个投影，得到 p ≤ q。 -/
lemma finite_discrete [Finite L] (sq : LocaleSquare l r d)
    (h : LocallyHausdorff l r d) (a : L) : a ⊔ aᶜ = ⊤ := by
  refine top_unique (irred_ind fun p _ hp => ?_)
  by_cases hpa : p ≤ a
  · exact le_sup_of_le_left hpa
  refine le_sup_of_le_right (le_compl_iff_disjoint_right.2 (disjoint_iff_inf_le.2
    (irred_ind fun q hq hqi => ?_)))
  obtain ⟨u, hu, hpu⟩ := irred_le hp (le_top.trans h.ge : p ≤ sSup {u | HausdorffOpen l r d u})
  have hqp := hq.trans inf_le_left
  obtain ⟨k, ⟨hl, hr⟩, _⟩ := sq.universal (atIrred q hqi) (atIrred p hp)
  have hle := OrderHomClass.mono k ((hausdorffOpen_iff l r d u).1 hu (l q) (r q) (by simp [sq.left, sq.right]))
  simp only [map_inf, map_sup, hl, hr] at hle
  rcases hle ⟨⟨hqp.trans hpu, hpu⟩, le_rfl⟩ with h' | h'
  · exact (hpa (h'.trans (hq.trans inf_le_right))).elim
  · refine ((map_rectangles sq k fun a b hab => ?_ : k (exterior d) ≤ ⊥) h').elim
    rw [map_inf, hl, hr]
    rintro ⟨ha, hb⟩
    have he := (OrderHomClass.mono d hab).trans_eq (exterior_eq d)
    rw [map_inf, sq.left, sq.right] at he
    exact hqi.ne_bot (le_bot_iff.1 ((le_inf ha (hqp.trans hb)).trans he))

/- 若所有开集都有补，则在对角线的闭包内，开集 x 等同于 l (d x)。
第一方向直接分割 x，另一个方向只须在矩形上检验。 -/
lemma boolean_closed (sq : LocaleSquare l r d) (h : ∀ a : L, a ⊔ aᶜ = ⊤) :
    LocallyClosed d := by
  have split (x : P) (g : FrameHom L P) (hg : ∀ a, d (g a) = a) (a : L)
      (ha : d x ≤ a) : x ≤ g a ⊔ exterior d := by
    rw [← inf_top_eq x, ← map_top g, ← h a, map_sup, inf_sup_left]
    refine sup_le_sup inf_le_right (le_sSup (show d _ = ⊥ from ?_))
    rw [map_inf, hg]
    exact (disjoint_compl_right.mono_left ha).eq_bot
  refine ⟨⊤, map_top d, fun x y hxy => inf_le_right.trans
    ((split x l sq.left (d y) hxy).trans (sup_le ?_ le_sup_right))⟩
  refine map_rectangles sq (l.comp d) (z := y) (w := y ⊔ exterior d) fun a b hab => ?_
  rw [FrameHom.comp_apply, map_inf d, sq.left, sq.right, map_inf l]
  refine (inf_le_inf_left _ (split (l b) r sq.right b (sq.left b).le)).trans ?_
  rw [inf_sup_left]
  exact sup_le_sup hab inf_le_right

end OMA.S_mo_230576_c2

open OMA.S_mo_230576_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_230576_c2.main :=
  ⟨fun f => cover_iff f, fun f => ⟨finite_necessary f, finite_sufficient f⟩,
    fun _ hf => ⟨locallyClosed_of_rlc hf, rlc_of_locallyClosed hf⟩, fun l _ d sq =>
    have hd : Function.Surjective d := fun x => ⟨l x, sq.left x⟩
    have h := Iff.trans ⟨locallyClosed_of_rlc hd, rlc_of_locallyClosed hd⟩ (diagonal_closed sq)
    ⟨h, fun _ => ⟨fun k => finite_discrete sq (h.1 k),
      fun k => rlc_of_locallyClosed hd (boolean_closed sq k)⟩⟩⟩
