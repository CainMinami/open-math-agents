import OMAStatements.S_mo_290982_c2

open FirstOrder FirstOrder.Language FirstOrder.Language.Substructure Cardinal
open OMA.S_mo_290982_c2
open scoped Cardinal

namespace Comparison

section Vectors

variable {V : Type} [AddCommGroup V] [Module F V]

private theorem binary (r : F) : r = 0 ∨ r = 1 := by
  exact (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) r

private theorem rank_card (V : Type) [AddCommGroup V] [Module F V] (h : ℵ₀ ≤ #V) :
    Module.rank F V = #V := by
  let I := Module.Free.ChooseBasisIndex F V
  let b := Module.Free.chooseBasis F V
  have e : #V = #(I →₀ F) := Cardinal.mk_congr b.repr.toEquiv
  have hi : Infinite I := by
    by_contra! hfin
    have : Finite I := hfin
    have : Finite (I →₀ F) := Finite.of_injective (fun f : I →₀ F => (⇑f : I → F)) DFunLike.coe_injective
    rw [e] at h
    exact (Cardinal.mk_lt_aleph0 (α := I →₀ F)).not_ge h
  rw [← b.mk_eq_rank'', e, mk_finsupp_of_infinite, max_eq_left]
  exact (Cardinal.mk_lt_aleph0 (α := F)).le.trans (aleph0_le_mk I)

private theorem separating {D : Submodule F V} {x : V} (hx : x ∉ D) :
    ∃ f : Module.Dual F V, f x = 1 ∧ ∀ z ∈ D, f z = 0 := by
  obtain ⟨f, hn, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨f, (binary _).resolve_left hn, fun z hz => ?_⟩
  have h : f z ∈ D.map f := Submodule.mem_map_of_mem hz
  rwa [hm, Submodule.mem_bot] at h

/-- 两个子空间外的向量可由同一个线性泛函取值为 1。相应的切变交换它们。 -/
private theorem moveVector (D : Submodule F V) (x y : V) (hx : x ∉ D) (hy : y ∉ D) :
    ∃ g ∈ LinearAction D, g x = y := by
  obtain ⟨f, fx, fd⟩ := separating hx
  obtain ⟨g, gy, gd⟩ := separating hy
  have both : ∃ l : Module.Dual F V, l x = 1 ∧ l y = 1 ∧ ∀ z ∈ D, l z = 0 := by
    rcases binary (f y) with fy | fy
    · rcases binary (g x) with gx | gx
      · exact ⟨f + g, by simp [fx, gx], by simp [fy, gy], fun z hz => by simp [fd z hz, gd z hz]⟩
      · exact ⟨g, gx, gy, gd⟩
    · exact ⟨f, fx, fy, fd⟩
  obtain ⟨l, lx, ly, ld⟩ := both
  have h : l (y - x) = 0 := by rw [map_sub, lx, ly, sub_self]
  refine ⟨_, ⟨LinearEquiv.transvection h, fun z hz => ?_, rfl⟩, ?_⟩
  · simp [LinearMap.transvection.apply, ld z hz]
  · simp [LinearMap.transvection.apply, lx]

private theorem vecBij (A : Submodule F V) (g : V ≃ₗ[F] V) (hg : ∀ z ∈ A, g z = z) :
    Set.BijOn g (A : Set V)ᶜ (A : Set V)ᶜ := by
  refine ⟨fun z hz h => hz ?_, g.injective.injOn, fun z hz => ⟨g.symm z, ?_, g.apply_symm_apply z⟩⟩
  · exact (g.injective (hg _ h)) ▸ h
  · intro h
    have e := (g.apply_symm_apply z).symm.trans (hg _ h)
    exact hz (e.symm ▸ h)

private theorem vectorResult : VectorCase := by
  refine ⟨?_, ?_, fun _ _ _ => moveVector, ?_⟩
  · intro κ hk
    let I : Type := Quotient.out κ
    have he : #I = κ := mk_out κ
    have : Infinite I := aleph0_le_mk_iff.mp (he.symm ▸ hk)
    refine ⟨I →₀ F, inferInstance, inferInstance, ?_⟩
    rw [mk_finsupp_of_infinite, he, max_eq_left (mk_lt_aleph0.le.trans hk)]
  · intro V W _ _ _ _ hv he
    exact ⟨LinearEquiv.ofRankEq V W (by rw [rank_card V hv, rank_card W (he ▸ hv), he])⟩
  · intro V _ _ A ha _ht
    obtain ⟨u, hu, hu0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr ha)
    have hn : u ≠ 0 := by simpa using hu0
    let X := (A : Set V)ᶜ
    let D := fun Y : Set V => Submodule.span F ((A : Set V) ∪ Y)
    have left (Y : Set V) : A ≤ D Y := fun _ hz => Submodule.subset_span (.inl hz)
    have right (Y : Set V) : Y ⊆ (D Y : Set V) := fun _ hz => Submodule.subset_span (.inr hz)
    have shift (P : Submodule F V) (hp : A ≤ P) (x : V) (hx : x ∉ P) : x + u ∉ P := by
      intro h
      exact hx (by simpa using P.sub_mem h (hp hu))
    have fixed (Y : Set V) : Fixed X (LinearAction A) Y = X ∩ (D Y : Set V) := by
      ext x
      constructor
      · rintro ⟨hx, hf⟩
        refine ⟨hx, ?_⟩
        by_contra h
        obtain ⟨g, ⟨e, hd, rfl⟩, he⟩ := moveVector (D Y) x (x + u) h (shift _ (left Y) x h)
        have hfix := hf e ⟨e, fun z hz => hd _ (left Y hz), rfl⟩ (fun z hz => hd _ (right Y hz))
        exact hn (add_left_cancel (he.symm.trans (hfix.trans (add_zero x).symm)))
      · rintro ⟨hx, h⟩
        refine ⟨hx, ?_⟩
        rintro _ ⟨e, he, rfl⟩ hY
        have le : D Y ≤ e.toLinearMap.eqLocus (LinearMap.id : V →ₗ[F] V) := by
          apply Submodule.span_le.mpr
          rintro z (hz | hz)
          · exact he _ hz
          · exact hY _ hz
        exact le h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact vecBij A g hg
    · intro Y _ _
      refine ⟨fixed Y, ?_⟩
      rw [fixed Y]
      rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
      obtain ⟨_, ⟨g, hg, rfl⟩, hxy⟩ := moveVector (D Y) x y
        (fun h => hx' ⟨hx,h⟩) (fun h => hy' ⟨hy,h⟩)
      exact ⟨g, ⟨g, fun z hz => hg _ (left Y hz), rfl⟩, fun z hz => hg _ (right Y hz), hxy⟩
    · intro Y _ a ha' b hb hab h
      refine ⟨hb, ?_⟩
      have h' : a ∉ D Y := fun h0 => h ⟨ha', h0⟩
      have h'' : a ∈ D (insert b Y) := hab.2
      unfold D at *
      rw [Set.union_insert] at h''
      rw [Set.union_insert]
      exact mem_span_insert_exchange h'' h'
    · intro b hb
      apply (Set.ssubset_iff_of_subset (Set.inter_subset_inter_right _ (show
        (Submodule.span F {b} : Set V) ⊆ (D {b} : Set V) from
          Submodule.span_mono Set.subset_union_right))).mpr
      refine ⟨b + u, ⟨shift A le_rfl b hb, (D {b}).add_mem (right _ (by simp)) (left _ hu)⟩, ?_⟩
      rintro ⟨hx, h⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
      rcases binary r with rfl | rfl
      · rw [zero_smul] at hr
        exact hx (hr ▸ A.zero_mem)
      · rw [one_smul] at hr
        exact hn (add_left_cancel (hr.symm.trans (add_zero b).symm))

end Vectors

variable {L : FirstOrder.Language.{0,0}} {B : Type} [L.Structure B]
  {A : L.Substructure B} {Y X : Set B} {x : B}
  {K : ClassOf L} {μ κ : Cardinal.{0}} {p : Set (L.Formula (Option A))}

private theorem finitePart (h : x ∈ Substructure.closure L ((A : Set B) ∪ Y)) :
    ∃ T ⊆ Y, T.Finite ∧ x ∈ Substructure.closure L ((A : Set B) ∪ T) := by
  refine closure_induction (p := fun z =>
    ∃ T ⊆ Y, T.Finite ∧ z ∈ Substructure.closure L ((A : Set B) ∪ T)) h ?_ ?_
  · rintro z (hz | hz)
    · exact ⟨∅, Set.empty_subset _, Set.finite_empty, subset_closure (.inl hz)⟩
    · exact ⟨{z}, Set.singleton_subset_iff.mpr hz, Set.finite_singleton _,
        subset_closure (.inr rfl)⟩
  · intro n f v hv
    change ∀ i, ∃ T ⊆ Y, T.Finite ∧ v i ∈ Substructure.closure L ((A : Set B) ∪ T) at hv
    choose T ht hfin hm using hv
    refine ⟨⋃ i, T i, Set.iUnion_subset ht, Set.finite_iUnion hfin, ?_⟩
    exact (Substructure.closure L _).fun_mem f v fun i =>
      closure_mono (Set.union_subset_union_right _ (Set.subset_iUnion T i)) (hm i)

private theorem trace (hK : HKClass K μ κ) (hB : StarModel K μ κ B)
    (hA : #A = Order.succ μ) (hY : Y ⊆ X) :
    HK A X Y = X ∩ (Substructure.closure L[[(A : Set B)]] Y : Set B) ∧
    X ∩ (Substructure.closure L Y : Set B) ⊆ HK A X Y ∧
    IsLeast {Z : Set B | Y ⊆ Z ∧ ∃ D : L.Substructure B,
      StarModel K μ κ D ∧ A ≤ D ∧ Z = X ∩ (D : Set B)} (HK A X Y) ∧
    (HK A X Y = Y ↔ ∃ D : L.Substructure B,
      StarModel K μ κ D ∧ A ≤ D ∧ Y = X ∩ (D : Set B)) ∧
    (∀ x, x ∈ HK A X Y ↔ ∃ T ⊆ Y, T.Finite ∧ x ∈ HK A X T) := by
  let D := Substructure.closure L ((A : Set B) ∪ Y)
  have had : A ≤ D := fun _ hz => subset_closure (.inl hz)
  have hD : StarModel K μ κ D := by
    refine ⟨hK.1.1 hB.1 D.subtype, ?_, ?_⟩
    · have hle : #A ≤ #D := mk_le_mk_of_subset (show (A : Set B) ⊆ D from had)
      exact lt_of_lt_of_le (hA.symm ▸ Order.lt_succ μ) hle
    · obtain ⟨N, s, hn, hk, ⟨e⟩⟩ := hB.2.2
      exact ⟨N, s, hn, hk, ⟨e.comp D.subtype⟩⟩
  have extY : Y ⊆ HK A X Y := fun _ hz => ⟨hY hz, subset_closure (.inr hz)⟩
  have least (E : L.Substructure B) (hae : A ≤ E) (hy : Y ⊆ X ∩ (E : Set B)) :
      HK A X Y ⊆ X ∩ (E : Set B) := by
    have le : D ≤ E := closure_le.mpr (Set.union_subset hae (hy.trans Set.inter_subset_right))
    exact fun _ hz => ⟨hz.1, le hz.2⟩
  refine ⟨?_, fun _ h => ⟨h.1, closure_mono Set.subset_union_right h.2⟩, ?_, ?_, ?_⟩
  · rw [closure_withConstants_eq]
    rfl
  · refine ⟨⟨extY, D, hD, had, rfl⟩, ?_⟩
    rintro Z ⟨hy, E, _, hae, rfl⟩
    exact least E hae hy
  · constructor
    · exact fun h => ⟨D, hD, had, h.symm⟩
    · rintro ⟨E, _, hae, he⟩
      exact Set.Subset.antisymm ((least E hae he.subset).trans he.symm.subset) extY
  · intro z
    constructor
    · rintro ⟨hz, hm⟩
      obtain ⟨T, ht, hf, hh⟩ := finitePart hm
      exact ⟨T, ht, hf, hz, hh⟩
    · rintro ⟨T, ht, _, hz, hm⟩
      exact ⟨hz, closure_mono (Set.union_subset_union_right _ ht) hm⟩

private theorem smallHull (hK : HKClass K μ κ) (hA : #A = Order.succ μ)
    (hf : Y.Finite) : #(Substructure.closure L ((A : Set B) ∪ Y)) ≤ #A := by
  have hμ : μ ≤ #A := by rw [hA]; exact (Order.lt_succ μ).le
  rw [hK.2.1] at hμ
  have ha := (le_max_left ℵ₀ L.card).trans hμ
  have hs : #(Σ i, L.Functions i) ≤ #A :=
    (show #(Σ i, L.Functions i) ≤ L.card from
      mk_le_of_injective (Sum.inl_injective (β := Σ i, L.Relations i))).trans
        ((le_max_right _ _).trans hμ)
  have hy : #Y ≤ #A := (mk_lt_aleph0_iff.mpr hf).le.trans ha
  have hu : #((A : Set B) ∪ Y : Set B) ≤ #A :=
    (mk_union_le _ _).trans (add_eq_left ha hy).le
  have h := lift_card_closure_le (L := L) (s := (A : Set B) ∪ Y)
  simp only [Cardinal.lift_id] at h
  exact h.trans (max_le ha ((add_le_add hu le_rfl).trans (add_eq_left ha hs).le))

private theorem keepType (g : B ≃[L] B) (hg : ∀ z ∈ A, g z = z)
    (hx : x ∈ Locus A p) : g x ∈ Locus A p := by
  change qftp (L := L) (fun a : A => a.val) (g x) = p
  change qftp (L := L) (fun a : A => a.val) x = p at hx
  rw [← hx]
  ext φ
  have e : (fun j : Option A => j.elim (g x) (fun a => a.val)) =
      g ∘ (fun j : Option A => j.elim x (fun a => a.val)) := by
    funext j
    cases j with
    | none => rfl
    | some a => exact (hg a a.property).symm
  simp only [qftp, Set.mem_ofPred_eq, e, StrongHomClass.realize_formula]

private theorem invFix {g : B ≃[L] B} (hg : ∀ z ∈ Y, g z = z) :
    ∀ z ∈ Y, g.symm z = z := by
  intro z hz
  exact (congrArg g.symm (hg z hz).symm).trans (g.symm_apply_apply z)

private theorem travel (hK : HKClass K μ κ) (hB : StarModel K μ κ B)
    (hA : #A = Order.succ μ) (hab : #A < #B) (hp : MinimalType K μ κ A p)
    (hom : Homogeneous L B) (hf : Y.Finite) {a b : B}
    (ha : a ∈ Locus A p) (hb : b ∈ Locus A p)
    (ha' : a ∉ Substructure.closure L ((A : Set B) ∪ Y))
    (hb' : b ∉ Substructure.closure L ((A : Set B) ∪ Y)) :
    ∃ g : B ≃[L] B, (∀ z ∈ A, g z = z) ∧ (∀ z ∈ Y, g z = z) ∧ g a = b := by
  let D := Substructure.closure L ((A : Set B) ∪ Y)
  have had : A ≤ D := fun _ hz => subset_closure (.inl hz)
  have he := hp.2 B hB A.subtype D (fun z => had z.property) a b ha' hb' ha hb
  obtain ⟨g, hg, e⟩ := hom D ((smallHull hK hA hf).trans_lt hab) a b he
  exact ⟨g, fun z hz => hg _ (had hz), fun z hz => hg _ (subset_closure (.inr hz)), e⟩

private theorem fresh (hK : HKClass K μ κ) (hA : #A = Order.succ μ)
    (hX : #A < #X) (hf : Y.Finite) :
    ∃ c ∈ X, c ∉ Substructure.closure L ((A : Set B) ∪ Y) := by
  by_contra! h
  have hle : X ⊆ (Substructure.closure L ((A : Set B) ∪ Y) : Set B) := fun z hz => h z hz
  exact hX.not_ge ((mk_le_mk_of_subset hle).trans (smallHull hK hA hf))

private theorem fixesHull (g : B ≃[L] B) (hg : ∀ z ∈ A, g z = z)
    (hy : ∀ z ∈ Y, g z = z) (hx : x ∈ Substructure.closure L ((A : Set B) ∪ Y)) :
    g x = x := by
  apply Hom.eqOn_closure (f := g.toHom) (g := Hom.id L B) _ hx
  rintro z (hz | hz)
  · exact hg z hz
  · exact hy z hz

private theorem fixedEq (hK : HKClass K μ κ) (hB : StarModel K μ κ B)
    (hA : #A = Order.succ μ) (hab : #A < #B) (hp : MinimalType K μ κ A p)
    (hom : Homogeneous L B) (hX : #A < #(Locus A p)) (hf : Y.Finite) :
    Fixed (Locus A p) (OverBase A) Y = HK A (Locus A p) Y := by
  ext z
  constructor
  · rintro ⟨hz, hfix⟩
    refine ⟨hz, ?_⟩
    by_contra h
    obtain ⟨c, hc, hc'⟩ := fresh hK hA hX (hf.insert z)
    have hcy : c ∉ Substructure.closure L ((A : Set B) ∪ Y) :=
      fun H => hc' (closure_mono (Set.union_subset_union_right _ (Set.subset_insert z Y)) H)
    obtain ⟨g, hg, hy, he⟩ := travel hK hB hA hab hp hom hf hz hc h hcy
    have : c = z := he.symm.trans (hfix g ⟨g, hg, rfl⟩ hy)
    exact hc' (subset_closure (.inr (Set.mem_insert_iff.mpr (.inl this))))
  · rintro ⟨hz, hm⟩
    refine ⟨hz, ?_⟩
    rintro _ ⟨g, hg, rfl⟩ hy
    exact fixesHull g hg hy hm

/-- 若 b 在 a 生成的子结构外，把 b 和它的像分别移到同一个新点 c。
两次映射在 b 和参数上相同，因而在由它们生成的 a 上也必须相同。 -/
private theorem exchangeFinite (hK : HKClass K μ κ) (hB : StarModel K μ κ B)
    (hA : #A = Order.succ μ) (hab : #A < #B) (hp : MinimalType K μ κ A p)
    (hom : Homogeneous L B) (hX : #A < #(Locus A p)) (hf : Y.Finite) {a b : B}
    (ha : a ∈ Locus A p) (hb : b ∈ Locus A p)
    (h : a ∈ Substructure.closure L ((A : Set B) ∪ insert b Y))
    (ha' : a ∉ Substructure.closure L ((A : Set B) ∪ Y)) :
    b ∈ Substructure.closure L ((A : Set B) ∪ insert a Y) := by
  by_contra hb'
  have hby : b ∉ Substructure.closure L ((A : Set B) ∪ Y) :=
    fun H => hb' (closure_mono (Set.union_subset_union_right _ (Set.subset_insert a Y)) H)
  obtain ⟨g, ga, gy, gab⟩ := travel hK hB hA hab hp hom hf ha hb ha' hby
  let D := fun t : B => Substructure.closure L ((A : Set B) ∪ insert t Y)
  have hgb : g b ∉ D b := by
    intro he
    have le : D b ≤ (D a).comap g.symm.toHom := by
      apply closure_le.mpr
      have gi : g.symm b = a := (congrArg g.symm gab.symm).trans (g.symm_apply_apply _)
      rintro z (hz | rfl | hz)
      · change g.symm z ∈ D a
        rw [invFix (Y := (A : Set B)) ga z hz]
        exact subset_closure (.inl hz)
      · change g.symm z ∈ D a
        rw [gi]
        exact subset_closure (.inr (Set.mem_insert _ _))
      · change g.symm z ∈ D a
        rw [invFix gy z hz]
        exact subset_closure (.inr (Set.mem_insert_of_mem _ hz))
    have hba : g.symm (g b) ∈ D a := le he
    exact hb' (by rwa [g.symm_apply_apply] at hba)
  obtain ⟨c, hc, hc'⟩ := fresh hK hA hX ((hf.insert a).insert b)
  have hca : c ∉ D a := fun H => hc' (closure_mono
    (Set.union_subset_union_right _ (Set.subset_insert b (insert a Y))) H)
  have hcb : c ∉ D b := fun H => hc' (closure_mono
    (Set.union_subset_union_right _ (Set.insert_subset_insert (Set.subset_insert a Y))) H)
  obtain ⟨u, ua, uy, ub⟩ := travel hK hB hA hab hp hom (hf.insert a) hb hc hb' hca
  obtain ⟨v, va, vy, vb⟩ := travel hK hB hA hab hp hom (hf.insert b)
    (keepType g ga hb) hc hgb hcb
  have eq : u a = v (g a) := by
    apply Hom.eqOn_closure (f := u.toHom) (g := v.toHom.comp g.toHom) _ h
    rintro z (hz | rfl | hz)
    · change u z = v (g z)
      rw [ua z hz, ga z hz, va z hz]
    · exact ub.trans vb.symm
    · change u z = v (g z)
      rw [uy z (Set.mem_insert_of_mem _ hz), gy z hz, vy z (Set.mem_insert_of_mem _ hz)]
  rw [uy a (Set.mem_insert _ _), gab, vy b (Set.mem_insert _ _)] at eq
  exact hb' (subset_closure (.inr (Set.mem_insert_iff.mpr (.inl eq.symm))))

private theorem urbanik (hK : HKClass K μ κ) (hB : StarModel K μ κ B)
    (hA : #A = Order.succ μ) (hab : #A < #B) (hp : MinimalType K μ κ A p)
    (hom : Homogeneous L B) (hX : #A < #(Locus A p)) :
    UrbanikGeometry (Locus A p) (OverBase A) (HK A (Locus A p)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨fun _ hz => keepType g hg hz, g.toEquiv.injective.injOn, fun z hz =>
      ⟨g.symm z, keepType g.symm (invFix (Y := (A : Set B)) hg) hz, g.apply_symm_apply z⟩⟩
  · intro T _ hf
    have e := fixedEq hK hB hA hab hp hom hX hf
    refine ⟨e, ?_⟩
    rw [e]
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    obtain ⟨g, ga, gy, he⟩ := travel hK hB hA hab hp hom hf ha hb
      (fun H => ha' ⟨ha,H⟩) (fun H => hb' ⟨hb,H⟩)
    exact ⟨g, ⟨g, ga, rfl⟩, gy, he⟩
  · intro T _ a ha b hb h ha'
    obtain ⟨U, hu, hf, hm⟩ := finitePart h.2
    have hsub : U \ {b} ⊆ T := by
      rintro z ⟨hz, hn⟩
      exact (Set.mem_insert_iff.mp (hu hz)).resolve_left hn
    have hsup : U ⊆ insert b (U \ {b}) := by
      intro z hz
      by_cases he : z = b
      · exact .inl he
      · exact .inr ⟨hz, he⟩
    refine ⟨hb, closure_mono (Set.union_subset_union_right _ (Set.insert_subset_insert hsub)) ?_⟩
    exact exchangeFinite hK hB hA hab hp hom hX hf.sdiff ha hb
      (closure_mono (Set.union_subset_union_right _ hsup) hm)
      (fun H => ha' ⟨ha, closure_mono (Set.union_subset_union_right _ hsub) H⟩)

namespace Grid

/- 在 I × I 上，两个一元运算把左右坐标送到对角线，二元运算把
两个点的第一坐标配成一对。每个子结构都是某个 S × S。 -/
inductive Op : ℕ → Type
  | fst : Op 1
  | snd : Op 1
  | pair : Op 2

abbrev lang : FirstOrder.Language.{0,0} := ⟨Op, fun _ => Empty⟩

open FirstOrder.Language.Structure

variable {M N I J : Type} [lang.Structure M] [lang.Structure N]

def l (x : M) := funMap (L := lang) Op.fst (fun _ => x)
def r (x : M) := funMap (L := lang) Op.snd (fun _ => x)
def join (x y : M) := funMap (L := lang) Op.pair ![x, y]

def models : ClassOf lang := fun M _s =>
  ∀ x y : M, l (l x) = l x ∧ l (r x) = r x ∧ join (l x) (r x) = x ∧
    l (join x y) = l x ∧ r (join x y) = l y ∧ r (l x) = l x ∧ r (r x) = r x

local instance gridStructure (I : Type) : lang.Structure (I × I) where
  funMap := fun {_} f => match (show Op _ from f) with
    | .fst => fun v => ((v 0).1, (v 0).1)
    | .snd => fun v => ((v 0).2, (v 0).2)
    | .pair => fun v => ((v 0).1, (v 1).1)
  RelMap := fun {_} R => nomatch (show Empty from R)

private theorem gridModel (I : Type) : models (I × I) inferInstance :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mapL (e : M ↪[lang] N) (x : M) : e (l x) = l (e x) :=
  e.map_fun Op.fst (fun _ => x)

private theorem mapR (e : M ↪[lang] N) (x : M) : e (r x) = r (e x) :=
  e.map_fun Op.snd (fun _ => x)

private theorem mapJ (e : M ↪[lang] N) (x y : M) : e (join x y) = join (e x) (e y) := by
  unfold join
  refine (e.map_fun Op.pair ![x, y]).trans ?_
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem universalGrid : Universal models := by
  constructor
  · intro M N s t hn e x y
    have h := hn (e x) (e y)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply e.injective <;>
      simp only [mapL, mapR, mapJ] <;> tauto
  · intro M s h x y
    let D := Substructure.closure lang ({x,y} : Set M)
    let a : D := ⟨x, subset_closure (by simp)⟩
    let b : D := ⟨y, subset_closure (by simp)⟩
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h {x,y} (by simp) a b
    have hl : D.subtype a = x := rfl
    have hr : D.subtype b = y := rfl
    refine ⟨congrArg D.subtype h1, congrArg D.subtype h2, ?_, ?_, ?_,
      congrArg D.subtype h6, congrArg D.subtype h7⟩
    · simpa only [mapJ, mapL, mapR, hl] using congrArg D.subtype h3
    · simpa only [mapJ, mapL, hl, hr] using congrArg D.subtype h4
    · simpa only [mapJ, mapL, mapR, hl, hr] using congrArg D.subtype h5

abbrev Points (M : Type) [lang.Structure M] := {x : M // l x = x}

def coords (h : models M inferInstance) : M ≃[lang] (Points M × Points M) where
  toFun x := (⟨l x, (h x x).1⟩, ⟨r x, (h x x).2.1⟩)
  invFun z := join z.1.val z.2.val
  left_inv x := (h x x).2.2.1
  right_inv z := by
    apply Prod.ext <;> apply Subtype.ext
    · exact (h z.1.val z.2.val).2.2.2.1.trans z.1.property
    · exact (h z.1.val z.2.val).2.2.2.2.1.trans z.2.property
  map_fun' := by
    intro n f v
    change Op n at f
    cases f with
    | fst =>
      have e : funMap (L := lang) Op.fst v = l (v 0) := by
        unfold l
        congr 1
        funext i
        fin_cases i
        rfl
      apply Prod.ext <;> apply Subtype.ext
      · exact (congrArg l e).trans (h (v 0) (v 0)).1
      · exact (congrArg r e).trans (h (v 0) (v 0)).2.2.2.2.2.1
    | snd =>
      have e : funMap (L := lang) Op.snd v = r (v 0) := by
        unfold r
        congr 1
        funext i
        fin_cases i
        rfl
      apply Prod.ext <;> apply Subtype.ext
      · exact (congrArg l e).trans (h (v 0) (v 0)).2.1
      · exact (congrArg r e).trans (h (v 0) (v 0)).2.2.2.2.2.2
    | pair =>
      have e : funMap (L := lang) Op.pair v = join (v 0) (v 1) := by
        unfold join
        congr 1
        funext i
        fin_cases i <;> rfl
      apply Prod.ext <;> apply Subtype.ext
      · exact (congrArg l e).trans (h (v 0) (v 1)).2.2.2.1
      · exact (congrArg r e).trans (h (v 0) (v 1)).2.2.2.2.1
  map_rel' := fun {_} R => nomatch (show Empty from R)

def onBoth (e : I ≃ J) : (I × I) ≃[lang] (J × J) where
  toEquiv := Equiv.prodCongr e e
  map_fun' := by
    intro n f v
    change Op n at f
    cases f <;> rfl
  map_rel' := fun {_} R => nomatch (show Empty from R)

private theorem cardSquare {I : Type} (hi : ℵ₀ ≤ #I) : #(I × I) = #I := by
  rw [mk_prod, lift_id, mul_eq_self hi]

private theorem pointsCard (h : models M inferInstance) (hm : ℵ₀ ≤ #M) :
    #(Points M) = #M := by
  have e := mk_congr (coords h).toEquiv
  have hi : ℵ₀ ≤ #(Points M) := by
    by_contra! hn
    have : Finite (Points M) := mk_lt_aleph0_iff.mp hn
    exact mk_lt_aleph0.not_ge (hm.trans e.le)
  exact (e.trans (cardSquare hi)).symm

private theorem classGrid (hr : κ.IsRegular) (hk : Order.succ ℵ₀ < κ) :
    HKClass models ℵ₀ κ := by
  refine ⟨universalGrid, ?_, hr, hk, ?_, ?_⟩
  · have h : Countable (Σ n, Op n) := by
      let v : Fin 3 → (Σ n, Op n) := ![⟨1, .fst⟩, ⟨1, .snd⟩, ⟨2, .pair⟩]
      apply Function.Surjective.countable (f := v)
      rintro ⟨n, f⟩
      cases f
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    exact (max_eq_left (show lang.card ≤ ℵ₀ from mk_le_aleph0_iff.mpr
      (inferInstanceAs (Countable ((Σ n, Op n) ⊕ (Σ _ : ℕ, Empty)))))).symm
  · intro θ
    let I : Type := Quotient.out θ
    exact ⟨I × I, gridStructure I, gridModel I, (mk_out θ).symm.le.trans
      (mk_le_of_injective (f := fun i : I => (i,i)) (fun _ _ e => congrArg Prod.fst e))⟩
  · intro M N s t hM hN hm hn
    have hk' := (Order.lt_succ ℵ₀).le.trans hk.le
    obtain ⟨e⟩ := Cardinal.eq.mp ((pointsCard hM (hm.symm ▸ hk')).trans
      (hm.trans (hn.symm.trans (pointsCard hN (hn.symm ▸ hk')).symm)))
    exact ⟨(coords hN).symm.comp ((onBoth e).comp (coords hM))⟩

private theorem leftMem (D : lang.Substructure M) {x : M} (h : x ∈ D) : l x ∈ D :=
  D.fun_mem Op.fst (fun _ => x) (fun _ => h)

private theorem rightMem (D : lang.Substructure M) {x : M} (h : x ∈ D) : r x ∈ D :=
  D.fun_mem Op.snd (fun _ => x) (fun _ => h)

private theorem movePoint (h : models M inferInstance) (D : lang.Substructure M)
    {x y : M} (hx : l x = x) (hy : l y = y) (nx : x ∉ D) (ny : y ∉ D) :
    ∃ g : M ≃[lang] M, (∀ z ∈ D, g z = z) ∧ g x = y := by
  classical
  let a : Points M := ⟨x,hx⟩
  let b : Points M := ⟨y,hy⟩
  let e := Equiv.swap a b
  have fixed (q : Points M) (hq : q.val ∈ D) : e q = q := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro eq
      exact nx (show a.val ∈ D from eq ▸ hq)
    · intro eq
      exact ny (show b.val ∈ D from eq ▸ hq)
  have diag (z : Points M) : coords h z.val = (z,z) := by
    apply Prod.ext <;> apply Subtype.ext
    · exact z.property
    · exact (congrArg r z.property.symm).trans ((h z.val z.val).2.2.2.2.2.1.trans z.property)
  refine ⟨(coords h).symm.comp ((onBoth e).comp (coords h)), ?_, ?_⟩
  · intro z hz
    have he : onBoth e (coords h z) = coords h z :=
      Prod.ext (fixed (coords h z).1 (leftMem D hz)) (fixed (coords h z).2 (rightMem D hz))
    change (coords h).symm (onBoth e (coords h z)) = z
    rw [he, FirstOrder.Language.Equiv.symm_apply_apply]
  · change (coords h).symm (onBoth e (coords h a.val)) = b.val
    have he : onBoth e (a,a) = (b,b) :=
      Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_left _ _)
    rw [diag, he, ← diag b, FirstOrder.Language.Equiv.symm_apply_apply]

private theorem typePoint {i : J → M} {j : J → N} {x : M} {y : N}
    (hx : l x = x) (he : qftp (L := lang) i x = qftp (L := lang) j y) : l y = y := by
  let t : lang.Term (Option J ⊕ Fin 0) := .var (.inl none)
  let φ : lang.Formula (Option J) := (Term.func (L := lang) Op.fst (fun _ => t)).bdEqual t
  have hm : φ ∈ qftp (L := lang) i x := ⟨.of_isAtomic (.equal _ _), hx⟩
  rw [he] at hm
  exact hm.2

private theorem outside {D : lang.Substructure M} {x y : M} (hx : x ∉ D)
    (he : qftp (L := lang) (fun d : D => d.val) y =
      qftp (L := lang) (fun d : D => d.val) x) : y ∉ D := by
  intro hy
  let t : lang.Term (Option D ⊕ Fin 0) := .var (.inl none)
  let u : lang.Term (Option D ⊕ Fin 0) := .var (.inl (some ⟨y,hy⟩))
  have hm : t.bdEqual u ∈ qftp (L := lang) (fun d : D => d.val) y :=
    ⟨.of_isAtomic (.equal _ _), (rfl : y = y)⟩
  rw [he] at hm
  have hxy : x = y := hm.2
  exact hx (hxy.symm ▸ hy)

private theorem minPoint (hM : StarModel models ℵ₀ κ M) {D : lang.Substructure M} {x : M} (hx : l x = x) (nx : x ∉ D) :
    MinimalType models ℵ₀ κ D (qftp (L := lang) (fun d : D => d.val) x) := by
  refine ⟨⟨M, inferInstance, hM, D.subtype, x, ?_, rfl⟩, ?_⟩
  · rintro ⟨d, rfl⟩
    exact nx d.property
  intro N _ hN i E _ a b na nb ha hb
  obtain ⟨g,hg,e⟩ := movePoint hN.1 E (typePoint hx ha.symm) (typePoint hx hb.symm) na nb
  have ht := keepType (A := E) (p := qftp (L := lang) (fun z : E => z.val) a)
    (x := a) g hg rfl
  rw [e] at ht
  exact Eq.symm ht

def square (S : Set I) : lang.Substructure (I × I) where
  carrier := S ×ˢ S
  fun_mem := by
    intro n f v hv
    change Op n at f
    cases f with
    | fst => exact ⟨(hv 0).1, (hv 0).1⟩
    | snd => exact ⟨(hv 0).2, (hv 0).2⟩
    | pair => exact ⟨(hv 0).1, (hv 1).1⟩

private theorem diagIff {S : Set I} {i : I} (hi : i ∉ S)
    {z : I × I} :
    z ∈ Locus (square S) (qftp (L := lang) (fun a : square S => a.val) (i,i)) ↔
      l z = z ∧ z ∉ square S := by
  have n : (i,i) ∉ square S := fun h => hi h.1
  constructor
  · intro h
    exact ⟨typePoint (x := (i,i)) rfl (Eq.symm h), outside n h⟩
  · rintro ⟨hz, nz⟩
    obtain ⟨g,hg,he⟩ := movePoint (gridModel I) (square S) (x := (i,i)) rfl hz n nz
    rw [← he]
    exact keepType g hg (x := (i,i)) rfl

private theorem newIndex {S : Set I} (hs : #S = Order.succ ℵ₀) (hi : #S < #I)
    {T : Set I} (ht : T.Finite) : ∃ j, j ∉ S ∧ j ∉ T := by
  by_contra! h
  have le : (Set.univ : Set I) ⊆ S ∪ T := by
    intro z _
    by_cases e : z ∈ S
    · exact .inl e
    · exact .inr (h z e)
  have ha : ℵ₀ ≤ #S := hs.symm ▸ (Order.lt_succ ℵ₀).le
  exact hi.not_ge (mk_univ.symm.le.trans ((mk_le_mk_of_subset le).trans
    ((mk_union_le _ _).trans (add_eq_left ha ((mk_lt_aleph0_iff.mpr ht).le.trans ha)).le)))

private theorem gridGeometry {S : Set I} (hs : #S = Order.succ ℵ₀) (hi : #S < #I)
    {i : I} (ni : i ∉ S) :
    let A := square S
    let X := Locus A (qftp (L := lang) (fun a : A => a.val) (i,i))
    UrbanikGeometry X (OverBase A) (HK A X) ∧ (∀ Y ⊆ X, HK A X Y = Y) := by
  intro A X
  have point (z : I × I) : z ∈ X ↔ l z = z ∧ z ∉ A := diagIff ni
  have trivialCl (Y : Set (I × I)) (hy : Y ⊆ X) : HK A X Y = Y := by
    let T := {t : I | t ∈ S ∨ (t,t) ∈ Y}
    have le : Substructure.closure lang ((A : Set (I × I)) ∪ Y) ≤ square T := by
      apply closure_le.mpr
      rintro ⟨u,v⟩ (h | h)
      · exact ⟨.inl h.1, .inl h.2⟩
      · have e : u = v := congrArg Prod.snd ((point _).mp (hy h)).1
        subst v
        exact ⟨.inr h, .inr h⟩
    refine Set.Subset.antisymm ?_ (fun z hz => ⟨hy hz, subset_closure (.inr hz)⟩)
    rintro ⟨u,v⟩ ⟨hz,h⟩
    obtain ⟨hd,hn⟩ := (point _).mp hz
    have e : u = v := congrArg Prod.snd hd
    subst v
    exact (show u ∈ T from (le h).1).resolve_left (fun hu => hn ⟨hu,hu⟩)
  have move (Y : Set (I × I)) (hy : Y ⊆ X) (x : I × I) (hx : x ∈ X \ Y)
      (y : I × I) (hy' : y ∈ X \ Y) :
      ∃ g ∈ OverBase A, (∀ z ∈ Y, g z = z) ∧ g x = y := by
    let D := Substructure.closure lang ((A : Set (I × I)) ∪ Y)
    have out (z : I × I) (hz : z ∈ X \ Y) : z ∉ D := by
      intro h
      exact hz.2 ((trivialCl Y hy) ▸ (show z ∈ HK A X Y from ⟨hz.1,h⟩))
    obtain ⟨g,hg,e⟩ := movePoint (gridModel I) D ((point _).mp hx.1).1
      ((point _).mp hy'.1).1 (out x hx) (out y hy')
    exact ⟨g, ⟨g, fun _ h => hg _ (subset_closure (.inl h)), rfl⟩,
      fun _ h => hg _ (subset_closure (.inr h)), e⟩
  refine ⟨⟨?_, ?_, ?_⟩, trivialCl⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨fun _ hz => keepType g hg hz, g.toEquiv.injective.injOn, fun z hz =>
      ⟨g.symm z, keepType g.symm (invFix (Y := (A : Set (I × I))) hg) hz, g.apply_symm_apply z⟩⟩
  · intro Y hy hf
    have he : Fixed X (OverBase A) Y = Y := by
      refine Set.Subset.antisymm ?_ (fun z hz => ⟨hy hz, fun _ _ h => h _ hz⟩)
      rintro z ⟨hz, hfix⟩
      by_contra hn
      obtain ⟨j,nj,hj⟩ := newIndex hs hi ((hf.image Prod.fst).insert z.1)
      have hjx : (j,j) ∈ X := (point _).mpr ⟨rfl, fun h => nj h.1⟩
      have hjy : (j,j) ∉ Y := fun h => hj (.inr ⟨_,h,rfl⟩)
      obtain ⟨g,hg,hgy,hgz⟩ := move Y hy z ⟨hz,hn⟩ _ ⟨hjx,hjy⟩
      exact hj (.inl (congrArg Prod.fst (hgz.symm.trans (hfix g hg hgy))))
    rw [he, trivialCl Y hy]
    exact ⟨rfl, move Y hy⟩
  · intro Y hy a ha b hb
    rw [trivialCl _ (Set.insert_subset hb hy), trivialCl _ hy, trivialCl _ (Set.insert_subset ha hy)]
    intro h hn
    exact .inl ((Set.mem_insert_iff.mp h).resolve_right hn).symm

private theorem failure : AmbientFailure := by
  intro κ hr hk
  let I : Type := Quotient.out κ
  have hi : #I = κ := mk_out κ
  have hi' : Order.succ ℵ₀ < #I := hi.symm ▸ hk
  have ha := (Order.lt_succ ℵ₀).trans hi'
  have hc := (cardSquare ha.le).trans hi
  obtain ⟨S,hs⟩ := le_mk_iff_exists_set.mp hi'.le
  have hsi : #S < #I := hs.symm ▸ hi'
  let A := square S
  let e : A ≃ (S × S) :=
    { toFun := fun z => (⟨z.val.1,z.property.1⟩, ⟨z.val.2,z.property.2⟩)
      invFun := fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hA : #A = Order.succ ℵ₀ := (mk_congr e).trans
    ((cardSquare (hs.symm ▸ (Order.lt_succ ℵ₀).le)).trans hs)
  obtain ⟨i,ni,_⟩ := newIndex hs hsi Set.finite_empty
  obtain ⟨j,nj,ne⟩ := newIndex hs hsi (Set.finite_singleton i)
  have big : StarModel models ℵ₀ κ (I × I) :=
    ⟨gridModel I, (cardSquare ha.le).symm ▸ ha,
      I × I, gridStructure I, gridModel I, hc.symm.le, ⟨Embedding.refl lang _⟩⟩
  refine ⟨lang, models, classGrid hr hk, I × I, gridStructure I, big, hc,
    A, hA, _, minPoint big (D := A) (x := (i,i)) rfl (fun h => ni h.1),
    (gridGeometry hs hsi ni).1, (gridGeometry hs hsi ni).2,
    (i,i), rfl, (i,j), ?_, ?_, ?_, ?_⟩
  · intro h
    exact ne (congrArg Prod.snd ((diagIff ni).mp h).1.symm)
  · exact leftMem _ (x := (i,j)) (subset_closure (Set.mem_insert _ _))
  · rw [closure_eq]
    exact fun h => ni h.1
  · have le : Substructure.closure lang (insert (i,i) (A : Set (I × I))) ≤ square (insert i S) :=
      closure_le.mpr (Set.insert_subset ⟨Set.mem_insert _ _,Set.mem_insert _ _⟩
        (fun _ h => ⟨.inr h.1, .inr h.2⟩))
    exact fun h => (Set.mem_insert_iff.mp (le h).2).elim ne nj

end Grid
end Comparison

theorem OMA.solution : type_of% @OMA.S_mo_290982_c2.main := by
  refine ⟨?_, Comparison.vectorResult, Comparison.Grid.failure⟩
  intro L K μ κ hK B _ hB A hA hab p hp
  exact ⟨fun _ hY => Comparison.trace hK hB hA hY,
    Comparison.urbanik hK hB hA hab hp⟩
