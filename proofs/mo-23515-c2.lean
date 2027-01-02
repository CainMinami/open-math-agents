import OMAStatements.S_mo_23515_c2

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_mo_23515_c2

namespace CofinalProof

variable {B C : Type} [SmallCategory B] [SmallCategory C]
variable {b : Waldhausen B} {c : Waldhausen C} {F : B ⥤ C}

private lemma diagram_mono (e : WaldhausenInclusion b c F) :
    Mono (wSMap e.toExact) := by
  let _ : F.Faithful := e.faithful
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro A D h
  change (⟨A.val ⋙ F, _⟩ : (wS c (F.obj b.zero)).obj n) = ⟨D.val ⋙ F, _⟩ at h
  have he : A.val ⋙ F = D.val ⋙ F := congrArg Subtype.val h
  apply Subtype.ext
  refine CategoryTheory.Functor.ext (fun i ↦ e.obj_injective (CategoryTheory.Functor.congr_obj he i)) ?_
  intro i j f
  apply F.map_injective
  simp only [F.map_comp, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom he f

private lemma zero_diagram (b : Waldhausen B) (z : B) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((wS b z).obj n) := by
  refine ⟨⟨(CategoryTheory.Functor.const _).obj z, ?_⟩⟩
  refine ⟨fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intros
    exact b.cof_iso (𝟙 z) inferInstance
  · intros
    exact IsPushout.of_id_fst (f := 𝟙 z)
  · intros
    exact b.we_iso (𝟙 z) inferInstance

private lemma collapse {X Y T R : Type} [Nonempty X] [Subsingleton T]
    {f : X ⟶ Y} {g : X ⟶ T} {q : Y ⟶ R} {p : T ⟶ R}
    (s : IsPushout f g q p) :
    Function.Surjective q ∧ ∀ x y, q x = q y ↔
      x = y ∨ (x ∈ Set.range f ∧ y ∈ Set.range f) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty X›
  have hepi : Epi g := (epi_iff_surjective g).mpr fun t ↦ ⟨a, Subsingleton.elim _ _⟩
  refine ⟨(epi_iff_surjective q).mp (s.epi_inl_of_epi hepi), ?_⟩
  have same (i j : X) : q (f i) = q (f j) := by
    calc
      _ = p (g i) := ConcreteCategory.congr_hom s.w i
      _ = p (g j) := congrArg p (Subsingleton.elim _ _)
      _ = _ := (ConcreteCategory.congr_hom s.w j).symm
  let d : Y ⟶ Y := ↾fun y ↦ if y ∈ Set.range f then f a else y
  let k : T ⟶ Y := ↾fun _ ↦ f a
  have w : f ≫ d = g ≫ k := by
    ext i
    change (if f i ∈ Set.range f then f a else f i) = f a
    exact if_pos (Set.mem_range_self i)
  have sep : ∀ x y, q x = q y → x ∉ Set.range f → x = y := by
    intro x y h hx
    have hd : d x = d y := by
      rw [← s.inl_desc d k w]
      exact congrArg (s.desc d k w) h
    change (if x ∈ Set.range f then f a else x) = (if y ∈ Set.range f then f a else y) at hd
    rw [if_neg hx] at hd
    split at hd
    · exact (hx ⟨a, hd.symm⟩).elim
    · exact hd
  intro x y
  constructor
  · intro h
    by_cases hx : x ∈ Set.range f
    · by_cases hy : y ∈ Set.range f
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inl (sep y x h.symm hy).symm
    · exact Or.inl (sep x y h hx)
  · rintro (rfl | ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩)
    · rfl
    · exact same i j

private lemma mapSeq (e : Exact b c F) {A X Q : B} (s : Sequence b A X Q) :
    Sequence c (F.obj A) (F.obj X) (F.obj Q) := by
  obtain ⟨i, q, hi, h⟩ := s
  refine ⟨F.map i, F.map q, e.cof hi, ?_⟩
  exact (e.pushout hi h).of_iso (Iso.refl _) (Iso.refl _)
    ((e.zero b.isZero).iso c.isZero) (Iso.refl _) (by simp) (c.isZero.eq_of_tgt _ _)
    (by simp) ((e.zero b.isZero).eq_of_src _ _)

private lemma reflectSeq (e : WaldhausenInclusion b c F) [F.Full] {A X Q : B}
    (s : Sequence c (F.obj A) (F.obj X) (F.obj Q)) : Sequence b A X Q := by
  let _ : F.Faithful := e.faithful
  obtain ⟨i, q, hi, h⟩ := s
  obtain ⟨j, rfl⟩ := F.map_surjective i
  obtain ⟨r, rfl⟩ := F.map_surjective q
  refine ⟨j, r, e.cof_of_cofiber hi ⟨Q, F.map r, h⟩, ?_⟩
  apply IsPushout.of_map_of_faithful F
  exact h.of_iso (Iso.refl _) (Iso.refl _) (c.isZero.iso (e.zero b.isZero))
    (Iso.refl _) (by simp) ((e.zero b.isZero).eq_of_tgt _ _) (by simp)
    (c.isZero.eq_of_src _ _)

private lemma baseChange {A X Y P Q : C} {i : A ⟶ X} {f : A ⟶ Y}
    {l : X ⟶ P} {r : Y ⟶ P} {q : X ⟶ Q}
    (hi : c.cof i) (h : IsPushout i (c.isZero.from_ A) q (c.isZero.to_ Q))
    (s : IsPushout i f l r) : Sequence c Y P Q := by
  have w : i ≫ q = f ≫ (c.isZero.from_ Y ≫ c.isZero.to_ Q) := by
    rw [h.w, ← Category.assoc, c.isZero.eq_from (f ≫ _)]
  let t := s.desc q (c.isZero.from_ Y ≫ c.isZero.to_ Q) w
  have ht : l ≫ t = q := s.inl_desc _ _ _
  refine ⟨r, t, c.cobase_change hi s, ?_⟩
  apply IsPushout.of_top _ (s.inr_desc _ _ w) s
  rw [ht, c.isZero.eq_from (f ≫ _)]
  exact h

private lemma splitSeq {X Y Z : C} {l : X ⟶ Z} {r : Y ⟶ Z}
    (h : IsPushout (c.isZero.to_ X) (c.isZero.to_ Y) l r) :
    Sequence c X Z Y := by
  have : IsIso (c.isZero.from_ c.zero) := c.isZero.isIso c.isZero _
  have s : IsPushout (c.isZero.to_ Y) (c.isZero.from_ c.zero) (𝟙 Y)
      (c.isZero.to_ Y) :=
    IsPushout.of_vert_isIso (by constructor; exact c.isZero.eq_of_src _ _)
  exact baseChange (c.cof_from_zero _) s h.flip

private lemma sumExists (c : Waldhausen C) (X Y : C) :
    ∃ (Z : C) (l : X ⟶ Z) (r : Y ⟶ Z),
      IsPushout (c.isZero.to_ X) (c.isZero.to_ Y) l r := by
  have := c.pushout_exists _ (c.isZero.to_ Y) (c.cof_from_zero X)
  exact ⟨_, _, _, IsPushout.of_hasPushout (c.isZero.to_ X) (c.isZero.to_ Y)⟩

private lemma stable (c : Waldhausen C) (sc : StrictlyCofinal F) (X : C) :
    ∃ (Y Z : B) (l : X ⟶ F.obj Z) (r : F.obj Y ⟶ F.obj Z),
      IsPushout (c.isZero.to_ X) (c.isZero.to_ (F.obj Y)) l r := by
  obtain ⟨Y, Z, l, r, ⟨h⟩⟩ := sc X
  exact ⟨Y, Z, l, r, IsPushout.of_is_coproduct' h c.isZero.isInitial⟩

/-- 环境范畴中对象族 D 上的加法不变量。 -/
private structure Invariant {I G : Type} [AddCommGroup G]
    (c : Waldhausen C) (D : I → C) (v : I → G) : Prop where
  weak : ∀ {X Y : I} (f : D X ⟶ D Y), c.we f → v X = v Y
  add : ∀ {A X Q : I}, Sequence c (D A) (D X) (D Q) → v X = v A + v Q

variable {G : Type} [AddCommGroup G] {v : B → G}

private lemma middle (ec : ExtensionClosed c F) {A Q : B} {X : C}
    (s : Sequence c (F.obj A) X (F.obj Q)) : ∃ Z, F.obj Z = X := by
  obtain ⟨i, q, hi, h⟩ := s
  exact ec i q hi h

/-- 两个以同一对象为首项的余纤维序列沿首项推出，保留各自的商。 -/
private lemma diamond {A X Y Q R : C} (s : Sequence c A X Q) (t : Sequence c A Y R) :
    ∃ P, Sequence c Y P Q ∧ Sequence c X P R := by
  obtain ⟨i, q, hi, h⟩ := s
  obtain ⟨j, r, hj, k⟩ := t
  have := c.pushout_exists i j hi
  have u := IsPushout.of_hasPushout i j
  exact ⟨_, baseChange hi h u, baseChange hj k u.flip⟩

private lemma presentations (c : Waldhausen C) (sc : StrictlyCofinal F) (X : C) :
    ∃ Y Z : B, Sequence c X (F.obj Z) (F.obj Y) := by
  obtain ⟨Y, Z, _, _, s⟩ := stable c sc X
  exact ⟨Y, Z, splitSeq s⟩

/-- 用 [Z] − [Y] 计算任意 X 的值。推出菱形保证它与稳定化选择无关。 -/
private lemma extendValues (ec : ExtensionClosed c F) (sc : StrictlyCofinal F)
    (hv : Invariant c F.obj v) :
    ∃ u : C → G, (∀ A, u (F.obj A) = v A) ∧
      ∀ {X : C} {Y Z : B}, Sequence c X (F.obj Z) (F.obj Y) → v Z = u X + v Y := by
  choose Y Z h using presentations c sc
  let u : C → G := fun X ↦ v (Z X) - v (Y X)
  refine ⟨u, ?_, ?_⟩
  · intro A
    exact sub_eq_iff_eq_add.mpr (hv.add (h (F.obj A)))
  · intro X Y' Z' s
    obtain ⟨P, a, b⟩ := diamond (h X) s
    obtain ⟨D, rfl⟩ := middle ec a
    have he := (hv.add a).symm.trans (hv.add b)
    change v Z' = v (Z X) - v (Y X) + v Y'
    rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
    exact he

private lemma addOldQuot (ec : ExtensionClosed c F) (sc : StrictlyCofinal F)
    (hv : Invariant c F.obj v) {u : C → G}
    (hu : ∀ {X : C} {Y Z : B}, Sequence c X (F.obj Z) (F.obj Y) → v Z = u X + v Y)
    {A X : C} {Q : B} (s : Sequence c A X (F.obj Q)) : u X = u A + v Q := by
  obtain ⟨Y, Z, t⟩ := presentations c sc A
  obtain ⟨P, a, b⟩ := diamond s t
  obtain ⟨D, rfl⟩ := middle ec a
  have he := (hu b).symm.trans (hv.add a)
  rw [hu t, add_right_comm (u A)] at he
  exact add_right_cancel he

private lemma sumSquare {X Z Y P T : C} (f : X ⟶ Z)
    {l : X ⟶ P} {r : Y ⟶ P} {l' : Z ⟶ T} {r' : Y ⟶ T}
    (s : IsPushout (c.isZero.to_ X) (c.isZero.to_ Y) l r)
    (t : IsPushout (c.isZero.to_ Z) (c.isZero.to_ Y) l' r') :
    ∃ d : P ⟶ T, l ≫ d = f ≫ l' ∧ r ≫ d = r' ∧ IsPushout l f d l' := by
  obtain ⟨d, h, k⟩ := s.exists_desc (f ≫ l') r' (c.isZero.eq_of_src _ _)
  refine ⟨d, h, k, IsPushout.of_top ?_ h s.flip⟩
  rw [k, c.isZero.eq_to (c.isZero.to_ X ≫ f)]
  exact t.flip

/-- 只需把商 Q 稳定到 B 中，将同一项加到中项就可应用上一步。 -/
private lemma addAll (sc : StrictlyCofinal F)
    {u : C → G} (res : ∀ A, u (F.obj A) = v A)
    (old : ∀ {A X : C} {Q : B}, Sequence c A X (F.obj Q) → u X = u A + v Q)
    {A X Q : C} (s : Sequence c A X Q) : u X = u A + u Q := by
  obtain ⟨i, q, hi, h⟩ := s
  obtain ⟨Y, Z, l', r', t⟩ := stable c sc Q
  obtain ⟨P, l, r, a⟩ := sumExists c X (F.obj Y)
  obtain ⟨d, _, _, sq⟩ := sumSquare q a t
  have sl : c.cof l := c.cobase_change (c.cof_from_zero _) a.flip
  have w := h.paste_horiz sq
  rw [c.isZero.eq_to (c.isZero.to_ Q ≫ l')] at w
  have e := (old (splitSeq a)).symm.trans (old ⟨i ≫ l, d, c.cof_comp _ _ hi sl, w⟩)
  have ez := old (splitSeq t)
  rw [← res Z] at e
  rw [ez, ← add_assoc] at e
  exact add_right_cancel e

private lemma weakFromOld (ec : ExtensionClosed c F) (sc : StrictlyCofinal F)
    (hv : Invariant c F.obj v) {u : C → G} (res : ∀ A, u (F.obj A) = v A)
    (old : ∀ {A X : C} {Q : B}, Sequence c A X (F.obj Q) → u X = u A + v Q)
    {A : B} {X : C} (f : F.obj A ⟶ X) (hf : c.we f) : u (F.obj A) = u X := by
  obtain ⟨Y, Z, l', r', t⟩ := stable c sc X
  obtain ⟨P, l, r, s⟩ := sumExists c (F.obj A) (F.obj Y)
  obtain ⟨D, rfl⟩ := middle ec (splitSeq s)
  obtain ⟨d, h, k, _⟩ := sumSquare f s t
  have wd := c.gluing (𝟙 c.zero) f (𝟙 (F.obj Y)) d
    (c.cof_from_zero _) (c.cof_from_zero _) s t (c.isZero.eq_of_src _ _)
    (c.isZero.eq_of_src _ _) h (by rw [k, Category.id_comp])
    (c.we_iso _ inferInstance) hf (c.we_iso _ inferInstance)
  have e := (old (splitSeq s)).symm
  rw [res D, hv.weak d wd, ← res Z, old (splitSeq t)] at e
  exact add_right_cancel e

private lemma extendInvariant (ec : ExtensionClosed c F) (sc : StrictlyCofinal F)
    (hv : Invariant c F.obj v) :
    ∃ u : C → G, (∀ A, u (F.obj A) = v A) ∧ Invariant c id u := by
  obtain ⟨u, res, hu⟩ := extendValues ec sc hv
  have old : ∀ {A X : C} {Q : B}, Sequence c A X (F.obj Q) → u X = u A + v Q :=
    fun {_ _ _} s ↦ addOldQuot ec sc hv hu s
  refine ⟨u, res, ?_, fun {_ _ _} s ↦ addAll sc res old s⟩
  intro X Y f hf
  obtain ⟨V, Z, i, q, hi, h⟩ := presentations c sc X
  have := c.pushout_exists i f hi
  have a := IsPushout.of_hasPushout i f
  have wi : c.we (pushout.inl i f) := c.gluing (𝟙 X) (𝟙 (F.obj Z)) f _
    hi hi (IsPushout.of_id_snd (f := i)) a
    (by simp) (by simp) (by simp) (by simpa using a.w)
    (c.we_iso _ inferInstance) (c.we_iso _ inferInstance) hf
  have e := weakFromOld ec sc hv res old _ wi
  rw [old (Q := V) ⟨i, q, hi, h⟩, old (baseChange hi h a)] at e
  exact add_right_cancel e

/-- 对任意对象族，映射在关系子群上为零恰好等价于尊重两类胞腔关系。 -/
private lemma kills_iff {I H : Type} [AddCommGroup H] (c : Waldhausen C)
    (D : I → C) (w : I → G) (ψ : G →+ H) :
    AddSubgroup.closure (relations c D w) ≤ ψ.ker ↔ Invariant c D (fun X ↦ ψ (w X)) := by
  rw [AddSubgroup.closure_le]
  constructor
  · intro h
    constructor
    · intro X Y f hf
      have e : ψ (w X - w Y) = 0 := h (Or.inl ⟨X, Y, f, hf, rfl⟩)
      exact sub_eq_zero.mp ((map_sub ψ _ _).symm.trans e)
    · intro A X Q s
      have e : ψ (w X - (w A + w Q)) = 0 := h (Or.inr ⟨A, X, Q, s, rfl⟩)
      rwa [map_sub, map_add, sub_eq_zero] at e
  · intro h z hz
    change ψ z = 0
    rcases hz with ⟨X, Y, f, hf, rfl⟩ | ⟨A, X, Q, s, rfl⟩
    · rw [map_sub, sub_eq_zero]
      exact h.weak f hf
    · rw [map_sub, map_add, sub_eq_zero]
      exact h.add s

private lemma classes (c : Waldhausen C) : Invariant c id (objClass c) := by
  apply (kills_iff c id FreeAbelianGroup.of (QuotientAddGroup.mk' (relSub c))).mp
  rw [QuotientAddGroup.ker_mk']
  exact le_rfl

private lemma descend {u : C → G} (h : Invariant c id u) :
    ∃ ψ : K₀ c →+ G, ∀ X, ψ (objClass c X) = u X := by
  let g := FreeAbelianGroup.lift u
  have kle : relSub c ≤ g.ker := by
    apply (kills_iff c id FreeAbelianGroup.of g).mpr
    simpa only [g, FreeAbelianGroup.lift_apply_of] using h
  refine ⟨QuotientAddGroup.lift _ g kle, fun X ↦ ?_⟩
  exact FreeAbelianGroup.lift_apply_of u X

private lemma hom_ext {H : Type} [AddGroup H] {φ ψ : K₀ c →+ H} (h : ∀ X, φ (objClass c X) = ψ (objClass c X)) :
    φ = ψ := by
  apply QuotientAddGroup.addMonoidHom_ext (relSub c)
  apply AddMonoidHom.ext
  intro x
  induction x using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero, map_zero]
  | of X => exact h X
  | neg _ ih => rw [map_neg, map_neg, ih]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private lemma induced (e : Exact b c F) :
    ∃ φ : K₀ b →+ K₀ c, ∀ A, φ (objClass b A) = objClass c (F.obj A) := by
  apply descend (u := fun A ↦ objClass c (F.obj A))
  exact ⟨fun {_ _} f h ↦ (classes c).weak (F.map f) (e.we h),
         fun {_ _ _} s ↦ (classes c).add (mapSeq e s)⟩

private lemma onto (sc : StrictlyCofinal F) (φ : K₀ b →+ K₀ c)
    (hφ : ∀ A, φ (objClass b A) = objClass c (F.obj A)) : Function.Surjective φ := by
  let π := QuotientAddGroup.mk' φ.range
  have h : π = 0 := by
    apply hom_ext
    intro X
    obtain ⟨Y, Z, s⟩ := presentations c sc X
    apply (QuotientAddGroup.eq_zero_iff (N := φ.range) (objClass c X)).mpr
    refine ⟨objClass b Z - objClass b Y, ?_⟩
    rw [map_sub, hφ, hφ, sub_eq_iff_eq_add]
    exact (classes c).add s
  intro x
  exact (QuotientAddGroup.eq_zero_iff (N := φ.range) x).mp (DFunLike.congr_fun h x)

private lemma kernel (ec : ExtensionClosed c F) (sc : StrictlyCofinal F)
    (φ : K₀ b →+ K₀ c) (hφ : ∀ A, φ (objClass b A) = objClass c (F.obj A)) :
    φ.ker = AddSubgroup.closure (relations c F.obj (objClass b)) := by
  let N := AddSubgroup.closure (relations c F.obj (objClass b))
  let π := QuotientAddGroup.mk' N
  have hv : Invariant c F.obj (fun A ↦ π (objClass b A)) := by
    apply (kills_iff c F.obj (objClass b) π).mp
    rw [show π.ker = N from QuotientAddGroup.ker_mk' N]
  obtain ⟨u, res, hu⟩ := extendInvariant ec sc hv
  obtain ⟨ψ, hψ⟩ := descend hu
  have factor : ψ.comp φ = π := by
    apply hom_ext
    intro A
    rw [AddMonoidHom.comp_apply, hφ, hψ, res]
  apply le_antisymm
  · intro x hx
    change φ x = 0 at hx
    apply (QuotientAddGroup.eq_zero_iff (N := N) x).mp
    change π x = 0
    rw [← factor, AddMonoidHom.comp_apply, hx, map_zero]
  · apply (kills_iff c F.obj (objClass b) φ).mpr
    simp only [hφ]
    exact ⟨fun {_ _} f hf ↦ (classes c).weak f hf,
           fun {_ _ _} s ↦ (classes c).add s⟩

private lemma full_ker (e : WaldhausenInclusion b c F) [F.Full] :
    AddSubgroup.closure (relations c F.obj (objClass b)) = ⊥ := by
  have h : Invariant c F.obj (objClass b) := by
    constructor
    · intro X Y f hf
      obtain ⟨g, rfl⟩ := F.map_surjective f
      exact (classes b).weak g (e.reflects_we hf)
    · intro A X Q s
      exact (classes b).add (reflectSeq e s)
  have h' := (kills_iff c F.obj (objClass b) (AddMonoidHom.id (K₀ b))).mpr h
  simpa using h'

/- 在 S₂ 的六个区间上构造余纤维序列。在 S₁ 的两个连续切片上构造弱等价。
两个构造都只需要下列四种位置。 -/
noncomputable section

private inductive Posn where
  | z | a | x | q
  deriving DecidableEq

namespace Posn

variable {Z A X Q : C}

private def obj (Z A X Q : C) (j : Posn) : C :=
  match j with
  | .z => Z
  | .a => A
  | .x => X
  | .q => Q

private def mor (hz : IsZero Z) (i : A ⟶ X) (p : X ⟶ Q)
    (j k : Posn) : obj Z A X Q j ⟶ obj Z A X Q k :=
  match j, k with
  | .a, .a => 𝟙 A
  | .x, .x => 𝟙 X
  | .q, .q => 𝟙 Q
  | .z, .z => 𝟙 Z
  | .a, .x => i
  | .x, .q => p
  | _, _ => hz.from_ _ ≫ hz.to_ _

private abbrev good (j k l : Posn) : Prop :=
  j = z ∨ l = z ∨ j = k ∨ k = l ∨ (j = a ∧ l = q)

private lemma mor_id (hz : IsZero Z) (i : A ⟶ X) (p : X ⟶ Q) (j : Posn) :
    mor hz i p j j = 𝟙 _ := by cases j <;> rfl

private lemma mor_comp (hz : IsZero Z) (i : A ⟶ X) (p : X ⟶ Q)
    (w : i ≫ p = hz.from_ _ ≫ hz.to_ _) {j k l : Posn} (h : good j k l) :
    mor hz i p j l = mor hz i p j k ≫ mor hz i p k l := by
  rcases h with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
  · exact hz.eq_of_src _ _
  · exact hz.eq_of_tgt _ _
  · rw [mor_id, Category.id_comp]
  · rw [mor_id, Category.comp_id]
  · cases k
    · change hz.from_ A ≫ hz.to_ Q = (hz.from_ A ≫ hz.to_ Z) ≫ (hz.from_ Z ≫ hz.to_ Q)
      rw [hz.eq_from (_ ≫ hz.to_ Z), hz.eq_to (hz.from_ Z ≫ _)]
    · rw [mor_id, Category.id_comp]
    · exact w.symm
    · rw [mor_id, Category.comp_id]

private def diagram {D : Type} [SmallCategory D] (hz : IsZero Z)
    (i : A ⟶ X) (p : X ⟶ Q) (w : i ≫ p = hz.from_ _ ≫ hz.to_ _)
    (idx : D → Posn) (hc : ∀ {d e f : D}, (d ⟶ e) → (e ⟶ f) → good (idx d) (idx e) (idx f)) :
    D ⥤ C where
  obj d := obj Z A X Q (idx d)
  map {d e} _ := mor hz i p (idx d) (idx e)
  map_id d := mor_id hz i p (idx d)
  map_comp u v := mor_comp hz i p w (hc u v)

private def row (i j : Fin 3) : Posn :=
  if i = 0 ∧ j = 1 then a else if i = 0 ∧ j = 2 then x else if i = 1 ∧ j = 2 then q else z

private def col (i j s : Fin 2) : Posn :=
  if i = j then z else if s = 0 then a else x

set_option maxRecDepth 4096 in
private lemma row_good : ∀ i j k l r s : Fin 3, i ≤ j → k ≤ l → r ≤ s →
    i ≤ k → j ≤ l → k ≤ r → l ≤ s → good (row i j) (row k l) (row r s) := by decide

set_option maxRecDepth 4096 in
private lemma col_good : ∀ i j k l r s u v t : Fin 2, i ≤ j → k ≤ l → r ≤ s →
    i ≤ k → j ≤ l → k ≤ r → l ≤ s → u ≤ v → v ≤ t →
    good (col i j u) (col k l v) (col r s t) := by decide

private def triangle (hz : IsZero Z) (i : A ⟶ X) (p : X ⟶ Q)
    (w : i ≫ p = hz.from_ _ ≫ hz.to_ _) : DiagramIndex ⦋2⦌ ⥤ C :=
  diagram hz i p w (fun d ↦ row d.1.left d.1.right)
    (fun {d e f} u v ↦ row_good _ _ _ _ _ _ (leOfHom d.1.hom) (leOfHom e.1.hom)
      (leOfHom f.1.hom) (leOfHom u.1.left) (leOfHom u.1.right)
      (leOfHom v.1.left) (leOfHom v.1.right))

private def arrow (hz : IsZero Z) (i : A ⟶ X) : DiagramIndex ⦋1⦌ ⥤ C :=
  diagram hz i (hz.from_ X) (hz.eq_of_tgt _ _) (fun d ↦ col d.1.left d.1.right d.2)
    (fun {d e f} u v ↦ col_good _ _ _ _ _ _ _ _ _ (leOfHom d.1.hom) (leOfHom e.1.hom)
      (leOfHom f.1.hom) (leOfHom u.1.left) (leOfHom u.1.right)
      (leOfHom v.1.left) (leOfHom v.1.right) (leOfHom u.2) (leOfHom v.2))

private instance diagram_thin {n : SimplexCategory} (d e : DiagramIndex n) :
    Subsingleton (d ⟶ e) := by
  constructor
  intro a b
  ext <;> exact Subsingleton.elim _ _


private lemma cofZero (c : Waldhausen C) {D E : C} (hD : IsZero D) (f : D ⟶ E) :
    c.cof f := by
  rw [hD.eq_of_src f ((hD.iso c.isZero).hom ≫ c.isZero.to_ E)]
  exact c.cof_comp _ _ (c.cof_iso _ inferInstance) (c.cof_from_zero _)

private lemma fill {n : SimplexCategory} {D : DiagramIndex n ⥤ C}
    (hz : IsZero Z) (hd : ∀ i s, D.obj (atInterval (le_refl i) s) = Z)
    (hc : ∀ {i j k s : OMA.S_mo_23515_c2.Ordinal n} (u : i < j) (v : j < k),
      c.cof (D.map (step (hij := u.le) (hkl := u.le.trans v.le) le_rfl v.le (le_refl s))) ∧
      IsPushout
        (D.map (step (hij := u.le) (hkl := u.le.trans v.le) le_rfl v.le (le_refl s)))
        (D.map (step (hij := u.le) (hkl := le_refl j) u.le le_rfl (le_refl s)))
        (D.map (step (hij := u.le.trans v.le) (hkl := v.le) u.le le_rfl (le_refl s)))
        (D.map (step (hij := le_refl j) (hkl := v.le) le_rfl v.le (le_refl s))))
    (hw : ∀ {i j s t : OMA.S_mo_23515_c2.Ordinal n} (u : i ≤ j) (v : s ≤ t),
      c.we (D.map (step (hij := u) (hkl := u) le_rfl le_rfl v))) :
    IsWaldhausenDiagram c Z D := by
  have endo {d : DiagramIndex n} (f : d ⟶ d) : IsIso (D.map f) := by
    rw [Subsingleton.elim f (𝟙 d)]
    infer_instance

  refine ⟨hd, ?_, ?_, hw⟩
  · intro i j k s u v
    rcases u.eq_or_lt with rfl | u
    · exact cofZero c (by rw [hd]; exact hz) _
    rcases v.eq_or_lt with rfl | v
    · exact c.cof_iso _ (endo _)
    exact (hc (s := s) u v).1
  · intro i j k s u v
    have sq : CommSq
        (D.map (step (hij := u) (hkl := u.trans v) le_rfl v (le_refl s)))
        (D.map (step (hij := u) (hkl := le_refl j) u le_rfl (le_refl s)))
        (D.map (step (hij := u.trans v) (hkl := v) u le_rfl (le_refl s)))
        (D.map (step (hij := le_refl j) (hkl := v) le_rfl v (le_refl s))) := by
      constructor
      rw [← D.map_comp, ← D.map_comp]
      exact congrArg D.map (Subsingleton.elim _ _)
    rcases u.eq_or_lt with rfl | u
    · apply IsPushout.of_vert_isIso sq
    rcases v.eq_or_lt with rfl | v
    · apply IsPushout.of_horiz_isIso sq
    exact (hc (s := s) u v).2

private lemma triangle_ok (hz : IsZero Z) {i : A ⟶ X} {p : X ⟶ Q}
    (hi : c.cof i) (s : IsPushout i (hz.from_ A) p (hz.to_ Q)) :
    IsWaldhausenDiagram c Z (triangle hz i p s.w) := by
  apply fill hz
  · intro j t
    change Fin 3 at j
    fin_cases j <;> rfl
  · intro j k l t u v
    change Fin 3 at j k l
    have dims : ∀ a b d : Fin 3, a < b → b < d → a = 0 ∧ b = 1 ∧ d = 2 := by decide
    obtain ⟨rfl, rfl, rfl⟩ := dims j k l u v
    refine ⟨hi, ?_⟩
    change IsPushout i (hz.from_ A ≫ hz.to_ Z) p (hz.from_ Z ≫ hz.to_ Q)
    rw [hz.eq_from (_ ≫ _), hz.eq_to (_ ≫ _)]
    exact s
  · intro j k t u h g
    change c.we (mor hz i p (row j k) (row j k))
    rw [mor_id]
    exact c.we_iso _ inferInstance

private lemma arrow_ok (hz : IsZero Z) {i : A ⟶ X} (hi : c.we i) :
    IsWaldhausenDiagram c Z (arrow hz i) := by
  apply fill hz
  · intro j t
    change Fin 2 at j
    fin_cases j <;> rfl
  · intro j k l t u v
    change Fin 2 at j k l
    exact False.elim ((by decide : ∀ a b d : Fin 2, a < b → b < d → False) j k l u v)
  · intro j k t u h g
    change Fin 2 at j k t u
    change c.we (mor hz i (hz.from_ X) (col j k t) (col j k u))
    rcases h.eq_or_lt with rfl | h
    · have d : ∀ j s : Fin 2, col j j s = z := by decide
      rw [d, d, mor_id]
      exact c.we_iso _ inferInstance
    rcases g.eq_or_lt with rfl | g
    · rw [mor_id]
      exact c.we_iso _ inferInstance
    have dims : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
    obtain ⟨rfl, rfl⟩ := dims j k h
    obtain ⟨rfl, rfl⟩ := dims t u g
    exact hi

end Posn

variable {Z : C}

private def pointEdge (c : Waldhausen C) (hz : IsZero Z) (X : C) : (wS c Z) _⦋1⦌ :=
  ⟨Posn.arrow hz (𝟙 X), Posn.arrow_ok hz (c.we_iso _ inferInstance)⟩

private def entry (e : (wS c Z) _⦋1⦌) (t : Fin 2) :=
  e.val.obj (atInterval (n := ⦋1⦌) (i := 0) (j := 1) (by decide) t)

private lemma allZero {n : SimplexCategoryᵒᵖ} (hz : IsZero Z)
    {a b : (wS c Z).obj n} (ha : ∀ d, a.val.obj d = Z) (hb : ∀ d, b.val.obj d = Z) :
    a = b := by
  apply Subtype.ext
  refine CategoryTheory.Functor.ext (fun d ↦ (ha d).trans (hb d).symm) ?_
  intro d e f
  exact (show IsZero (a.val.obj d) by rw [ha]; exact hz).eq_of_src _ _

private lemma vertex (c : Waldhausen C) (hz : IsZero Z) : Subsingleton ((wS c Z) _⦋0⦌) := by
  have h (a : (wS c Z) _⦋0⦌) (d : DiagramIndex ⦋0⦌) : a.val.obj d = Z := by
    rcases d with ⟨d, t⟩
    obtain ⟨i, j, g, rfl⟩ := Arrow.mk_surjective d
    have : i = j := Subsingleton.elim (α := Fin 1) i j
    subst j
    rw [Subsingleton.elim g (homOfLE (le_refl i))]
    exact a.property.zero i t
  exact ⟨fun a b ↦ allZero hz (h a) (h b)⟩

/-- 沿 S 方向和弱等价方向分别限制。 -/
private def rect {m n : SimplexCategory} (e : (wS c Z).obj (op n)) (f g : m ⟶ n) :
    (wS c Z).obj (op m) :=
  ⟨((ordinalMap f).mapArrow.prod (ordinalMap g)) ⋙ e.val,
    { zero := fun i s ↦ e.property.zero (f.toOrderHom i) (g.toOrderHom s)
      cof := fun {_ _ _ s} u v ↦ e.property.cof (s := g.toOrderHom s)
        (f.toOrderHom.monotone u) (f.toOrderHom.monotone v)
      quotient := fun {_ _ _ s} u v ↦ e.property.quotient (s := g.toOrderHom s)
        (f.toOrderHom.monotone u) (f.toOrderHom.monotone v)
      vertical := fun u v ↦ e.property.vertical (f.toOrderHom.monotone u)
        (g.toOrderHom.monotone v) }⟩

private lemma rectFace (e : (wS c Z) _⦋1⦌) (f g : ⦋2⦌ ⟶ ⦋1⦌) (i : Fin 3) :
    (wS c Z).δ i (rect e f g) = rect e (SimplexCategory.δ i ≫ f) (SimplexCategory.δ i ≫ g) :=
  rfl

private abbrev slice (e : (wS c Z) _⦋1⦌) (s : Fin 2) :=
  rect e (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋1⦌ s)

private def pureEdge (c : Waldhausen C) (hz : IsZero Z) (X : C) :=
  slice (pointEdge c hz X) 0

private lemma classify (d : Arrow (OMA.S_mo_23515_c2.Ordinal ⦋1⦌)) :
    (∃ i, d = interval (n := ⦋1⦌) (le_refl i)) ∨
    d = interval (n := ⦋1⦌) (i := 0) (j := 1) (by decide) := by
  obtain ⟨i, j, g, rfl⟩ := Arrow.mk_surjective d
  rcases (leOfHom g).eq_or_lt with rfl | h
  · left
    exact ⟨i, congrArg Arrow.mk (Subsingleton.elim _ _)⟩
  · right
    obtain ⟨rfl, rfl⟩ := (by decide : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1) i j h
    exact congrArg Arrow.mk (Subsingleton.elim _ _)

private lemma slice_eq (hz : IsZero Z) (e : (wS c Z) _⦋1⦌) (s : Fin 2) :
    slice e s = pureEdge c hz (entry e s) := by
  let a := slice e s
  let b := pureEdge c hz (entry e s)
  have h (d : DiagramIndex ⦋1⦌) : a.val.obj d = b.val.obj d := by
    rcases d with ⟨d,t⟩
    rcases classify d with ⟨i,rfl⟩ | rfl
    · exact (a.property.zero i t).trans (b.property.zero i t).symm
    · rfl
  apply Subtype.ext
  refine CategoryTheory.Functor.ext h ?_
  rintro ⟨d,t⟩ ⟨d',t'⟩ f
  rcases classify d with ⟨i,rfl⟩ | rfl
  · exact (hz.of_iso (eqToIso (a.property.zero i t))).eq_of_src _ _
  rcases classify d' with ⟨j,rfl⟩ | rfl
  · exact (hz.of_iso (eqToIso (a.property.zero j t'))).eq_of_tgt _ _
  have one (x : (wS c Z) _⦋1⦌) (u : Fin 2) :
      (slice x u).val.map f = 𝟙 (entry x u) := by
    let D := (ordinalMap (𝟙 ⦋1⦌)).mapArrow.prod (ordinalMap (SimplexCategory.const ⦋1⦌ ⦋1⦌ u))
    change x.val.map (D.map f) = 𝟙 (entry x u)
    rw [Subsingleton.elim (D.map f)
      (𝟙 (atInterval (n := ⦋1⦌) (i := 0) (j := 1) (by decide) u))]
    exact x.val.map_id _
  unfold pureEdge
  rw [one, one]
  change 𝟙 (entry e s) = eqToHom (rfl : entry e s = entry e s) ≫
    𝟙 (entry e s) ≫ eqToHom (rfl : entry e s = entry e s)
  simp

variable {H : Type} [AddGroup H] {w : (wS c Z) _⦋1⦌ → H}

private lemma vanishes (hw : EdgeLaw (wS c Z) w) (hz : IsZero Z)
    (e : (wS c Z) _⦋1⦌) (t : Fin 2) :
    w (rect e (SimplexCategory.const ⦋1⦌ ⦋1⦌ t) (𝟙 _)) = 0 := by
  let f := SimplexCategory.const ⦋1⦌ ⦋1⦌ t
  let a := rect e f (𝟙 _)
  let b := rect e (SimplexCategory.const ⦋2⦌ ⦋1⦌ t) (SimplexCategory.σ 0)
  have he (j : Fin 3) : (wS c Z).δ j b = a := by
    apply allZero hz
    · intro d
      exact e.property.zero t _
    · intro d
      exact e.property.zero t _
  have h := hw b
  rw [he, he, he] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

open SimplexCategory in
private lemma weight (hw : EdgeLaw (wS c Z) w) (hz : IsZero Z)
    (e : (wS c Z) _⦋1⦌) (s : Fin 2) :
    w e = w (pureEdge c hz (entry e s)) := by
  rw [← slice_eq hz]
  have hid : rect e (𝟙 _) (𝟙 _) = e := rfl
  fin_cases s
  · have h := hw (rect e (σ 1) (σ 0))
    rw [rectFace, rectFace, rectFace,
        show δ 1 ≫ σ 1 = 𝟙 ⦋1⦌ by decide,
        show δ 1 ≫ σ 0 = 𝟙 ⦋1⦌ by decide,
        show δ 2 ≫ σ 1 = 𝟙 ⦋1⦌ by decide,
        show δ 2 ≫ σ 0 = const ⦋1⦌ ⦋1⦌ 0 by decide,
        show δ 0 ≫ σ 1 = const ⦋1⦌ ⦋1⦌ 1 by decide,
        show δ 0 ≫ σ 0 = 𝟙 ⦋1⦌ by decide, hid, vanishes hw hz, add_zero] at h
    exact h
  · have h := hw (rect e (σ 0) (σ 1))
    rw [rectFace, rectFace, rectFace,
        show δ 1 ≫ σ 0 = 𝟙 ⦋1⦌ by decide,
        show δ 1 ≫ σ 1 = 𝟙 ⦋1⦌ by decide,
        show δ 2 ≫ σ 0 = const ⦋1⦌ ⦋1⦌ 0 by decide,
        show δ 2 ≫ σ 1 = 𝟙 ⦋1⦌ by decide,
        show δ 0 ≫ σ 0 = 𝟙 ⦋1⦌ by decide,
        show δ 0 ≫ σ 1 = const ⦋1⦌ ⦋1⦌ 1 by decide,
        hid, vanishes hw hz, zero_add] at h
    exact h

private lemma label_law (c : Waldhausen C) (hz : IsZero Z) :
    EdgeLaw (wS c Z) (label c Z) := by
  intro t
  let X (i j : Fin 3) (h : i ≤ j) (s : Fin 3) :=
    t.val.obj (atInterval (n := ⦋2⦌) h s)
  have h₀₁ : (0 : Fin 3) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 3) ≤ 2 := by decide
  have s : Sequence c (X 0 1 h₀₁ 0) (X 0 2 (h₀₁.trans h₁₂) 0) (X 1 2 h₁₂ 0) := by
    have h := t.property.quotient (s := 0) h₀₁ h₁₂
    have zero := hz.of_iso (eqToIso (t.property.zero 1 0))
    refine ⟨_, t.val.map (step (n := ⦋2⦌) (hij := h₀₁.trans h₁₂)
      (hkl := h₁₂) h₀₁ le_rfl (le_refl 0)), t.property.cof (s := 0) h₀₁ h₁₂, ?_⟩
    exact h.of_iso (Iso.refl _) (Iso.refl _) (zero.iso c.isZero) (Iso.refl _)
      (by simp) (c.isZero.eq_of_tgt _ _) (by simp) (zero.eq_of_src _ _)
  have eq : objClass c (X 1 2 h₁₂ 0) = objClass c (X 1 2 h₁₂ 1) :=
    (classes c).weak _ (t.property.vertical h₁₂ h₀₁)
  exact ((classes c).add s).trans (congrArg (objClass c (X 0 1 h₀₁ 0) + ·) eq)

private lemma edge_we (hw : EdgeLaw (wS c Z) w) (hz : IsZero Z)
    {A X : C} (i : A ⟶ X) (hi : c.we i) :
    w (pureEdge c hz A) = w (pureEdge c hz X) := by
  let e : (wS c Z) _⦋1⦌ := ⟨Posn.arrow hz i, Posn.arrow_ok hz hi⟩
  exact (weight hw hz e 0).symm.trans (weight hw hz e 1)

private lemma edge_add (hw : EdgeLaw (wS c Z) w) (hz : IsZero Z)
    {A X Q : C} (s : Sequence c A X Q) :
    w (pureEdge c hz X) = w (pureEdge c hz A) + w (pureEdge c hz Q) := by
  obtain ⟨i, p, hi, h⟩ := s
  have q : IsPushout i (hz.from_ A) p (hz.to_ Q) :=
    h.of_iso (Iso.refl _) (Iso.refl _) (c.isZero.iso hz) (Iso.refl _)
      (by simp) (hz.eq_of_tgt _ _) (by simp) (c.isZero.eq_of_src _ _)
  let t : (wS c Z) _⦋2⦌ := ⟨_, Posn.triangle_ok hz hi q⟩
  have law := hw t
  rw [weight hw hz _ 0, weight hw hz ((wS c Z).δ 2 t) 0,
    weight hw hz ((wS c Z).δ 0 t) 0] at law
  exact law

private lemma present (c : Waldhausen C) (hz : IsZero Z) :
    PresentsLoops (wS c Z) (label c Z) := by
  refine ⟨zero_diagram c Z _, vertex c hz, label_law c hz, ?_⟩
  intro H _ w hw
  let g := fun X ↦ w (pureEdge c hz X)
  let L := AddSubgroup.closure (Set.range g)
  have comm : IsAddCommutative L := by
    apply AddSubgroup.isAddCommutative_closure
    rintro _ ⟨A, rfl⟩ _ ⟨X, rfl⟩
    obtain ⟨_, _, _, t⟩ := sumExists c A X
    exact (edge_add hw hz (splitSeq t)).symm.trans (edge_add hw hz (splitSeq t.flip))
  let _ : AddCommGroup L := { L.toAddGroup with add_comm := isAddCommutative_iff.mp comm }
  let u : C → L := fun X ↦ ⟨g X, AddSubgroup.subset_closure (Set.mem_range_self X)⟩
  have v : Invariant c id u := by
    constructor
    · intro A X i hi
      exact Subtype.ext (edge_we hw hz i hi)
    · intro A X Q s
      exact Subtype.ext (edge_add hw hz s)
  obtain ⟨ψ, hψ⟩ := descend v
  let φ := L.subtype.comp ψ
  have hφ (a : (wS c Z) _⦋1⦌) : φ (label c Z a) = w a := by
    change L.subtype (ψ (objClass c (entry a 0))) = w a
    rw [hψ]
    exact (weight hw hz a 0).symm
  refine ⟨φ, hφ, ?_⟩
  intro χ hχ
  apply hom_ext
  intro X
  exact (hχ (pointEdge c hz X)).trans (hφ (pointEdge c hz X)).symm

private lemma relative (e : WaldhausenInclusion b c F)
    (φ : K₀ b →+ K₀ c) (hφ : ∀ A, φ (objClass b A) = objClass c (F.obj A))
    (sur : Function.Surjective φ) :
    RelativeModel (wSMap e.toExact) := by
  let f := wSMap e.toExact
  let g := terminal.from (wS b b.zero)
  let q := pushout.inl f g
  let p := pushout.inr f g
  have s : IsPushout f g q p := IsPushout.of_hasPushout f g
  have collapsed (n : SimplexCategoryᵒᵖ) :
      Function.Surjective (q.app n) ∧ ∀ x y, q.app n x = q.app n y ↔
        x = y ∨ (x ∈ Set.range (f.app n) ∧ y ∈ Set.range (f.app n)) := by
    let _ : Nonempty ((wS b b.zero).obj n) := zero_diagram b b.zero n
    let _ : Unique ((⊤_ SSet.{0}).obj n) := Types.isTerminalEquivUnique _
      (terminalIsTerminal.isTerminalObj ((evaluation _ _).obj n) (⊤_ SSet.{0}))
    exact collapse (s.app n)
  refine ⟨diagram_mono e, _, q, p, s, s.map SSet.toTop, ?_, ?_, ?_, collapsed⟩
  · obtain ⟨a⟩ := zero_diagram c (F.obj b.zero) (op ⦋0⦌)
    exact ⟨q.app _ a⟩
  · constructor
    intro x y
    obtain ⟨a, rfl⟩ := (collapsed _).1 x
    obtain ⟨d, rfl⟩ := (collapsed _).1 y
    exact congrArg (q.app _) ((vertex c (e.zero b.isZero)).elim a d)
  intro H _ w hw
  let v := fun a ↦ w (q.app (op ⦋1⦌) a)
  have hv : EdgeLaw (wS c (F.obj b.zero)) v := by
    intro t
    unfold v
    rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, SSet.δ_naturality_apply]
    exact hw _
  have onB (x : (wS b b.zero) _⦋1⦌) : v (f.app _ x) = 0 := by
    have same (y : (wS b b.zero) _⦋1⦌) : v (f.app _ y) = v (f.app _ x) :=
      congrArg w (((collapsed _).2 _ _).mpr (Or.inr ⟨⟨y, rfl⟩, ⟨x, rfl⟩⟩))
    obtain ⟨t⟩ := zero_diagram b b.zero (op ⦋2⦌)
    have h := hv (f.app _ t)
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply,
        same ((wS b b.zero).δ 1 t), same ((wS b b.zero).δ 2 t),
        same ((wS b b.zero).δ 0 t)] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  obtain ⟨ψ, hψ, _⟩ := (present c (e.zero b.isZero)).2.2.2 H v hv
  have hz : ψ.comp φ = 0 := by
    apply hom_ext
    intro X
    rw [AddMonoidHom.comp_apply, hφ]
    let a := pointEdge b b.isZero X
    exact (hψ (f.app _ a)).trans (onB a)
  intro a
  obtain ⟨x, rfl⟩ := (collapsed _).1 a
  change v x = 0
  rw [← hψ]
  obtain ⟨y, hy⟩ := sur (label c (F.obj b.zero) x)
  rw [← hy]
  exact DFunLike.congr_fun hz y

end

end CofinalProof

open CofinalProof

theorem OMA.solution : type_of% @OMA.S_mo_23515_c2.main := by
  intro B C _ _ b c F e ec sc
  obtain ⟨φ, hφ⟩ := induced e.toExact
  have sur := onto sc φ hφ
  have ker := kernel ec sc φ hφ
  refine ⟨relative e φ hφ sur, present b b.isZero, present c (e.zero b.isZero),
    φ, hφ, fun a ↦ hφ (entry a 0), sur, ker, fun h ↦ ⟨?_, sur⟩⟩
  exact (AddMonoidHom.ker_eq_bot_iff φ).mp (ker.trans (full_ker e))
