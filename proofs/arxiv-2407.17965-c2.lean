import OMAStatements.S_arxiv_2407_17965_c2
import Mathlib

namespace PfWild
open CategoryTheory OMA.S_arxiv_2407_17965_c2

variable {K : Type} [Field K] {P : Type} [PartialOrder P] {M M' M'' : Type} [AddCommGroup M] [Module K M]
  [AddCommGroup M'] [Module K M'] [AddCommGroup M''] [Module K M'']

lemma five_map {x y : Module.End K M} {x' y' : Module.End K M'} {f : M →ₗ[K] M'} (h : Intertwines x y x' y' f)
    (i : Fin 5) : five x y i ≤ (five x' y' i).comap (f.prodMap f) := by
  intro w hw
  rw [Submodule.mem_comap]
  fin_cases i
  · have h1 : w.2 = 0 := hw
    change f w.2 = 0
    rw [h1, map_zero]
  · have h1 : w.1 = 0 := hw
    change f w.1 = 0
    rw [h1, map_zero]
  · have h1 : w.2 - w.1 = 0 := hw
    change f w.2 - f w.1 = 0
    rw [← map_sub, h1, map_zero]
  · have h1 : w.2 - x w.1 = 0 := hw
    change f w.2 - x' (f w.1) = 0
    rw [← h.1, ← map_sub, h1, map_zero]
  · have h1 : w.2 - y w.1 = 0 := hw
    change f w.2 - y' (f w.1) = 0
    rw [← h.2, ← map_sub, h1, map_zero]

lemma space_map (a : Fin 5 → P) (t : P) {x y : Module.End K M} {x' y' : Module.End K M'} {f : M →ₗ[K] M'}
    (h : Intertwines x y x' y' f) (p : P) : space a t x y p ≤ (space a t x' y' p).comap (f.prodMap f) := by
  unfold space
  split_ifs
  · exact fun _ _ => trivial
  · refine iSup_le fun i => iSup_le fun hi => (five_map h i).trans (Submodule.comap_mono ?_)
    exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  · exact bot_le

open Classical in
lemma rep_map (a : Fin 5 → P) (t : P) (x y : Module.End K M) {p q : P} (h : p ⟶ q) (hq : q ≤ t)
    (w : space a t x y p) : (((rep a t x y).map h).hom w : space a t x y q).1 = w.1 := by
  change (if q ≤ t then (space a t x y p).subtype else 0) w = w.1
  rw [if_pos hq]; rfl

open Classical in
lemma rep_map_zero (a : Fin 5 → P) (t : P) (x y : Module.End K M) {p q : P} (h : p ⟶ q) (hq : ¬ q ≤ t)
    (w : space a t x y p) : (((rep a t x y).map h).hom w : space a t x y q).1 = 0 := by
  change (if q ≤ t then (space a t x y p).subtype else 0) w = 0
  rw [if_neg hq]; rfl

/-- The morphism induced by an intertwiner. -/
noncomputable def ind (a : Fin 5 → P) (t : P) {x y : Module.End K M} {x' y' : Module.End K M'} {f : M →ₗ[K] M'}
    (h : Intertwines x y x' y' f) : rep a t x y ⟶ rep a t x' y' where
  app p := ModuleCat.ofHom ((f.prodMap f).restrict (space_map a t h p))
  naturality p q g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun w => Subtype.ext ?_)
    by_cases hq : q ≤ t
    · refine Eq.trans ?_ (rep_map a t x' y' g hq _).symm
      exact congrArg (f.prodMap f) (rep_map a t x y g hq w)
    · refine Eq.trans ?_ (rep_map_zero a t x' y' g hq _).symm
      exact (congrArg (f.prodMap f) (rep_map_zero a t x y g hq w)).trans (map_zero _)

lemma ind_by (a : Fin 5 → P) (t : P) {x y : Module.End K M} {x' y' : Module.End K M'} {f : M →ₗ[K] M'}
    (h : Intertwines x y x' y' f) : InducedBy (ind a t h) f := fun _ _ => rfl

lemma space_top (a : Fin 5 → P) (t : P) (hat : ∀ i, a i ≤ t) (x y : Module.End K M) : space a t x y t = ⊤ := by
  unfold space
  rw [if_pos le_rfl, if_pos ⟨0, 1, by decide, hat 0, hat 1⟩]

lemma space_a (a : Fin 5 → P) (t : P) (hinc : ∀ i j, a i ≤ a j → i = j) (hat : ∀ i, a i ≤ t)
    (x y : Module.End K M) (i : Fin 5) : space a t x y (a i) = five x y i := by
  unfold space
  rw [if_pos (hat i), if_neg]
  · apply le_antisymm
    · refine iSup_le fun j => iSup_le fun hj => ?_
      rw [hinc j i hj]
    · exact le_iSup_of_le i (le_iSup_of_le le_rfl le_rfl)
  · rintro ⟨j, k, hjk, hj, hk⟩
    exact hjk ((hinc j i hj).trans (hinc k i hk).symm)

/-- The value of a morphism at `t`, as a map of the ambient spaces. -/
noncomputable def atTop (a : Fin 5 → P) (t : P) (hat : ∀ i, a i ≤ t) {x y : Module.End K M} {x' y' : Module.End K M'}
    (η : rep a t x y ⟶ rep a t x' y') : M × M →ₗ[K] M' × M' :=
  (space a t x' y' t).subtype ∘ₗ (η.app t).hom ∘ₗ
    LinearMap.codRestrict (space a t x y t) LinearMap.id (fun w => by rw [space_top a t hat]; trivial)

lemma atTop_apply (a : Fin 5 → P) (t : P) (hat : ∀ i, a i ≤ t) {x y : Module.End K M} {x' y' : Module.End K M'}
    (η : rep a t x y ⟶ rep a t x' y') (w : M × M) (h : w ∈ space a t x y t) :
    atTop a t hat η w = ((η.app t).hom (⟨w, h⟩ : space a t x y t) : space a t x' y' t).1 := rfl

lemma nat_apply {F F' : P ⥤ ModuleCat.{0} K} (η : F ⟶ F') {p q : P} (h : p ⟶ q) (w : F.obj p) :
    (η.app q).hom ((F.map h).hom w) = (F'.map h).hom ((η.app p).hom w) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (η.naturality h)) w

lemma app_eq (a : Fin 5 → P) (t : P) (hat : ∀ i, a i ≤ t) {x y : Module.End K M} {x' y' : Module.End K M'}
    (η : rep a t x y ⟶ rep a t x' y') (p : P) (hp : p ≤ t) (w : space a t x y p) :
    ((η.app p).hom w : space a t x' y' p).1 = atTop a t hat η w.1 := by
  have hm : w.1 ∈ space a t x y t := by rw [space_top a t hat]; trivial
  have h3 : (((rep a t x y).map (homOfLE hp)).hom w : space a t x y t) = ⟨w.1, hm⟩ :=
    Subtype.ext (rep_map a t x y (homOfLE hp) le_rfl w)
  have h1 : (η.app t).hom (⟨w.1, hm⟩ : space a t x y t) =
      ((rep a t x' y').map (homOfLE hp)).hom ((η.app p).hom w) :=
    (congrArg (η.app t).hom h3.symm).trans (nat_apply η (homOfLE hp) w)
  rw [atTop_apply a t hat η w.1 hm]
  have h2 := rep_map a t x' y' (homOfLE hp) le_rfl ((η.app p).hom w)
  exact h2.symm.trans (congrArg (fun v : space a t x' y' t => v.1) h1.symm)

lemma full (a : Fin 5 → P) (t : P) (hinc : ∀ i j, a i ≤ a j → i = j) (hat : ∀ i, a i ≤ t)
    {x y : Module.End K M} {x' y' : Module.End K M'} (η : rep a t x y ⟶ rep a t x' y') :
    ∃ f : M →ₗ[K] M', Intertwines x y x' y' f ∧ InducedBy η f := by
  have key : ∀ i, ∀ w ∈ five x y i, atTop a t hat η w ∈ five x' y' i := by
    intro i w hw
    rw [← space_a a t hinc hat] at hw ⊢
    rw [← app_eq a t hat η (a i) (hat i) ⟨w, hw⟩]
    exact ((η.app (a i)).hom ⟨w, hw⟩ : space a t x' y' (a i)).2
  set g := atTop a t hat η with hg
  have k0 : ∀ m, (g (m, 0)).2 = 0 := fun m => key 0 (m, 0) (show (0 : M) = 0 from rfl)
  have k1 : ∀ m, (g (0, m)).1 = 0 := fun m => key 1 (0, m) (show (0 : M) = 0 from rfl)
  have hs : ∀ m n, g (m, n) = ((g (m, 0)).1, (g (0, n)).2) := by
    intro m n
    have : ((m, n) : M × M) = (m, 0) + (0, n) := by simp
    rw [this, map_add]
    ext
    · simp [k1]
    · simp [k0]
  have k2 : ∀ m, (g (0, m)).2 = (g (m, 0)).1 := by
    intro m
    have h := key 2 (m, m) (show m - m = 0 from sub_self m)
    have h : (g (m, m)).2 - (g (m, m)).1 = 0 := h
    rw [hs m m] at h
    exact sub_eq_zero.1 h
  let f : M →ₗ[K] M' := LinearMap.fst K M' M' ∘ₗ g ∘ₗ LinearMap.inl K M M
  have hf : ∀ m, f m = (g (m, 0)).1 := fun _ => rfl
  have hgf : ∀ w, g w = (f w.1, f w.2) := by
    rintro ⟨m, n⟩
    rw [hs, hf, hf, k2]
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro m
    have h := key 3 (m, x m) (show x m - x m = 0 from sub_self _)
    have h : (g (m, x m)).2 - x' (g (m, x m)).1 = 0 := h
    rw [hgf] at h
    exact sub_eq_zero.1 h
  · intro m
    have h := key 4 (m, y m) (show y m - y m = 0 from sub_self _)
    have h : (g (m, y m)).2 - y' (g (m, y m)).1 = 0 := h
    rw [hgf] at h
    exact sub_eq_zero.1 h
  · intro p w
    by_cases hp : p ≤ t
    · rw [app_eq a t hat η p hp, ← hg, hgf]
    · have hw : w = 0 := by
        have := w.2
        have he : space a t x y p = ⊥ := if_neg hp
        exact Subtype.ext ((Submodule.mem_bot K).1 (he ▸ this))
      rw [hw]
      have : (η.app p).hom (0 : space a t x y p) = 0 := map_zero _
      refine (congrArg (fun v : space a t x' y' p => v.1) this).trans ?_
      change (0 : M' × M') = (f 0, f 0)
      rw [map_zero]; rfl

lemma uniq (a : Fin 5 → P) (t : P) (hat : ∀ i, a i ≤ t)
    {x y : Module.End K M} {x' y' : Module.End K M'} {η : rep a t x y ⟶ rep a t x' y'} {f g : M →ₗ[K] M'}
    (hf : InducedBy η f) (hg : InducedBy η g) : f = g := by
  ext m
  have hm : ((m, 0) : M × M) ∈ space a t x y t := by rw [space_top a t hat]; trivial
  have := (hf t ⟨_, hm⟩).symm.trans (hg t ⟨_, hm⟩)
  exact congrArg Prod.fst this

lemma comp_by (a : Fin 5 → P) (t : P) {x y : Module.End K M} {x' y' : Module.End K M'} {x'' y'' : Module.End K M''}
    {η : rep a t x y ⟶ rep a t x' y'} {θ : rep a t x' y' ⟶ rep a t x'' y''} {f : M →ₗ[K] M'} {g : M' →ₗ[K] M''}
    (hf : InducedBy η f) (hg : InducedBy θ g) : InducedBy (η ≫ θ) (g ∘ₗ f) := by
  intro p w
  have h1 := hg p ((η.app p).hom w)
  have h2 := hf p w
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  · rw [h2]; rfl

lemma id_by (a : Fin 5 → P) (t : P) (x y : Module.End K M) : InducedBy (𝟙 (rep a t x y)) LinearMap.id :=
  fun _ _ => rfl

end PfWild

open CategoryTheory OMA.S_arxiv_2407_17965_c2 PfWild in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965_c2.main := by
  intro K P _ _ _ a t hinc hat M M' _ _ _ _ x y x' y'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η
    obtain ⟨f, h1, h2⟩ := full a t hinc hat η
    exact ⟨f, ⟨h1, h2⟩, fun g hg => uniq a t hat hg.2 h2⟩
  · intro f hf
    exact ⟨ind a t hf, ind_by a t hf⟩
  · rintro ⟨e⟩
    obtain ⟨f, h1, h2⟩ := full a t hinc hat e.hom
    obtain ⟨g, h3, h4⟩ := full a t hinc hat e.inv
    have h5 := comp_by a t h2 h4
    rw [e.hom_inv_id] at h5
    have h6 := comp_by a t h4 h2
    rw [e.inv_hom_id] at h6
    exact ⟨LinearEquiv.ofLinearMap f g (uniq a t hat h6 (id_by a t x' y')) (uniq a t hat h5 (id_by a t x y)), h1⟩
  · rintro ⟨e, he⟩
    have he' : Intertwines x' y' x y e.symm.toLinearMap := by
      constructor
      · intro m
        apply e.injective
        have := he.1 (e.symm m)
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
        exact this.symm
      · intro m
        apply e.injective
        have := he.2 (e.symm m)
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
        exact this.symm
    refine ⟨⟨ind a t he, ind a t he', ?_, ?_⟩⟩
    · apply NatTrans.ext
      funext p
      refine ModuleCat.hom_ext (LinearMap.ext fun w => Subtype.ext ?_)
      refine (comp_by a t (ind_by a t he) (ind_by a t he') p w).trans ?_
      refine Prod.ext ?_ ?_
      · exact e.symm_apply_apply _
      · exact e.symm_apply_apply _
    · apply NatTrans.ext
      funext p
      refine ModuleCat.hom_ext (LinearMap.ext fun w => Subtype.ext ?_)
      refine (comp_by a t (ind_by a t he') (ind_by a t he) p w).trans ?_
      refine Prod.ext ?_ ?_
      · exact e.apply_symm_apply _
      · exact e.apply_symm_apply _
