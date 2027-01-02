import OMAReductions.R_mo_333509_R1
import Mathlib

-- Reduction mo-333509.R1.H2.R1 of step mo-333509.R1.H2
-- Credit: @kumagi

/-!
# Luzin (N) via increasing chains of null sets

We treat cov(null) = cof(null) = κ. The chain hypothesis is the
additivity spectrum condition at cf(κ), expressed at length κ.
For background on the spectrum see L. Soukup, arXiv:1006.1808.
-/

namespace OMA.R_mo_333509_R1_H2_R1
open Set MeasureTheory
open Cardinal hiding univ
open scoped Cardinal Pointwise

/-- Use a well ordering with all proper initial segments smaller than κ.
Singular cardinals are allowed. -/
lemma distinct_choices {I : Type} {κ : Cardinal.{0}} (bound : #I ≤ κ)
    (S : I → Set ℝ) (big : ∀ i, κ ≤ #(S i)) :
    ∃ f : I → ℝ, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  let O := κ.ord.ToType
  obtain ⟨e : I ↪ O⟩ := (Cardinal.le_def _ _).mp
    (bound.trans (Cardinal.mk_ord_toType κ).ge)
  let R := fun i j : I => e i < e j
  have wf : WellFounded R := InvImage.wf e wellFounded_lt
  have few (i : I) : #({j | R j i} : Set I) < κ := by
    have lt : #(Iio (e i)) < κ := by
      simpa [O] using Cardinal.mk_Iio_lt (e i) (by simp [O])
    exact lt_of_le_of_lt (Cardinal.mk_preimage_of_injective e _ e.injective) lt
  have fresh (i : I) (g : ∀ j : I, R j i → ℝ) :
      ∃ x ∈ S i, ∀ j (h : R j i), x ≠ g j h := by
    let q := fun j : {j | R j i} => g j j.property
    by_contra! bad
    have sub : S i ⊆ range q := by
      intro x hx
      obtain ⟨j,h,hj⟩ := bad x hx
      exact ⟨⟨j,h⟩,hj.symm⟩
    exact (few i).not_ge ((big i).trans
      ((Cardinal.mk_le_mk_of_subset sub).trans Cardinal.mk_range_le))
  let F (i : I) (g : ∀ j : I, R j i → ℝ) := (fresh i g).choose
  let f := wf.fix (C := fun _ => ℝ) F
  have spec (i : I) : f i ∈ S i ∧ ∀ j, R j i → f i ≠ f j := by
    have eq : f i = F i (fun j _ => f j) := wf.fix_eq F i
    have t := (fresh i (fun j _ => f j)).choose_spec
    exact ⟨eq.symm ▸ t.1,fun j h => ne_of_eq_of_ne eq (t.2 j h)⟩
  refine ⟨f,?_,fun i => (spec i).1⟩
  intro i j h
  rcases lt_trichotomy (e i) (e j) with l|eq|l
  · exact ((spec j).2 i l h.symm).elim
  · exact e.injective eq
  exact ((spec i).2 j l h).elim

lemma outside_many {κ : Cardinal.{0}} (hi : ℵ₀ ≤ κ)
    (cover : ∀ D : Set (Set ℝ), #D < κ → (∀ N ∈ D, volume N = 0) → ⋃₀ D ≠ Set.univ)
    (D : Set (Set ℝ)) (small : #D < κ) (nul : ∀ N ∈ D, volume N = 0) :
    κ ≤ #((⋃₀ D)ᶜ : Set ℝ) := by
  by_contra! bad
  let E := (fun x : ℝ => ({x} : Set ℝ)) '' (⋃₀ D)ᶜ
  have lt : #E < κ := Cardinal.mk_image_le.trans_lt bad
  apply cover (D ∪ E) ((Cardinal.mk_union_le D E).trans_lt (Cardinal.add_lt_of_lt hi small lt))
  · rintro B (h | ⟨x,_,rfl⟩)
    · exact nul B h
    exact measure_singleton x
  apply Set.eq_univ_of_forall
  intro x
  by_cases mem : x ∈ ⋃₀ D
  · exact Set.sUnion_mono Set.subset_union_left mem
  exact mem_sUnion.mpr ⟨{x},Or.inr ⟨x,mem,rfl⟩,rfl⟩

/-- A basis of size κ suffices to sample any nonnull set. -/
lemma sample_basis {C : Set (Set ℝ)}
    (basis : ∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B)
    (nul : ∀ N ∈ C, volume N = 0) {X : Set ℝ} (hx : volume X ≠ 0) :
    ∃ A ⊆ X, #A ≤ #C ∧ volume A ≠ 0 := by
  have avoid (B : C) : ∃ x ∈ X, x ∉ B.val := by
    by_contra! bad
    exact hx (measure_mono_null bad (nul B B.property))
  choose y hy out using avoid
  refine ⟨range y,?_,Cardinal.mk_range_le,?_⟩
  · rintro _ ⟨b,rfl⟩
    exact hy b
  intro zero
  obtain ⟨B,hB,sub⟩ := basis _ zero
  exact out ⟨B,hB⟩ (sub (mem_range_self _))

def H1 : Prop := ∀ C : Set (Set ℝ), ℵ₀ ≤ #C → (∀ N ∈ C, volume N = 0) →
    (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B) →
    (∀ D : Set (Set ℝ), #D < #C → (∀ N ∈ D, volume N = 0) → ⋃₀ D ≠ Set.univ) →
    ∀ T : (#C).ord.ToType → Set ℝ, Monotone T → (∀ i, volume (T i) = 0) →
    volume (⋃ i, T i) ≠ 0 →
    ∃ (f : ℝ → ℝ) (A : Set ℝ), OMA.S_mo_333509.LuzinN f ∧ volume A ≠ 0 ∧
      ∀ a ∈ A, #C ≤ #(f ⁻¹' {a})

/-- At each label, avoid an initial segment of the null basis long
enough that every later label misses the current test. -/
theorem H1_holds : H1 := by
  classical
  intro C hi nul basis cover T mono zero pos
  let O := (#C).ord.ToType
  have card : #O = #C := mk_ord_toType _
  obtain ⟨e : C ↪ O⟩ := (Cardinal.le_def _ _).mp card.ge
  obtain ⟨A,sub,bd,ha⟩ := sample_basis basis nul pos
  have stage (a : A) : ∃ i, a.val ∈ T i := mem_iUnion.mp (sub a.property)
  choose r hr using stage
  let D (a : A) : Set (Set ℝ) := Subtype.val '' (e ⁻¹' Iic (r a))
  have small (a : A) : #(D a) < #C := by
    have init : #(Iic (r a)) < #C := by
      simpa [O] using Cardinal.mk_Iic_lt (r a) (by simp) (by simpa [O] using hi)
    exact Cardinal.mk_image_le.trans_lt
      ((Cardinal.mk_preimage_of_injective e _ e.injective).trans_lt init)
  have big (a : A) : #C ≤ #((⋃₀ D a)ᶜ : Set ℝ) := by
    apply outside_many hi cover _ (small a)
    rintro _ ⟨B,_,rfl⟩
    exact nul B B.property
  have b : #(A × C) ≤ #C := by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul_left bd _).trans_eq (Cardinal.mul_eq_self hi)
  obtain ⟨x,inj,hx⟩ := distinct_choices b (fun p => (⋃₀ D p.1)ᶜ) (fun p => big p.1)
  let f := Function.extend x (fun t : A × C => t.1.val) (fun _ => (0:ℝ))
  have atx (t : A × C) : f (x t) = t.1.val := inj.extend_apply _ _ t
  refine ⟨f,A,?_,ha,?_⟩
  · intro N hN
    obtain ⟨B,hB,inc⟩ := basis N hN
    let u : C := ⟨B,hB⟩
    apply measure_mono_null _ (measure_union_null (measure_singleton (0:ℝ)) (zero (e u)))
    rintro _ ⟨z,hz,rfl⟩
    by_cases h : ∃ t, x t = z
    · obtain ⟨t,rfl⟩ := h
      have er : r t.1 < e u := by
        by_contra! le
        exact hx t (mem_sUnion.mpr ⟨B,⟨u,le,rfl⟩,inc hz⟩)
      rw [atx]
      exact Or.inr (mono er.le (hr t.1))
    left
    exact Function.extend_apply' _ _ _ h
  intro a ha'
  let j : C → (f ⁻¹' {a}) := fun u => ⟨x (⟨a,ha'⟩,u),atx _⟩
  exact (Cardinal.le_def _ _).mpr ⟨⟨j,fun _ _ eq => congrArg Prod.snd
    (inj (congrArg Subtype.val eq))⟩⟩

/-- If all such increasing unions are null, each nonnull set has
a nonnull subset strictly smaller than the basis. -/
lemma reflect_small {C : Set (Set ℝ)} (hi : ℵ₀ ≤ #C) (nul : ∀ N ∈ C, volume N = 0)
    (basis : ∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B)
    (closed : ∀ T : (#C).ord.ToType → Set ℝ, Monotone T →
      (∀ i, volume (T i) = 0) → volume (⋃ i, T i) = 0)
    (X : Set ℝ) (pos : volume X ≠ 0) :
    ∃ A ⊆ X, #A < #C ∧ volume A ≠ 0 := by
  obtain ⟨B,inc,sz,hb⟩ := sample_basis basis nul pos
  let O := (#C).ord.ToType
  obtain ⟨e : B ↪ O⟩ := (Cardinal.le_def _ _).mp (sz.trans (mk_ord_toType _).ge)
  let T := fun i : O => Subtype.val '' (e ⁻¹' Iic i)
  have mono : Monotone T := fun _ _ le =>
    image_mono (preimage_mono (Iic_subset_Iic.mpr le))
  have lt (i : O) : #(T i) < #C := by
    have init : #(Iic i) < #C := by
      simpa [O] using Cardinal.mk_Iic_lt i (by simp [O]) (by simpa [O] using hi)
    exact Cardinal.mk_image_le.trans_lt
      ((Cardinal.mk_preimage_of_injective e _ e.injective).trans_lt init)
  have good : ∃ i, volume (T i) ≠ 0 := by
    by_contra! bad
    apply hb
    apply measure_mono_null _ (closed T mono bad)
    intro x hx
    exact mem_iUnion.mpr ⟨e ⟨x,hx⟩,⟨x,hx⟩,show e ⟨x,hx⟩ ≤ e ⟨x,hx⟩ from le_rfl,rfl⟩
  obtain ⟨i,h⟩ := good
  refine ⟨T i,?_,lt i,h⟩
  rintro _ ⟨b,_,rfl⟩
  exact inc b.property

/-- Any family of size at most cf(κ) is a union of increasing
subfamilies of size strictly less than cf(κ). -/
lemma distribute {κ : Cardinal.{0}} (h : ℵ₀ ≤ κ.ord.cof)
    {I : Type} (size : #I ≤ κ.ord.cof) :
    ∃ T : κ.ord.ToType → Set I, Monotone T ∧
      (∀ i, #(T i) < κ.ord.cof) ∧ ∀ x, ∃ i, x ∈ T i := by
  obtain ⟨s,cof,ot⟩ := Ordinal.exists_ord_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at ot
  have cs : #s = κ.ord.cof := by
    rw [← Ordinal.card_type (fun i j : s => i < j),ot,Cardinal.card_ord]
  obtain ⟨e : I ↪ s⟩ := (Cardinal.le_def _ _).mp (size.trans cs.ge)
  let T := fun i : κ.ord.ToType => {x | (e x).val ≤ i}
  refine ⟨T,fun _ _ le _ hx => le_trans hx le,?_,fun x => ⟨(e x).val,show (e x).val ≤ (e x).val from le_rfl⟩⟩
  intro i
  obtain ⟨v,hv,iv⟩ := cof i
  let u : s := ⟨v,hv⟩
  have small := Cardinal.mk_Iic_lt u (by rw [cs,ot]) (h.trans cs.ge)
  have inc : T i ⊆ e ⁻¹' Iic u := fun _ hx => le_trans hx iv
  exact (mk_le_mk_of_subset inc).trans_lt
    ((Cardinal.mk_preimage_of_injective e _ e.injective).trans_lt (small.trans_eq cs))

/-- Countable cofinality would enable a countable diagonal set
escaping every member of the basis. -/
lemma uncountable_cof {C : Set (Set ℝ)} (hi : ℵ₀ ≤ #C)
    (nul : ∀ N ∈ C, volume N = 0)
    (basis : ∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B)
    (cover : ∀ D : Set (Set ℝ), #D < #C → (∀ N ∈ D, volume N = 0) → ⋃₀ D ≠ Set.univ) :
    ℵ₁ ≤ (#C).ord.cof := by
  apply aleph_one_le_iff.mpr
  by_contra! small
  let O := (#C).ord.ToType
  obtain ⟨s,cof,cs⟩ := Order.exists_cof_eq O
  have cnt : s.Countable := Cardinal.le_aleph0_iff_set_countable.mp
    (cs.trans_le (by simpa [O] using small))
  obtain ⟨e : C ↪ O⟩ := (Cardinal.le_def _ _).mp (mk_ord_toType _).ge
  let D := fun o : s => Subtype.val '' (e ⁻¹' Iic o.val)
  have outside (o : s) : ∃ x : ℝ, x ∉ ⋃₀ D o := by
    have init : #(Iic o.val) < #C := by
      simpa [O] using Cardinal.mk_Iic_lt o.val (by simp [O]) (by simpa [O] using hi)
    have sz : #(D o) < #C := Cardinal.mk_image_le.trans_lt
      ((Cardinal.mk_preimage_of_injective e _ e.injective).trans_lt init)
    by_contra! all
    apply cover (D o) sz _ (Set.eq_univ_of_forall all)
    rintro _ ⟨b,_,rfl⟩
    exact nul b b.property
  choose x hx using outside
  have : Countable s := countable_coe_iff.mpr cnt
  obtain ⟨B,hB,sub⟩ := basis _ ((Set.countable_range x).measure_zero volume)
  obtain ⟨i,his,le⟩ := cof (e ⟨B,hB⟩)
  exact hx ⟨i,his⟩ (mem_sUnion.mpr ⟨B,⟨⟨B,hB⟩,le,rfl⟩,sub (mem_range_self _)⟩)

/-- Reflection also works for unions of at most cf(κ) sets, regardless
of the sizes of the individual sets. -/
lemma reflect_family {κ : Cardinal.{0}} (hi : ℵ₀ ≤ κ.ord.cof)
    (closed : ∀ T : κ.ord.ToType → Set ℝ, Monotone T →
      (∀ i, volume (T i) = 0) → volume (⋃ i, T i) = 0)
    (D : Set (Set ℝ)) (small : #D ≤ κ.ord.cof) (pos : volume (⋃₀ D) ≠ 0) :
    ∃ E ⊆ D, #E < κ.ord.cof ∧ volume (⋃₀ E) ≠ 0 := by
  obtain ⟨T,mono,lt,full⟩ := distribute hi small
  let E := fun i => Subtype.val '' T i
  have goal : ∃ i, volume (⋃₀ E i) ≠ 0 := by
    by_contra! bad
    have m : Monotone (fun i => ⋃₀ E i) := fun _ _ le => Set.sUnion_mono (image_mono (mono le))
    apply pos
    apply measure_mono_null _ (closed _ m bad)
    intro x hx
    obtain ⟨B,hB,hxB⟩ := mem_sUnion.mp hx
    obtain ⟨i,hiB⟩ := full ⟨B,hB⟩
    exact mem_iUnion.mpr ⟨i,mem_sUnion.mpr ⟨B,⟨_,hiB,rfl⟩,hxB⟩⟩
  obtain ⟨i,h⟩ := goal
  refine ⟨E i,?_,Cardinal.mk_image_le.trans_lt (lt i),h⟩
  rintro _ ⟨b,_,rfl⟩
  exact b.property

/-- This obstruction is a cofinality obstruction. The size of the
input family may itself be singular, or larger than κ. -/
lemma reflect_equal_cof {κ : Cardinal.{0}} (hi : ℵ₀ ≤ κ.ord.cof)
    (closed : ∀ T : κ.ord.ToType → Set ℝ, Monotone T →
      (∀ i, volume (T i) = 0) → volume (⋃ i, T i) = 0)
    (D : Set (Set ℝ)) (size : ℵ₀ ≤ #D) (eq : (#D).ord.cof = κ.ord.cof)
    (pos : volume (⋃₀ D) ≠ 0) :
    ∃ E ⊆ D, #E < #D ∧ volume (⋃₀ E) ≠ 0 := by
  let L := (#D).ord.ToType
  obtain ⟨e : D ↪ L⟩ := (Cardinal.le_def _ _).mp (mk_ord_toType _).ge
  obtain ⟨s,cof,hs⟩ := Order.exists_cof_eq L
  have sz : #s = κ.ord.cof := hs.trans ((Ordinal.cof_toType _).trans eq)
  obtain ⟨T,mono,lt,full⟩ := distribute hi sz.le
  let B := fun i => {d : D | ∃ t ∈ T i, e d ≤ t.val}
  let E := fun i => Subtype.val '' B i
  have small (i : κ.ord.ToType) : #(E i) < #D := by
    have bounded : ¬ IsCofinal (Subtype.val '' T i : Set L) := by
      intro cofinal
      have le := (Order.cof_le cofinal).trans Cardinal.mk_image_le
      exact (lt i).not_ge ((sz.ge.trans hs.le).trans le)
    unfold IsCofinal at bounded
    push Not at bounded
    obtain ⟨b,hb⟩ := bounded
    have inc : B i ⊆ e ⁻¹' Iic b := by
      rintro d ⟨t,ht,h⟩
      exact h.trans (hb t.val ⟨t,ht,rfl⟩).le
    have init : #(Iic b) < #D := by
      simpa [L] using Cardinal.mk_Iic_lt b (by simp [L]) (by simpa [L] using size)
    exact Cardinal.mk_image_le.trans_lt ((mk_le_mk_of_subset inc).trans_lt
      ((mk_preimage_of_injective e _ e.injective).trans_lt init))
  have m : Monotone (fun i => ⋃₀ E i) := by
    intro i j hij
    apply Set.sUnion_mono
    apply image_mono
    rintro d ⟨t,ht,h⟩
    exact ⟨t,mono hij ht,h⟩
  by_contra! bad
  have all (i) : volume (⋃₀ E i) = 0 :=
    bad _ (by rintro _ ⟨d,_,rfl⟩; exact d.property) (small i)
  apply pos
  apply measure_mono_null _ (closed _ m all)
  intro x hx
  obtain ⟨U,hU,xU⟩ := mem_sUnion.mp hx
  obtain ⟨b,hb,le⟩ := cof (e ⟨U,hU⟩)
  obtain ⟨i,hi'⟩ := full ⟨b,hb⟩
  exact mem_iUnion.mpr ⟨i,mem_sUnion.mpr ⟨U,⟨⟨U,hU⟩,⟨_,hi',le⟩,rfl⟩,xU⟩⟩

/-- If cf(κ) is aleph-one and all increasing κ-unions stay null,
arbitrary unions of aleph-one null sets stay null as well. -/
lemma small_cofinality {κ : Cardinal.{0}} (cf : κ.ord.cof = ℵ₁)
    (closed : ∀ T : κ.ord.ToType → Set ℝ, Monotone T →
      (∀ i, volume (T i) = 0) → volume (⋃ i, T i) = 0) :
    ∃ f : ℝ → ℝ, OMA.S_mo_333509.LuzinN f ∧
      ∃ A : Set ℝ, volume A ≠ 0 ∧ ∀ a ∈ A, ¬ (f ⁻¹' {a}).Countable := by
  apply OMA.R_mo_333509_R1.witness_of_additivity
  intro D size nul
  by_contra bad
  obtain ⟨E,inc,lt,pos⟩ := reflect_family (aleph0_lt_aleph_one.le.trans cf.ge)
    closed D (size.trans cf.ge) bad
  have ct := le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (lt.trans_eq cf))
  apply pos
  rw [Set.sUnion_eq_biUnion]
  exact (measure_biUnion_null_iff ct).mpr (fun B hb => nul B (inc hb))

/-- The remaining problem only needs a map on a carrier smaller
than the basis. Its null-image tests are made on that carrier. -/
def H2 : Prop :=
  ¬ (∃ S : Set ℝ, ¬ S.Countable ∧ ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable) →
  ¬ (∃ G : AddSubgroup ℝ, ¬ (G : Set ℝ).Countable ∧
    ∀ N : Set ℝ, volume N = 0 → volume (N + (G : Set ℝ)) = 0) →
  ∀ C : Set (Set ℝ), ℵ₁ < #C → (∀ N ∈ C, volume N = 0) →
    (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B) →
    (∀ D : Set (Set ℝ), (∀ N ∈ D, volume N = 0) →
      (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ D, N ⊆ B) → #C ≤ #D) →
    (∀ D : Set (Set ℝ), #D < #C → (∀ N ∈ D, volume N = 0) → ⋃₀ D ≠ Set.univ) →
    ℵ₁ < (#C).ord.cof →
    (∀ T : (#C).ord.ToType → Set ℝ, Monotone T →
      (∀ i, volume (T i) = 0) → volume (⋃ i, T i) = 0) →
    (∀ Y : Set ℝ, volume Y ≠ 0 → ∃ A ⊆ Y, #A < #C ∧ volume A ≠ 0) →
    (∀ D : Set (Set ℝ), #D ≤ (#C).ord.cof → volume (⋃₀ D) ≠ 0 →
      ∃ E ⊆ D, #E < (#C).ord.cof ∧ volume (⋃₀ E) ≠ 0) →
    (∀ D : Set (Set ℝ), ℵ₀ ≤ #D → (#D).ord.cof = (#C).ord.cof → volume (⋃₀ D) ≠ 0 →
      ∃ E ⊆ D, #E < #D ∧ volume (⋃₀ E) ≠ 0) →
    ∃ (X : Set ℝ) (g : ℝ → ℝ), #X < #C ∧ volume (g '' X) ≠ 0 ∧
      (∀ B ∈ C, volume (g '' (X ∩ B)) = 0) ∧
      ∀ y ∈ g '' X, ¬ (X ∩ g ⁻¹' {y}).Countable

lemma globalize {C : Set (Set ℝ)}
    (basis : ∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B)
    (X : Set ℝ) (g : ℝ → ℝ) (pos : volume (g '' X) ≠ 0)
    (test : ∀ B ∈ C, volume (g '' (X ∩ B)) = 0)
    (large : ∀ y ∈ g '' X, ¬ (X ∩ g ⁻¹' {y}).Countable) :
    ∃ f : ℝ → ℝ, OMA.S_mo_333509.LuzinN f ∧
      ∃ A : Set ℝ, volume A ≠ 0 ∧ ∀ a ∈ A, ¬ (f ⁻¹' {a}).Countable := by
  classical
  let f := fun x => if x ∈ X then g x else 0
  refine ⟨f,?_,g '' X,pos,?_⟩
  · intro N hN
    obtain ⟨B,hB,sub⟩ := basis N hN
    apply measure_mono_null _ (measure_union_null (measure_singleton (0:ℝ)) (test B hB))
    rintro _ ⟨x,hx,rfl⟩
    by_cases xX : x ∈ X
    · exact Or.inr ⟨x,⟨xX,sub hx⟩,by simp [f,xX]⟩
    exact Or.inl (by simp [f,xX])
  intro y hy ct
  apply large y hy
  apply ct.mono
  rintro x ⟨hx,eq⟩
  change f x = y
  simpa [f,hx] using (show g x = y from eq)

theorem main : H1 → H2 → OMA.R_mo_333509_R1.H2 := by
  intro tower sparse ns ng C hi nul basis minimal cover _
  refine OMA.R_mo_333509_R1.null_thin_fibers_forward ?_
    (OMA.R_mo_333509_R1.uncountable_null_subsets_of_no_sierpinski ns)
  have hc := (aleph0_lt_aleph_one.trans hi).le
  by_cases closed : ∀ T : (#C).ord.ToType → Set ℝ, Monotone T →
      (∀ i, volume (T i) = 0) → volume (⋃ i, T i) = 0
  · have hcf := uncountable_cof hc nul basis cover
    rcases hcf.eq_or_lt with eq|lt
    · exact small_cofinality eq.symm closed
    obtain ⟨X,g,_,pos,test,large⟩ := sparse ns ng C hi nul basis minimal cover lt closed
      (reflect_small hc nul basis closed) (reflect_family (aleph0_lt_aleph_one.le.trans hcf) closed)
      (reflect_equal_cof (aleph0_lt_aleph_one.le.trans hcf) closed)
    exact globalize basis X g pos test large
  push Not at closed
  obtain ⟨T,mono,zero,pos⟩ := closed
  obtain ⟨f,A,hf,ha,sz⟩ := tower C hc nul basis cover T mono zero pos
  exact ⟨f,hf,A,ha,fun a h ct => (aleph0_lt_aleph_one.trans hi).not_ge
    ((sz a h).trans (le_aleph0_iff_set_countable.mpr ct))⟩

/-- The small-carrier conclusion costs nothing in the complementary
case. Reflect the label set first, then retain just ℵ₁ inputs per label. -/
theorem converse (h : OMA.R_mo_333509_R1.H2) : H2 := by
  classical
  intro ns ng C hi nul basis minimal cover _ _ small _ _
  obtain ⟨Y,_,lt,pos⟩ := small Set.univ (by simp)
  obtain ⟨A,F,ha,size,dj,hit,_⟩ := h ns ng C hi nul basis minimal cover ⟨Y,lt,pos⟩
  obtain ⟨g,hg,B,hB,fib⟩ :=
    OMA.R_mo_333509_R1.witness_of_thin_fibers F ha size dj hit
  obtain ⟨D,inc,bd,hd⟩ := small B hB
  have big (d : D) : ℵ₁ ≤ #(g ⁻¹' {d.val}) :=
    aleph_one_le_iff.mpr (lt_of_not_ge fun le =>
      fib d (inc d.property) (le_aleph0_iff_set_countable.mp le))
  choose P sub card using fun d => Cardinal.le_mk_iff_exists_subset.mp (big d)
  let X := ⋃ d, P d
  have unc (d : D) : ¬ (P d).Countable := fun ct =>
    aleph0_lt_aleph_one.not_ge ((card d).ge.trans (le_aleph0_iff_set_countable.mpr ct))
  have hd' : ℵ₁ ≤ #D := aleph_one_le_iff.mpr (lt_of_not_ge fun le =>
    hd ((le_aleph0_iff_set_countable.mp le).measure_zero volume))
  have bound : #X ≤ #D := by
    refine (mk_iUnion_le P).trans ?_
    have le : (⨆ d, #(P d)) ≤ #D := ciSup_le' (fun d => (card d).trans_le hd')
    exact (mul_le_mul_right le _).trans_eq
      (Cardinal.mul_eq_self (aleph0_lt_aleph_one.le.trans hd'))
  have image : g '' X = D := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨d,mem⟩ := mem_iUnion.mp hx
      rw [show g x = d.val from sub d mem]
      exact d.property
    intro hy
    let d : D := ⟨y,hy⟩
    obtain ⟨x,hx⟩ : (P d).Nonempty := by
      by_contra! bad
      exact unc d (by rw [bad]; exact Set.countable_empty)
    exact ⟨x,mem_iUnion.mpr ⟨d,hx⟩,sub d hx⟩
  refine ⟨X,g,bound.trans_lt bd,image.symm ▸ hd,?_,?_⟩
  · intro N hn
    exact measure_mono_null (image_mono inter_subset_right) (hg N (nul N hn))
  intro y hy ct
  let d : D := ⟨y,image ▸ hy⟩
  apply unc d
  apply ct.mono
  intro x hx
  exact ⟨mem_iUnion.mpr ⟨d,hx⟩,sub d hx⟩

/-- In particular the least size of a nonnull union of members
of any fixed family can be used here when its cofinality matches.
The individual members can be singletons or arbitrary null sets. -/
theorem cofinality_match {C : Set (Set ℝ)} (hi : ℵ₀ ≤ #C)
    (nul : ∀ N ∈ C, volume N = 0)
    (basis : ∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B)
    (cover : ∀ D : Set (Set ℝ), #D < #C → (∀ N ∈ D, volume N = 0) → ⋃₀ D ≠ Set.univ)
    (D : Set (Set ℝ)) (size : ℵ₀ ≤ #D) (eq : (#D).ord.cof = (#C).ord.cof)
    (pos : volume (⋃₀ D) ≠ 0) (minimal : ∀ E ⊆ D, #E < #D → volume (⋃₀ E) = 0) :
    ∃ (f : ℝ → ℝ) (A : Set ℝ), OMA.S_mo_333509.LuzinN f ∧ volume A ≠ 0 ∧
      ∀ a ∈ A, #C ≤ #(f ⁻¹' {a}) := by
  by_contra bad
  have closed : ∀ T : (#C).ord.ToType → Set ℝ, Monotone T →
      (∀ i, volume (T i) = 0) → volume (⋃ i, T i) = 0 := by
    intro T mono null
    exact by_contra fun h => bad (H1_holds C hi nul basis cover T mono null h)
  have hcf := uncountable_cof hi nul basis cover
  obtain ⟨E,inc,lt,nn⟩ := reflect_equal_cof (aleph0_lt_aleph_one.le.trans hcf)
    closed D size eq pos
  exact nn (minimal E inc lt)

end OMA.R_mo_333509_R1_H2_R1
