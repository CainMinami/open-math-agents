import OMAStatements.S_mo_107286_c2

open CategoryTheory Category Limits Abelian DerivedCategory
open HomologicalComplex

namespace OMA.S_mo_107286_c2

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- 以复形的闭链对象为源，向单项复形所代表的对象作满射。 -/
private lemma cycles_cover {X : C} {K : CochainComplex C ℤ} {i : ℤ}
    (π : K ⟶ (single C (ComplexShape.up ℤ) i).obj X) (hπ : QuasiIsoAt π i) :
    ∃ (P : C) (p : P ⟶ X) (_ : Epi p) (s : (single C (ComplexShape.up ℤ) i).obj P ⟶ K),
      s ≫ π = (single C (ComplexShape.up ℤ) i).map p := by
  let p := K.homologyπ i ≫ homologyMap π i ≫ (singleObjHomologySelfIso _ _ _).hom
  refine ⟨K.cycles i, p, inferInstance, mkHomFromSingle (K.iCycles i)
    (fun j _ => K.iCycles_d i j), ?_⟩
  apply HomologicalComplex.from_single_hom_ext
  rw [comp_f, mkHomFromSingle_f, assoc, single_map_f_self]
  dsimp only [p]
  rw [assoc, assoc, homologyπ_naturality_assoc,
    homologyπ_singleObjHomologySelfIso_hom_assoc,
    ← singleObjCyclesSelfIso_inv_iCycles, Iso.hom_inv_id_assoc, ← cyclesMap_i]

private lemma cover_map [HasDerivedCategory.{w} C] {X : C}
    {L : CochainComplex C ℤ} {i : ℤ}
    (φ : Q.obj ((CochainComplex.singleFunctor C i).obj X) ⟶ Q.obj L)
    (j : ℤ) (hj : j < i) [L.IsStrictlyLE j] :
    ∃ (P : C) (p : P ⟶ X) (_ : Epi p), (singleFunctor C i).map p ≫ φ = 0 := by
  obtain ⟨K, _, π, h, g, rfl⟩ := right_fac_of_isStrictlyLE φ i
  have hπ : QuasiIsoAt π i := by
    rw [isIso_Q_map_iff_quasiIso] at h
    infer_instance
  obtain ⟨P, p, hp, s, hs⟩ := cycles_cover (i := i) (X := X) (K := K) π hπ
  refine ⟨P, p, hp, ?_⟩
  let t : (CochainComplex.singleFunctor C i).obj P ⟶ K := s
  have ht : t ≫ π = (CochainComplex.singleFunctor C i).map p := hs
  have hz : t ≫ g = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    apply (L.isZero_of_isStrictlyLE j i hj).eq_of_tgt
  change Q.map ((CochainComplex.singleFunctor C i).map p) ≫ inv (Q.map π) ≫ Q.map g = 0
  rw [← ht, Q.map_comp, assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, hz, Q.map_zero]

variable [HasExt.{w} C]

private lemma efface {X Y : C} {n : ℕ} (hn : 0 < n) (e : Ext.{w} X Y n) :
    ∃ (P : C) (p : P ⟶ X) (_ : Epi p), (Ext.mk₀ p).comp e (zero_add n) = 0 := by
  let := HasDerivedCategory.standard C
  let d := ((singleFunctors C).shiftIso (n : ℤ) (-(n : ℤ)) 0 (by lia)).hom.app Y
  obtain ⟨P, p, hp, h⟩ := cover_map (X := X) (i := 0)
    (L := (CochainComplex.singleFunctor C (-(n : ℤ))).obj Y)
    (e.hom ≫ d) (-(n : ℤ)) (by lia)
  refine ⟨P, p, hp, ?_⟩
  apply Ext.ext
  rw [← cancel_mono d, Ext.zero_hom, zero_comp, ← Ext.singleFunctor_map_comp_hom, assoc]
  exact h

omit [HasExt C] in
private lemma kernel_exact {P X : C} (p : P ⟶ X) [Epi p] :
    (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }

/-- 沿交换图把拼接的第一步移到上排的核短正合列。 -/
private lemma compare_step {S : ShortComplex C} (hS : S.ShortExact)
    {P X V : C} {n : ℕ} (x : X ⟶ S.X₃) (e : Ext.{w} S.X₁ V n)
    (p : P ⟶ X) [Epi p] (a : P ⟶ S.X₂) (b : kernel p ⟶ S.X₁)
    (ha : a ≫ S.g = p ≫ x) (hb : b ≫ S.f = kernel.ι p ≫ a) :
    (Ext.mk₀ x).comp (hS.extClass.comp e (add_comm 1 n)) (zero_add _) =
      (kernel_exact p).extClass.comp ((Ext.mk₀ b).comp e (zero_add n)) (add_comm 1 n) := by
  have nat : (kernel_exact p).extClass.comp (Ext.mk₀ b) (add_zero 1) =
      (Ext.mk₀ x).comp hS.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality (kernel_exact p) hS
      (ShortComplex.homMk b a x hb ha)
  rw [← Ext.comp_assoc_of_second_deg_zero, nat,
    Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 n) (by lia)]

omit [HasExt C] in
private lemma positive {U V : C} {n : ℕ} (t : Chain n U V) : 0 < n := by
  cases t <;> exact Nat.succ_pos _

/-- 先拉回最右段，再用满射消去从正合性得到的辅助类。
复合后的满射诱导的核映射使剩下的扩张类消失。 -/
private lemma refine_step {S : ShortComplex C} (hS : S.ShortExact)
    {X V : C} {n : ℕ} (hn : 0 < n) (x : X ⟶ S.X₃) (e : Ext.{w} S.X₁ V n)
    (hz : (Ext.mk₀ x).comp (hS.extClass.comp e (add_comm 1 n)) (zero_add _) = 0) :
    ∃ (P : C) (p : P ⟶ X) (_ : Epi p) (a : P ⟶ S.X₂) (b : kernel p ⟶ S.X₁),
      a ≫ S.g = p ≫ x ∧ b ≫ S.f = kernel.ι p ≫ a ∧ (Ext.mk₀ b).comp e (zero_add n) = 0 := by
  have := hS.epi_g
  have := hS.mono_f
  let r := pullback.snd S.g x
  let a := pullback.fst S.g x
  have ha : a ≫ S.g = r ≫ x := pullback.condition
  have hker : (kernel.ι r ≫ a) ≫ S.g = 0 := by rw [assoc, ha, kernel.condition_assoc, zero_comp]
  let b := hS.exact.lift _ hker
  have hb : b ≫ S.f = kernel.ι r ≫ a := hS.exact.lift_f _ hker
  rw [compare_step hS x e r a b ha hb] at hz
  obtain ⟨d, hd⟩ := Ext.contravariant_sequence_exact₁ (kernel_exact r) V
    ((Ext.mk₀ b).comp e (zero_add n)) (add_comm 1 n) hz
  obtain ⟨P, q, hq, hzero⟩ := efface hn d
  let p := q ≫ r
  let k := kernel.lift r (kernel.ι p ≫ q) (by rw [assoc]; exact kernel.condition p)
  have hk : k ≫ kernel.ι r = kernel.ι p ≫ q := kernel.lift_ι _ _ _
  refine ⟨P, p, inferInstance, q ≫ a, k ≫ b, ?_, ?_, ?_⟩
  · rw [assoc, ha, ← assoc]
  · rw [assoc, hb, ← assoc, hk, assoc]
  · change (Ext.mk₀ (kernel.ι r)).comp d (zero_add n) = _ at hd
    rw [← Ext.mk₀_comp_mk₀_assoc, ← hd, Ext.mk₀_comp_mk₀_assoc, hk,
      ← Ext.mk₀_comp_mk₀_assoc, hzero, Ext.comp_zero]

private lemma lift_iff {U V : C} {n : ℕ} (t : Chain n U V) {X : C} (x : X ⟶ U) :
    (Ext.mk₀ x).comp (t.cls : Ext.{w} U V n) (zero_add n) = 0 ↔ t.HasLift X x := by
  induction t generalizing X with
  | one S hS =>
    rw [Chain.cls, Chain.HasLift]
    constructor
    · intro hz
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ x) (zero_add 1) hz
      refine ⟨Ext.homEquiv₀ y, (Ext.mk₀_bijective X S.X₃).injective ?_⟩
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, hy]
    · rintro ⟨a, rfl⟩
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
        Ext.comp_zero]
  | step S hS t ih =>
    rw [Chain.cls, Chain.HasLift]
    constructor
    · intro hz
      obtain ⟨P, p, hp, a, b, ha, hb, h⟩ := refine_step hS (positive t) x t.cls hz
      exact ⟨P, p, hp, a, b, ha, hb, (ih b).mp h⟩
    · rintro ⟨P, p, hp, a, b, ha, hb, h⟩
      rw [compare_step hS x t.cls p a b ha hb, (ih b).mpr h, Ext.comp_zero]

end OMA.S_mo_107286_c2

theorem OMA.solution : type_of% @OMA.S_mo_107286_c2.main := by
  intro C _ _ n U V t
  let := HasExt.standard C
  simpa only [Ext.mk₀_id_comp] using OMA.S_mo_107286_c2.lift_iff t (𝟙 U)
