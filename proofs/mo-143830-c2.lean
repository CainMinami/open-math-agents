import OMAStatements.S_mo_143830_c2

open scoped nonZeroDivisors
open OMA.S_mo_143830_c2

namespace NormUnitProof

variable {R : Type} [CommRing R] (U : Submonoid R)

private theorem addGen (h : Subring.closure (U : Set R) = ⊤) (x : R) :
    x ∈ AddSubgroup.closure (U : Set R) := by
  have hx : x ∈ Subring.closure (U : Set R) := by rw [h]; trivial
  rwa [Subring.mem_closure_iff, U.closure_eq] at hx

private theorem criterion [Module.Finite ℤ R] :
    Subring.closure (U : Set R) = ⊤ ↔
      ∀ P : Ideal ℤ, P.IsMaximal → ∀ f : R →+ (ℤ ⧸ P),
        (∀ u ∈ U, f u = 0) → f = 0 := by
  constructor
  · intro h P _ f hf
    have le : AddSubgroup.closure (U : Set R) ≤ f.ker :=
      (AddSubgroup.closure_le _).mpr (fun x hx => hf x hx)
    exact AddMonoidHom.ext fun x => le (addGen U h x)
  · intro h
    let S := Subring.closure (U : Set R)
    let L := S.toAddSubgroup.toIntSubmodule
    rcases eq_top_or_exists_le_coatom L with ht | ⟨M, hM, le⟩
    · apply top_unique
      intro x _
      change x ∈ L
      rw [ht]
      trivial
    have hs : IsSimpleModule ℤ (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM
    obtain ⟨P, hp, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
    let f := e.toAddEquiv.toAddMonoidHom.comp M.mkQ.toAddMonoidHom
    have hz (x : R) : f x = 0 ↔ x ∈ M := by
      change e (Submodule.Quotient.mk x) = 0 ↔ _
      rw [map_eq_zero_iff e e.injective, Submodule.Quotient.mk_eq_zero]
    have hf := h P hp f fun x hx => (hz x).mpr (le (show x ∈ S from Subring.subset_closure hx))
    exact (hM.1 (top_unique fun x _ => (hz x).mp (by rw [hf]; rfl))).elim

variable [IsDedekindDomain R]

private theorem classes (h : Subring.closure (U : Set R) = ⊤) (I J : (Ideal R)⁰) :
    ClassGroup.mk0 I = ClassGroup.mk0 J ↔
      ∃ e : I.val ≃+ J.val, ∀ u ∈ U, ∀ a : I.val, e (u • a) = u • e a := by
  rw [ClassGroup.mk0_eq_mk0_iff]
  constructor
  · rintro ⟨x, y, hx, hy, he⟩
    have ex (a : I.val) : ∃ b : J.val, y * b.val = x * a.val := by
      have hm : x * a.val ∈ Ideal.span {x} * I.val :=
        Ideal.mem_span_singleton_mul.mpr ⟨_, a.property, rfl⟩
      rw [he] at hm
      obtain ⟨b, hb, eq⟩ := Ideal.mem_span_singleton_mul.mp hm
      exact ⟨⟨b, hb⟩, eq⟩
    choose g hg using ex
    let f : I.val →+ J.val := {
      toFun := g
      map_zero' := by
        apply Subtype.ext
        apply mul_left_cancel₀ hy
        rw [hg]
        change x * 0 = y * 0
        simp
      map_add' := by
        intro a b
        apply Subtype.ext
        apply mul_left_cancel₀ hy
        change y * (g (a+b)).val = y * ((g a).val + (g b).val)
        rw [hg, mul_add, hg, hg, ← mul_add]
        rfl }
    have bij : Function.Bijective f := by
      constructor
      · intro a b hab
        apply Subtype.ext
        apply mul_left_cancel₀ hx
        change g a = g b at hab
        rw [← hg, ← hg, hab]
      · intro b
        have hm : y * b.val ∈ Ideal.span {y} * J.val :=
          Ideal.mem_span_singleton_mul.mpr ⟨_, b.property, rfl⟩
        rw [← he] at hm
        obtain ⟨a, ha, eq⟩ := Ideal.mem_span_singleton_mul.mp hm
        refine ⟨⟨a, ha⟩, Subtype.ext (mul_left_cancel₀ hy ?_)⟩
        exact (hg ⟨a, ha⟩).trans eq
    refine ⟨AddEquiv.ofBijective f bij, ?_⟩
    intro u _ a
    apply Subtype.ext
    apply mul_left_cancel₀ hy
    change y * (g (u • a)).val = y * (u * (g a).val)
    rw [hg, mul_left_comm y u, hg]
    exact mul_left_comm x u a.val
  · rintro ⟨e, he⟩
    have comm (r : R) (a : I.val) : e (r • a) = r • e a := by
      have hr := addGen U h r
      induction hr using AddSubgroup.closure_induction with
      | mem u hu => exact he u hu a
      | zero => simp
      | add x y _ _ ix iy => rw [add_smul, map_add, ix, iy, add_smul]
      | neg x _ ix => rw [neg_smul, map_neg, ix, neg_smul]
    obtain ⟨t, ht, ht0⟩ := I.val.ne_bot_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp I.property)
    let a : I.val := ⟨t, ht⟩
    have ha : a ≠ 0 := fun eq => ht0 (congrArg Subtype.val eq)
    have hb : (e a).val ≠ 0 := fun eq => ha (e.injective ((Subtype.ext eq).trans (map_zero e).symm))
    have rel (b : I.val) : (e a).val * b.val = t * (e b).val := by
      have eq : b.val • a = t • b := Subtype.ext (mul_comm b.val t)
      rw [mul_comm]
      exact congrArg Subtype.val ((comm b.val a).symm.trans ((congrArg e eq).trans (comm t b)))
    refine ⟨_, _, hb, ht0, ?_⟩
    ext z
    rw [Ideal.mem_span_singleton_mul, Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨b, hb', rfl⟩
      exact ⟨_, (e ⟨b, hb'⟩).property, (rel ⟨b, hb'⟩).symm⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨b, eb⟩ := e.surjective ⟨c, hc⟩
      refine ⟨_, b.property, ?_⟩
      rw [rel, eb]

end NormUnitProof

theorem OMA.solution : type_of% @OMA.S_mo_143830_c2.main := by
  intro K _ _
  exact ⟨NormUnitProof.criterion (normUnits K), NormUnitProof.classes (normUnits K)⟩
