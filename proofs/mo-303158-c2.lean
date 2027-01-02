import OMAStatements.S_mo_303158_c2
import Mathlib

namespace W14E
open CategoryTheory CategoryTheory.Abelian MulOpposite OMA.S_mo_303158_c2

/-- `Ext¹(M / I, Y) = 0` for projective `M` means that every map `I → Y` extends to `M`. -/
lemma ext_one_iff {R M Y : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup Y] [Module R Y]
    [Module.Projective R M] [HasExt.{0} (ModuleCat.{0} R)] (I : Submodule R M) :
    Subsingleton (Ext.{0} (ModuleCat.of R (M ⧸ I)) (ModuleCat.of R Y) 1) ↔
      ∀ g : I →ₗ[R] Y, ∃ h : M →ₗ[R] Y, ∀ x : I, h x = g x := by
  let S : ShortComplex (ModuleCat.{0} R) := ShortComplex.mk (ModuleCat.ofHom I.subtype)
    (ModuleCat.ofHom I.mkQ) (by ext x; simp)
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      exact LinearMap.exact_subtype_mkQ I
    · exact (ModuleCat.mono_iff_injective _).2 I.injective_subtype
    · exact (ModuleCat.epi_iff_surjective _).2 I.mkQ_surjective
  have : Projective S.X₂ := (IsProjective.iff_projective (R := R) M).1 inferInstance
  constructor
  · intro hsub g
    obtain ⟨x₂, hx⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R Y)
      (Ext.mk₀ (ModuleCat.ofHom g)) (n₁ := 1) rfl (Subsingleton.elim (α := Ext S.X₃ (ModuleCat.of R Y) 1) _ _)
    obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
    rw [Ext.mk₀_comp_mk₀] at hx
    have h2 := (Ext.mk₀_bijective _ _).1 hx
    exact ⟨h.hom, fun x => congrArg (fun k => k.hom x) h2⟩
  · intro hext
    refine ⟨fun a b => ?_⟩
    have key : ∀ e : Ext S.X₃ (ModuleCat.of R Y) 1, e = 0 := by
      intro e
      obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS (ModuleCat.of R Y) e
        (Ext.eq_zero_of_projective _) (n₀ := 0) rfl
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₁
      obtain ⟨h, hh⟩ := hext g.hom
      have h1 : g = S.f ≫ ModuleCat.ofHom h := by
        ext x
        exact (hh x).symm
      rw [h1, ← Ext.mk₀_comp_mk₀]
      exact hS.extClass_comp_assoc _
    exact (key a).trans (key b).symm

variable {A : Type} [Ring A] (f : A)

lemma mem_Af (hf : f * f = f) (x : A) : x ∈ Af f ↔ x * f = x := by
  constructor
  · rintro ⟨a, rfl⟩
    change a * f * f = a * f
    rw [mul_assoc, hf]
  · intro h; exact ⟨x, h⟩

lemma Af_le (hf : f * f = f) {x : A} (hx : x ∈ Af f) (y : A) : x * y ∈ AfA f :=
  Submodule.subset_span ⟨x, y, by rw [(mem_Af f hf x).1 hx]⟩

/-- Left multiplication as a map of right modules. -/
def lm (a : A) : A →ₗ[Aᵐᵒᵖ] A where
  toFun x := a * x
  map_add' := mul_add a
  map_smul' r x := by simp [mul_assoc]

lemma map_mul_right {N : Submodule Aᵐᵒᵖ A} (g : N →ₗ[Aᵐᵒᵖ] A) (x y : N) (b : A)
    (h : (y : A) = x * b) : g y = g x * b := by
  have : y = op b • x := Subtype.ext h
  rw [this, map_smul]; rfl

lemma extend_iff (hf : f * f = f) (hfaith : ∀ a : A, (∀ x ∈ Af f, a * x = 0) → a = 0) :
    (∀ g : AfA f →ₗ[Aᵐᵒᵖ] A, ∃ h : A →ₗ[Aᵐᵒᵖ] A, ∀ x : AfA f, h x = g x) ↔ DoubleCentralizer f := by
  have hin : ∀ x ∈ Af f, x ∈ AfA f := fun x hx => by simpa using Af_le f hf hx 1
  constructor
  · intro hext φ hφ
    have hcl : ∀ (z : A) (x : Af f), z * x ∈ Af f := fun z x => by
      rw [mem_Af f hf, mul_assoc, (mem_Af f hf _).1 x.2]
    have hmul : ∀ x y : Af f, (φ ⟨x * y, hcl x y⟩ : A) = φ x * y := by
      intro x y
      have hx := (mem_Af f hf _).1 x.2
      have hy := (mem_Af f hf _).1 y.2
      have hpx := (mem_Af f hf _).1 (φ x).2
      have e1 : (x : A) * y = x * (f * y * f) := by
        rw [mul_assoc f, hy, ← mul_assoc, hx]
      rw [hφ x ⟨x * y, hcl x y⟩ y e1, mul_assoc f, hy, ← mul_assoc, hpx]
    have hex : ∀ z : AfA f, ∃ w : A, ∀ x : Af f, w * x = φ ⟨z * x, hcl z x⟩ := by
      rintro ⟨z, hz⟩
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, b, rfl⟩ := hz
        have ha : a * f ∈ Af f := ⟨a, rfl⟩
        refine ⟨φ ⟨a * f, ha⟩ * b, fun x => ?_⟩
        rw [mul_assoc, ← hmul ⟨a * f, ha⟩ ⟨b * x, hcl b x⟩]
        congr 2
        exact Subtype.ext (mul_assoc _ _ _).symm
      | zero =>
        refine ⟨0, fun x => ?_⟩
        have : (⟨(0 : A) * x, hcl 0 x⟩ : Af f) = 0 := Subtype.ext (zero_mul _)
        have h2 := congrArg (fun y => (φ y : A)) this
        simp only [map_zero] at h2
        exact (zero_mul _).trans h2.symm
      | add z z' _ _ h h' =>
        obtain ⟨w, hw⟩ := h
        obtain ⟨w', hw'⟩ := h'
        refine ⟨w + w', fun x => ?_⟩
        have : (⟨(z + z') * x, hcl _ x⟩ : Af f) = ⟨z * x, hcl z x⟩ + ⟨z' * x, hcl z' x⟩ :=
          Subtype.ext (add_mul _ _ _)
        have h2 := congrArg (fun y => (φ y : A)) this
        rw [map_add] at h2
        rw [add_mul, hw, hw']
        exact h2.symm
      | smul r z _ h =>
        obtain ⟨w, hw⟩ := h
        refine ⟨w * r.unop, fun x => ?_⟩
        rw [mul_assoc, hw ⟨r.unop * x, hcl _ x⟩]
        congr 2
        exact Subtype.ext (mul_assoc _ _ _).symm
    choose g hg using hex
    have huniq : ∀ (z : AfA f) (w : A), (∀ x : Af f, w * x = φ ⟨z * x, hcl z x⟩) → g z = w := by
      intro z w hw
      rw [← sub_eq_zero]
      exact hfaith _ fun x hx => by rw [sub_mul, hg z ⟨x, hx⟩, hw ⟨x, hx⟩, sub_self]
    let G : AfA f →ₗ[Aᵐᵒᵖ] A :=
      { toFun := g
        map_add' := fun z z' => huniq _ _ fun x => by
          have : (⟨((z + z' : AfA f) : A) * x, hcl _ x⟩ : Af f) =
              ⟨z * x, hcl z x⟩ + ⟨z' * x, hcl z' x⟩ := Subtype.ext (add_mul _ _ _)
          simp only [this, map_add, add_mul, hg]; rfl
        map_smul' := fun r z => huniq _ _ fun x => by
          change g z * r.unop * x = _
          rw [mul_assoc, hg z ⟨r.unop * x, hcl _ x⟩]
          congr 2
          exact Subtype.ext (mul_assoc _ _ _).symm }
    obtain ⟨h, hh⟩ := hext G
    refine ⟨h 1, fun x => ?_⟩
    have e1 : g ⟨x, hin x x.2⟩ = φ x := huniq _ _ fun y => (hmul x y).symm
    have e2 : h (x : A) = h 1 * x := by
      have : (x : A) = op (x : A) • (1 : A) := by simp
      conv_lhs => rw [this, map_smul]
      rfl
    rw [← e1, ← e2]
    exact (hh ⟨x, hin x x.2⟩).symm
  · intro hdc g
    have hmem : ∀ x : Af f, g ⟨x, hin x x.2⟩ ∈ Af f := fun x => by
      rw [mem_Af f hf]
      exact (map_mul_right g _ _ f ((mem_Af f hf _).1 x.2).symm).symm
    let φ : Af f →+ Af f :=
      { toFun := fun x => ⟨g ⟨x, hin x x.2⟩, hmem x⟩
        map_zero' := Subtype.ext (map_zero g)
        map_add' := fun x y => Subtype.ext (map_add g ⟨x, hin x x.2⟩ ⟨y, hin y y.2⟩) }
    obtain ⟨a, ha⟩ := hdc φ fun x y c h => map_mul_right g ⟨x, hin x x.2⟩ ⟨y, hin y y.2⟩ _ h
    refine ⟨lm a, ?_⟩
    rintro ⟨z, hz⟩
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, c, rfl⟩ := hz
      have hb : b * f ∈ Af f := ⟨b, rfl⟩
      rw [map_mul_right g ⟨b * f, hin _ hb⟩ _ c rfl]
      have := ha ⟨b * f, hb⟩
      change g ⟨b * f, hin _ hb⟩ = a * (b * f) at this
      rw [this]
      exact (mul_assoc _ _ _).symm
    | zero => exact (map_zero (lm a)).trans (map_zero g).symm
    | add z z' hz hz' h h' =>
      exact (map_add (lm a) z z').trans ((congrArg₂ (· + ·) h h').trans (map_add g ⟨z, hz⟩ ⟨z', hz'⟩).symm)
    | smul r z hz h =>
      exact (map_smul (lm a) r z).trans ((congrArg (r • ·) h).trans (map_smul g r ⟨z, hz⟩).symm)

end W14E

open W14E OMA.S_mo_303158_c2 CategoryTheory CategoryTheory.Abelian MulOpposite in
theorem OMA.solution : type_of% @OMA.S_mo_303158_c2.main := by
  intro A _ f hf hfaith
  let _ : HasExt.{0} (ModuleCat.{0} Aᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Aᵐᵒᵖ)
  refine ⟨fun g => ?_, ?_⟩
  · have h1 : g (Submodule.Quotient.mk 1) = 0 := by
      refine hfaith _ fun x hx => ?_
      have e : g (Submodule.Quotient.mk 1) * x = g (op x • Submodule.Quotient.mk 1) := by
        rw [map_smul]; rfl
      rw [e, ← Submodule.Quotient.mk_smul]
      have : (op x • (1 : A)) ∈ AfA f := by simpa using Af_le f hf hx 1
      rw [(Submodule.Quotient.mk_eq_zero _).2 this, map_zero]
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have : x = op x • (1 : A) := by simp
    change g (Submodule.Quotient.mk x) = 0
    conv_lhs => rw [this, Submodule.Quotient.mk_smul, map_smul, h1, smul_zero]
  · have : Module.Projective Aᵐᵒᵖ A := by
      let e : Aᵐᵒᵖ ≃ₗ[Aᵐᵒᵖ] A :=
        { toFun := unop, invFun := op, left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact Module.Projective.of_equiv e
    rw [← extend_iff f hf hfaith, ← ext_one_iff (AfA f), not_subsingleton_iff_nontrivial]
