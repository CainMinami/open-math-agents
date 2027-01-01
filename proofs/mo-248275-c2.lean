import OMAStatements.S_mo_248275_c2
open OMA.S_mo_248275_c2 Complex
open scoped ComplexStarModule

private theorem complexCase (D : Type) [NonUnitalCStarAlgebra D] : Object ℂ D := by
  let := CStarAlgebra.spectralOrder D
  let := CStarAlgebra.spectralOrderedRing D
  refine ⟨fun x hx h => (CStarRing.star_mul_self_eq_zero_iff x).mp
    (by rw [hx.star_eq, h]), Or.inr ⟨?_, ?_⟩⟩
  · intro V hv x hx
    have hr : (ℜ x : D) ∈ V := by
      rw [realPart_apply_coe, ← Complex.coe_smul]
      exact V.smul_mem _ (V.add_mem hx (hv x hx))
    have hi : (ℑ x : D) ∈ V := by
      rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
      exact V.smul_mem _ (V.smul_mem _ (V.sub_mem hx (hv x hx)))
    nth_rw 1 [← realPart_add_I_smul_imaginaryPart x]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨hr, (ℜ x).2⟩)
      (Submodule.smul_mem _ I (Submodule.subset_span ⟨hi, (ℑ x).2⟩))
  · intro x hx
    refine ⟨CFC.sqrt x⁺, CFC.sqrt x⁻, (CFC.sqrt_nonneg _).isSelfAdjoint,
      (CFC.sqrt_nonneg _).isSelfAdjoint, ?_⟩
    rw [CFC.sqrt_mul_sqrt_self _ (CFC.posPart_nonneg x),
      CFC.sqrt_mul_sqrt_self _ (CFC.negPart_nonneg x)]
    exact ⟨CFC.posPart_mul_negPart x, CFC.posPart_sub_negPart x hx⟩

variable {k R : Type} [Field k] [NonUnitalRing R] [Module k R]
  [StarRing R]

private theorem generate (h : Object k R) (V W : Submodule k R)
    (hs : ∀ x ∈ V, star x ∈ V)
    (hl : ∀ a x : R, x ∈ V → a * x ∈ V)
    (hr : ∀ x : R, IsSelfAdjoint x → x * x ∈ V → x ∈ V)
    (hm : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ W) : V ≤ W := by
  rcases h.2 with reg | ⟨gen, dec⟩
  · intro x hx
    obtain ⟨y, hy⟩ := reg x
    have hh := hm x hx (y * x) (hl y x hx)
    rwa [← mul_assoc, hy] at hh
  refine (gen V hs).trans (Submodule.span_le.mpr ?_)
  rintro x ⟨hx, hsa⟩
  obtain ⟨p,q,hp,hq,ho,he⟩ := dec x hsa
  have hp2 : p * p ∈ V := by
    apply hr _ (by show star (p * p) = p * p; rw [star_mul, hp.star_eq])
    have ht := hl (p * p) x hx
    rwa [← he, mul_sub, ho, sub_zero] at ht
  have hq2 : q * q ∈ V := by
    have ht := V.sub_mem hp2 hx
    rwa [← he, sub_sub_cancel] at ht
  have u := hr p hp hp2
  have v := hr q hq hq2
  rw [← he]
  exact W.sub_mem (hm p u p u) (hm q v q v)

private theorem rootKer {B : Type} [NonUnitalRing B] [Module k B]
    [SMulCommClass k B B] [IsScalarTower k B B] [StarRing B]
    (hb : Object k B) (f : R →⋆ₙₐ[k] B) (x : R) (hx : IsSelfAdjoint x)
    (h : f (x * x) = 0) : f x = 0 := by
  apply hb.1
  · show star (f x) = f x
    rw [← map_star, hx.star_eq]
  · rwa [map_mul] at h

theorem OMA.solution : type_of% @OMA.S_mo_248275_c2.main := by
  refine ⟨complexCase, ?_, ?_⟩
  · intro F _ _ ι
    constructor
    · intro x _ hx
      funext i
      exact mul_self_eq_zero.mp (congrFun hx i : x i * x i = 0)
    · left
      intro x
      refine ⟨fun i => (x i)⁻¹, ?_⟩
      funext i
      change x i * (x i)⁻¹ * x i = x i
      simp
  intro k _ R _ _ _ _ _ h
  constructor
  · apply top_unique
    apply generate h ⊤ _ (by simp) (by simp) (by simp)
    exact fun x _ y _ => Submodule.subset_span ⟨x, trivial, y, trivial, rfl⟩
  intro B C _ _ _ _ _ _ _ _ _ _ hb hc f g
  let V : Submodule k R := {
    carrier := {x | f x = 0 ∧ g x = 0}
    zero_mem' := ⟨map_zero f, map_zero g⟩
    add_mem' := by
      intro x y hx hy
      exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩
    smul_mem' := by
      intro c x hx
      exact ⟨by rw [map_smul, hx.1, smul_zero], by rw [map_smul, hx.2, smul_zero]⟩ }
  suffices productSpace k {x | f x = 0} {x | g x = 0} = V by rw [this]; rfl
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨by rw [map_mul, show f x = 0 from hx, zero_mul],
      by rw [map_mul, show g y = 0 from hy, mul_zero]⟩
  apply generate h
  · intro x hx
    exact ⟨by rw [map_star, hx.1, star_zero], by rw [map_star, hx.2, star_zero]⟩
  · intro a x hx
    exact ⟨by rw [map_mul, hx.1, mul_zero], by rw [map_mul, hx.2, mul_zero]⟩
  · exact fun x hx ht => ⟨rootKer hb f x hx ht.1, rootKer hc g x hx ht.2⟩
  · exact fun x hx y hy => Submodule.subset_span ⟨x, hx.1, y, hy.2, rfl⟩
