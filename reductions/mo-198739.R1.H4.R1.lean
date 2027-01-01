import OMAReductions.R_mo_198739_R1
import Mathlib

-- Credit: @kumagi
open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj
open IntermediateField

namespace OMA.R_mo_198739_R1_H4_R1


/-- Descent for fixed points, with no geometric hypotheses on X. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] (H : Subgroup (L ≃ₐ[ℚ] L))
    (X : Scheme.{0}) (p : Spec (CommRingCat.of L) ⟶ X),
    (∀ σ : H, Spec.map (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom) ≫ p = p) →
    ∃ q : Spec (CommRingCat.of (fixedField H)) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap (fixedField H) L)) ≫ q = p

/-- A nonzero trace test inside arbitrary finite Galois extensions. The point
can depend on the perfect subgroup. Products denote the group law on A(L). -/
def H2 : Prop :=
  let S := Spec (CommRingCat.of ℚ)
  ∀ (A : Over S) [GrpObj A] [IsCommMonObj A],
    IsProper A.hom → GeometricallyIntegral A.hom → 2 ≤ topologicalKrullDim A.left →
    (∀ (C : Over S) [GrpObj C] (g : C ⟶ A),
      IsProper C.hom → GeometricallyIntegral C.hom →
      0 < topologicalKrullDim C.left → IsClosedImmersion g.left → IsMonHom g →
      topologicalKrullDim A.left ≤ topologicalKrullDim C.left) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
      ∀ (H : Subgroup (L ≃ₐ[ℚ] L)) [Group.IsPerfect H] [Fintype H],
        let s := Spec.map (CommRingCat.ofHom (algebraMap ℚ L))
        let X := Over.mk s
        ∃ (p : X ⟶ A) (D : H → (X ⟶ X)),
          (∀ σ, (D σ).left = Spec.map (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom)) ∧
          (∏ σ, D σ ≫ p).left ≠ s ≫ η[A].left

theorem descend : H1 := by
  intro L _ _ H X p hp
  obtain ⟨⟨x,f⟩, rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective p
  simp only [Scheme.SpecToEquivOfField_symm_apply] at hp ⊢
  have hf (z : X.residueField x) : f.hom z ∈ fixedField H := by
    apply (mem_fixedField_iff _ _).mpr
    intro σ hσ
    have h := hp ⟨σ,hσ⟩
    rw [← Category.assoc, ← Spec.map_comp, cancel_mono, Spec.map_inj] at h
    exact congrArg (fun g => g.hom z) h
  let g := f.hom.codRestrict (fixedField H) hf
  refine ⟨Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecResidueField x, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

lemma stable (G : Type) [Group G] [Finite G] :
    ∃ n : ℕ, Group.IsPerfect (derivedSeries G n) := by
  obtain ⟨a,b,hne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (derivedSeries G)
  have step {i j : ℕ} (h : i < j) (e : derivedSeries G i = derivedSeries G j) :
      Group.IsPerfect (derivedSeries G i) := by
    rw [Subgroup.isPerfect_iff, ← derivedSeries_succ]
    exact le_antisymm (derivedSeries_antitone G (by omega))
      (e.le.trans (derivedSeries_antitone G h))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a,step h eq⟩
  · exact ⟨b,step h eq.symm⟩

lemma quotient (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    [IsGalois ℚ L] (n : ℕ) :
    let E := fixedField (derivedSeries (L ≃ₐ[ℚ] L) n)
    letI : Algebra ℚ E := E.algebra'
    Group.IsSolvable (E ≃ₐ[ℚ] E) := by
  let H := derivedSeries (L ≃ₐ[ℚ] L) n
  let E := fixedField H
  have : H.Normal := derivedSeries_normal _ _
  let instE : Algebra ℚ E := E.algebra'
  have : IsGalois ℚ E := IsGalois.of_fixedField_normal_subgroup H
  refine ⟨n, le_bot_iff.mp ?_⟩
  refine (derivedSeries_le_map_derivedSeries
    (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) L) n).trans ?_
  apply le_of_eq
  rw [Subgroup.map_eq_bot_iff, IntermediateField.restrictNormalHom_ker,
    fixingSubgroup_fixedField]


lemma base_unique {L : Type} [Field L]
    (s t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of ℚ)) : s = t := by
  rw [← Spec.map_preimage s, ← Spec.map_preimage t, Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext_rat _ _)

lemma trace_fixed {S : Scheme.{0}} {A X : Over S} [GrpObj A] [IsCommMonObj A]
    {H : Type} [Group H] [Fintype H] (D : H → (X ⟶ X))
    (hd : ∀ g h : H, D g ≫ D h = D (g*h)) (p : X ⟶ A) (g : H) :
    D g ≫ (∏ h, D h ≫ p) = ∏ h, D h ≫ p := by
  let u : (X ⟶ A) →* (X ⟶ A) :=
    { toFun := fun x => D g ≫ x
      map_one' := comp_one _
      map_mul' := fun x y => comp_mul _ _ _ }
  change u _ = _
  rw [map_prod]
  apply Fintype.prod_equiv (Equiv.mulLeft g)
  intro h
  change D g ≫ D h ≫ p = D (g*h) ≫ p
  rw [← Category.assoc, hd]


/-- A trace over the stationary derived subgroup descends to a solvable
Galois field. No faithfulness assumption on the action is necessary. -/
theorem main : H1 → H2 → OMA.R_mo_198739_R1.H4 := by
  intro descent traces A ga proper integral dim simple
  have comm := isCommMonObj_of_isProper_of_geometricallyIntegral A
  obtain ⟨L,fieldL,algL,finL,galL,hL⟩ := traces A proper integral dim simple
  obtain ⟨n,perf⟩ := stable (L ≃ₐ[ℚ] L)
  let H := derivedSeries (L ≃ₐ[ℚ] L) n
  let E := fixedField H
  let instE : Algebra ℚ E := E.algebra'
  have normal : H.Normal := derivedSeries_normal _ _
  have galE : IsGalois ℚ E := IsGalois.of_fixedField_normal_subgroup H
  let s := Spec.map (CommRingCat.ofHom (algebraMap ℚ L))
  let X := Over.mk s
  let fH : Fintype H := Fintype.ofFinite H
  obtain ⟨p,D,hd,ne⟩ := hL H
  have law (g h : H) : D g ≫ D h = D (g*h) := by
    ext1
    rw [Over.comp_left, hd, hd, hd, ← Spec.map_comp]
    rfl
  let t : X ⟶ A := ∏ h, D h ≫ p
  have inv (σ : H) :
      Spec.map (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom) ≫ t.left = t.left := by
    rw [← hd, ← Over.comp_left, show D σ ≫ t = t from trace_fixed D law p σ]
  obtain ⟨q,hq⟩ := descent L H A.left t.left inv
  refine ⟨E, inferInstance, instE, inferInstance, galE, quotient L n, q, base_unique _ _, ?_⟩
  intro he
  apply ne
  change t.left = s ≫ η[A].left
  rw [← hq, he, ← Category.assoc]
  exact congrArg (fun f => f ≫ η[A].left) (base_unique _ _)

/-- Conversely every perfect subgroup of a solvable witness group is trivial,
so the single conjugate of the given nonidentity point supplies the trace. -/
theorem necessary (sol : OMA.R_mo_198739_R1.H4) : H2 := by
  intro A ga comm proper integral dim simple
  obtain ⟨L,fieldL,algL,finL,galL,solv,p,hover,ne⟩ := sol A proper integral dim simple
  refine ⟨L, fieldL, algL, finL, galL, ?_⟩
  intro H perfect ft
  have sub : Subsingleton H := by
    by_contra! hn
    exact Group.IsPerfect.not_isSolvable H inferInstance
  let s := Spec.map (CommRingCat.ofHom (algebraMap ℚ L))
  let X := Over.mk s
  let q : X ⟶ A := Over.homMk p hover
  refine ⟨q, fun _ => 𝟙 X, ?_, ?_⟩
  · intro σ
    rw [Subsingleton.elim σ 1]
    change 𝟙 (Spec (CommRingCat.of L)) = Spec.map (𝟙 (CommRingCat.of L))
    rw [Spec.map_id]
  · have e : (∏ _σ : H, (𝟙 X) ≫ q) = q := by
      have hcard : Fintype.card H = 1 := Fintype.card_eq_one_iff.mpr ⟨1,fun _ => Subsingleton.elim _ _⟩
      simp [hcard]
    rw [e]
    exact ne

end OMA.R_mo_198739_R1_H4_R1

