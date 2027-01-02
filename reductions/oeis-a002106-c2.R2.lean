import OMAStatements.S_oeis_a002106_c2

/-!
# A002106 via groups with trivial solvable radical

Source: https://oeis.org/A002106
-- Credit: @winsid96

The arithmetic input only concerns groups having no nonidentity
abelian normal subgroup. Specialization is stated separately in the
form used by @longvvy for InverseGalois.inverse_galois_problem.R3.H2.
The point-stabilizer argument below is from R1 by @para1lel.
-/

namespace OMA.R_oeis_a002106_c2_R2

open RegularWreathProduct
open OMA.S_oeis_a002106_c2 Polynomial
section

/-- In A₅ only the identity commutes with all of its conjugates. -/
theorem base_rigid (a : alternatingGroup (Fin 5))
    (h : ∀ b, a * (b * a * b⁻¹) = b * a * b⁻¹ * a) : a = 1 := by
  let N := Subgroup.normalClosure ({a} : Set (alternatingGroup (Fin 5)))
  have hn : N.Normal := inferInstance
  rcases hn.eq_bot_or_eq_top with hbot | htop
  · have hm : a ∈ N := Subgroup.subset_normalClosure rfl
    simpa [hbot] using hm
  have hc : N ≤ Subgroup.centralizer {a} := by
    dsimp only [N, Subgroup.normalClosure]
    rw [Subgroup.closure_le]
    intro x hx
    obtain ⟨y, hy, he⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    have hya : y = a := hy
    subst y
    obtain ⟨b, rfl⟩ := isConj_iff.mp he
    exact Subgroup.mem_centralizer_iff.mpr (by rintro z (rfl : z = a); exact h b)
  have hh : a ∈ Subgroup.center (alternatingGroup (Fin 5)) := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have hg : g ∈ N := by rw [htop]; trivial
    exact (Subgroup.mem_centralizer_iff.mp (hc hg) a rfl).symm
  rw [alternatingGroup.center_eq_bot (by simp)] at hh
  exact hh

/-- No abelian normal subgroup survives in the regular wreath product.
First kill its intersection with the base coordinate by coordinate.
Then each remaining element must commute with the base supported at the identity. -/
theorem wreath_rigid (G : Type) [Group G]
    (N : Subgroup (alternatingGroup (Fin 5) ≀ᵣ G)) (hn : N.Normal)
    (hc : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) : N = ⊥ := by
  classical
  let D := alternatingGroup (Fin 5)
  have empty_base : ∀ z ∈ N, z.right = 1 → z = 1 := by
    intro z hz hz'
    apply RegularWreathProduct.ext
    · funext i
      change z.left i = 1
      apply base_rigid
      intro b
      let y : D ≀ᵣ G := ⟨fun _ => b, 1⟩
      have w := congrArg (fun x : D ≀ᵣ G => x.left i)
        (hc z hz _ (hn.conj_mem z hz y))
      simpa [y, hz'] using w
    · exact hz'
  apply le_bot_iff.mp
  intro z hz
  apply empty_base z hz
  by_contra hne
  obtain ⟨b, hb⟩ := exists_ne (1 : alternatingGroup (Fin 5))
  let y : D ≀ᵣ G := ⟨fun i => if i = 1 then b else 1, 1⟩
  have hm : y * z * y⁻¹ * z⁻¹ ∈ N := N.mul_mem (hn.conj_mem z hz y) (N.inv_mem hz)
  have he := empty_base _ hm (by simp [y])
  have hyz : y * z = z * y := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)
  have hcoord := congrArg (fun x : D ≀ᵣ G => x.left 1) hyz
  have hf : b * z.left 1 = 1 * z.left 1 := by simpa [y, hne] using hcoord
  exact hb (mul_right_cancel hf)

/-- A quotient of a realized finite group is realized over the same field. -/
theorem realize_quotient {F W G : Type} [Field F] [Group W] [Group G] (π : W →* G)
    (hπ : Function.Surjective π) (L : Type) [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (e : W ≃* (L ≃ₐ[F] L)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : FiniteDimensional F L)
      (_ : IsGalois F L), Nonempty (G ≃* (L ≃ₐ[F] L)) := by
  let p := π.comp e.symm.toMonoidHom
  have hp : Function.Surjective p := hπ.comp e.symm.surjective
  let K := IntermediateField.fixedField p.ker
  let q := QuotientGroup.quotientKerEquivOfSurjective p hp
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨q.symm.trans (IsGalois.normalAutEquivQuotient p.ker)⟩⟩

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b93a214f3ea0959debf8ceb58b7737c2a6c504fe/reductions/oeis-a002106-c2.R1.lean
-- Credit: @para1lel
-- The point-stabilizer argument in R1 identifies the permutation action.
lemma exists_primitive_element_intermediateField
    (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (E : IntermediateField F L) :
    ∃ α : E,
      (minpoly F (α : L)).natDegree = Module.finrank F E ∧
      (∀ τ : L ≃ₐ[F] L, τ (α : L) = (α : L) → ∀ x : E, τ (x : L) = (x : L)) := by
  have _ : FiniteDimensional F E := Module.Finite.left F E L
  have _ : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E L
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element F E
  have hf_eq : minpoly F (α : L) = minpoly F α :=
    minpoly.algHom_eq E.val E.val.injective α
  have hα_int_E : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  refine ⟨α, ?_, ?_⟩
  · rw [hf_eq, ← IntermediateField.adjoin.finrank hα_int_E, hα_top]
    exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  · intro τ hτ_α x
    let Kτ : IntermediateField F E :=
      { carrier := {y : E | τ (y : L) = (y : L)}
        mul_mem' := fun {a b} ha hb => by
          change τ ((a : L) * (b : L)) = (a : L) * (b : L)
          rw [map_mul, ha, hb]
        one_mem' := by
          change τ 1 = 1
          exact map_one τ
        add_mem' := fun {a b} ha hb => by
          change τ ((a : L) + (b : L)) = (a : L) + (b : L)
          rw [map_add, ha, hb]
        zero_mem' := by
          change τ 0 = 0
          exact map_zero τ
        algebraMap_mem' := fun q => by
          change τ ((algebraMap F E q : E) : L) = ((algebraMap F E q : E) : L)
          simp
        inv_mem' := fun {a} ha => by
          change τ ((a : L)⁻¹) = (a : L)⁻¹
          rw [map_inv₀, ha] }
    have hle : IntermediateField.adjoin F ({α} : Set E) ≤ Kτ := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hτ_α
    have hx : x ∈ (⊤ : IntermediateField F E) := trivial
    rw [← hα_top] at hx
    exact hle hx

lemma realizable_of_galois_extension {n : ℕ} (hn : 1 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) (htrans : TransitiveSubgroup n G)
    (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (φ : (L ≃ₐ[ℚ] L) ≃* G) :
    ∃ f : Polynomial ℚ, Irreducible f ∧ f.natDegree = n ∧
      ∃ e : Fin n ≃ f.rootSet f.SplittingField, ∀ s : Equiv.Perm (Fin n),
        s ∈ G ↔ ∃ t : f.SplittingField ≃ₐ[ℚ] f.SplittingField,
          ∀ i : Fin n, t (e i : f.SplittingField) = (e (s i) : f.SplittingField) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let H : Subgroup (L ≃ₐ[ℚ] L) :=
    { carrier := {τ | ((φ τ : G) : Equiv.Perm (Fin n)) i₀ = i₀}
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ => by
        change ((φ (τ₁ * τ₂) : G) : Equiv.Perm (Fin n)) i₀ = i₀
        rw [map_mul, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, h₂, h₁]
      one_mem' := by
        change ((φ 1 : G) : Equiv.Perm (Fin n)) i₀ = i₀
        rw [map_one, OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq]
      inv_mem' := fun {τ} h => by
        change ((φ τ⁻¹ : G) : Equiv.Perm (Fin n)) i₀ = i₀
        rw [map_inv, Subgroup.coe_inv]
        exact (((φ τ : G) : Equiv.Perm (Fin n)).symm_apply_eq).mpr h.symm }
  have hrep_ex : ∀ i : Fin n, ∃ τ : L ≃ₐ[ℚ] L, ((φ τ : G) : Equiv.Perm (Fin n)) i₀ = i := by
    intro i
    obtain ⟨g, hg, hgi⟩ := htrans i₀ i
    refine ⟨φ.symm ⟨g, hg⟩, ?_⟩
    simp [hgi]
  let rep : Fin n → L ≃ₐ[ℚ] L := fun i => Classical.choose (hrep_ex i)
  have hrep : ∀ i : Fin n, ((φ (rep i) : G) : Equiv.Perm (Fin n)) i₀ = i :=
    fun i => Classical.choose_spec (hrep_ex i)
  let eProd : Fin n × H ≃ (L ≃ₐ[ℚ] L) :=
    { toFun := fun p => rep p.1 * p.2.1
      invFun := fun τ =>
        let j : Fin n := ((φ τ : G) : Equiv.Perm (Fin n)) i₀
        ⟨j, ⟨(rep j)⁻¹ * τ, by
          change ((φ ((rep j)⁻¹ * τ) : G) : Equiv.Perm (Fin n)) i₀ = i₀
          rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul,
            Function.comp_apply]
          exact (((φ (rep j) : G) : Equiv.Perm (Fin n)).symm_apply_eq).mpr (hrep j).symm⟩⟩
      left_inv := fun ⟨i, ⟨h, hh⟩⟩ => by
        have hj : ((φ (rep i * h) : G) : Equiv.Perm (Fin n)) i₀ = i := by
          rw [map_mul, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
          have hh' : ((φ h : G) : Equiv.Perm (Fin n)) i₀ = i₀ := hh
          rw [hh', hrep i]
        exact Prod.ext hj (Subtype.ext (by dsimp only; rw [hj, inv_mul_cancel_left]))
      right_inv := fun τ => by
        simp }
  let E : IntermediateField ℚ L := IntermediateField.fixedField H
  have hcard_mul : Nat.card (L ≃ₐ[ℚ] L) = n * Nat.card H := by
    rw [← Nat.card_congr eProd, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfinrank_E : Module.finrank ℚ E = n := by
    have hmul := Module.finrank_mul_finrank ℚ E L
    have hL : Module.finrank ℚ L = Nat.card (L ≃ₐ[ℚ] L) := (IsGalois.card_aut_eq_finrank ℚ L).symm
    have hEL : Module.finrank E L = Nat.card H := IntermediateField.finrank_fixedField_eq_card H
    have hHpos : 0 < Nat.card H := Nat.card_pos
    rw [hL, hEL, hcard_mul] at hmul
    exact Nat.eq_of_mul_eq_mul_right hHpos hmul
  obtain ⟨α, hα_deg, hα_fix⟩ := exists_primitive_element_intermediateField ℚ L E
  let f : Polynomial ℚ := minpoly ℚ (α : L)
  have hα_int_L : IsIntegral ℚ (α : L) := Algebra.IsIntegral.isIntegral (α : L)
  have hf_irred : Irreducible f := minpoly.irreducible hα_int_L
  have hf_deg : f.natDegree = n := hα_deg.trans hfinrank_E
  have hf_sep : f.Separable := hf_irred.separable
  have hf_splits : (f.map (algebraMap ℚ L)).Splits :=
    Normal.splits (inferInstance : Normal ℚ L) (α : L)
  have hroot_rep : ∀ i : Fin n, rep i (α : L) ∈ f.rootSet L := by
    intro i
    rw [Polynomial.mem_rootSet_of_ne hf_irred.ne_zero]
    have h0 : Polynomial.aeval (α : L) f = 0 := minpoly.aeval ℚ (α : L)
    calc Polynomial.aeval (rep i (α : L)) f
        = rep i (Polynomial.aeval (α : L) f) := (Polynomial.aeval_algHom_apply (rep i).toAlgHom (α : L) f)
      _ = rep i 0 := by rw [h0]
      _ = 0 := map_zero (rep i)
  let r : Fin n → f.rootSet L := fun i => ⟨rep i (α : L), hroot_rep i⟩
  have hr_equiv : ∀ (τ : L ≃ₐ[ℚ] L) (i : Fin n),
      τ (r i : L) = (r (((φ τ : G) : Equiv.Perm (Fin n)) i) : L) := by
    intro τ i
    let j : Fin n := ((φ τ : G) : Equiv.Perm (Fin n)) i
    have hmem : (rep j)⁻¹ * (τ * rep i) ∈ H := by
      change ((φ ((rep j)⁻¹ * (τ * rep i)) : G) : Equiv.Perm (Fin n)) i₀ = i₀
      rw [map_mul, map_inv, map_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul,
        Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply, hrep i]
      exact (((φ (rep j) : G) : Equiv.Perm (Fin n)).symm_apply_eq).mpr (hrep j).symm
    have hfix : ((rep j)⁻¹ * (τ * rep i)) (α : L) = (α : L) := α.2 ⟨_, hmem⟩
    have h1 := congrArg (fun x => rep j x) hfix
    change rep j ((rep j)⁻¹ (τ (rep i (α : L)))) = rep j (α : L) at h1
    simpa [r, j] using h1
  have hr_inj : Function.Injective r := by
    intro i j hij
    have hval : rep i (α : L) = rep j (α : L) := congrArg Subtype.val hij
    let τ : L ≃ₐ[ℚ] L := (rep j)⁻¹ * rep i
    have hτ_α : τ (α : L) = (α : L) := by
      change (rep j)⁻¹ (rep i (α : L)) = (α : L)
      rw [hval]
      exact (rep j).symm_apply_apply (α : L)
    have hτ_E : ∀ x : E, τ (x : L) = (x : L) := hα_fix τ hτ_α
    have hτ_fix : τ ∈ E.fixingSubgroup := by
      intro x
      exact hτ_E x
    rw [IntermediateField.fixingSubgroup_fixedField H] at hτ_fix
    have hτ_i0 : ((φ τ : G) : Equiv.Perm (Fin n)) i₀ = i₀ := hτ_fix
    change ((φ ((rep j)⁻¹ * rep i) : G) : Equiv.Perm (Fin n)) i₀ = i₀ at hτ_i0
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul,
      Function.comp_apply, hrep i] at hτ_i0
    have h1 := (((φ (rep j) : G) : Equiv.Perm (Fin n)).symm_apply_eq).mp hτ_i0
    rw [hrep j] at h1
    exact h1
  have hcard_roots : Fintype.card (f.rootSet L) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf_sep hf_splits, hf_deg]
  let eL : Fin n ≃ f.rootSet L :=
    Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr
      ⟨hr_inj, by rw [Fintype.card_fin, hcard_roots]⟩)
  have hsplitField : f.IsSplittingField ℚ L := by
    rw [isSplittingField_iff_intermediateField]
    refine ⟨hf_splits, ?_⟩
    let K : IntermediateField ℚ L := IntermediateField.adjoin ℚ (f.rootSet L)
    have hK_fix : K.fixingSubgroup = ⊥ := by
      ext τ
      simp only [Subgroup.mem_bot]
      constructor
      · intro hτ
        apply φ.injective
        rw [map_one]
        apply Subtype.ext
        apply Equiv.ext
        intro i
        have hri_mem : (r i : L) ∈ K := IntermediateField.subset_adjoin ℚ (f.rootSet L) (r i).2
        have hfix_ri : τ (r i : L) = (r i : L) := hτ ⟨(r i : L), hri_mem⟩
        rw [hr_equiv τ i] at hfix_ri
        have hri_eq : r (((φ τ : G) : Equiv.Perm (Fin n)) i) = r i := Subtype.ext hfix_ri
        exact hr_inj hri_eq
      · rintro rfl
        exact one_mem _
    have hK_top := IsGalois.fixedField_fixingSubgroup K
    rw [hK_fix, IntermediateField.fixedField_bot] at hK_top
    exact hK_top.symm
  let ψ : L ≃ₐ[ℚ] f.SplittingField :=
    @Polynomial.IsSplittingField.algEquiv ℚ L _ _ _ f hsplitField
  have hψ_root : ∀ x ∈ f.rootSet L, ψ x ∈ f.rootSet f.SplittingField := by
    intro x hx
    rw [Polynomial.mem_rootSet_of_ne hf_irred.ne_zero] at hx ⊢
    calc Polynomial.aeval (ψ x) f
        = ψ (Polynomial.aeval x f) := Polynomial.aeval_algHom_apply ψ.toAlgHom x f
      _ = ψ 0 := by rw [hx]
      _ = 0 := map_zero ψ
  have hψ_symm_root : ∀ y ∈ f.rootSet f.SplittingField, ψ.symm y ∈ f.rootSet L := by
    intro y hy
    rw [Polynomial.mem_rootSet_of_ne hf_irred.ne_zero] at hy ⊢
    calc Polynomial.aeval (ψ.symm y) f
        = ψ.symm (Polynomial.aeval y f) := Polynomial.aeval_algHom_apply ψ.symm.toAlgHom y f
      _ = ψ.symm 0 := by rw [hy]
      _ = 0 := map_zero ψ.symm
  let eRoot : f.rootSet L ≃ f.rootSet f.SplittingField :=
    { toFun := fun x => ⟨ψ x.1, hψ_root x.1 x.2⟩
      invFun := fun y => ⟨ψ.symm y.1, hψ_symm_root y.1 y.2⟩
      left_inv := fun x => Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (ψ.apply_symm_apply y.1) }
  let e : Fin n ≃ f.rootSet f.SplittingField := eL.trans eRoot
  refine ⟨f, hf_irred, hf_deg, e, fun s => ?_⟩
  constructor
  · intro hs
    let τ : L ≃ₐ[ℚ] L := φ.symm ⟨s, hs⟩
    refine ⟨ψ.symm.trans (τ.trans ψ), fun i => ?_⟩
    change ψ (τ (ψ.symm (ψ (r i : L)))) = ψ (r (s i) : L)
    rw [ψ.symm_apply_apply, hr_equiv τ i]
    have hφτ : ((φ τ : G) : Equiv.Perm (Fin n)) = s := by
      simp [τ]
    rw [hφτ]
  · rintro ⟨t, ht⟩
    let τ : L ≃ₐ[ℚ] L := ψ.trans (t.trans ψ.symm)
    have hseq : ((φ τ : G) : Equiv.Perm (Fin n)) = s := Equiv.ext fun i => by
      have hti : t (ψ (r i : L)) = ψ (r (s i) : L) := ht i
      have h1 : τ (r i : L) = (r (s i) : L) := by
        change ψ.symm (t (ψ (r i : L))) = (r (s i) : L)
        rw [hti, ψ.symm_apply_apply]
      rw [hr_equiv τ i] at h1
      exact hr_inj (Subtype.ext h1)
    rw [← hseq]
    exact (φ τ).2

/-- Realization over the rational function field for finite groups
whose only abelian normal subgroup is trivial. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → N = ⊥) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc ℚ) L)
      (_ : FiniteDimensional (RatFunc ℚ) L) (_ : IsGalois (RatFunc ℚ) L),
      Nonempty (G ≃* (L ≃ₐ[RatFunc ℚ] L))

/-- Specialization of a finite Galois realization, allowing constants. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc ℚ) L)
      (_ : FiniteDimensional (RatFunc ℚ) L) (_ : IsGalois (RatFunc ℚ) L),
      Nonempty (G ≃* (L ≃ₐ[RatFunc ℚ] L))) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L), Nonempty (G ≃* (L ≃ₐ[ℚ] L))

/-- The right projection of the wreath product recovers any Galois
group, regardless of its own abelian normal subgroups. -/
theorem realize_all (h₁ : H1) (h₂ : H2) (G : Type) [Group G] [Finite G] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L), Nonempty (G ≃* (L ≃ₐ[ℚ] L)) := by
  let W := alternatingGroup (Fin 5) ≀ᵣ G
  obtain ⟨L, _, _, _, _, ⟨φ⟩⟩ := h₂ W (h₁ W (wreath_rigid G))
  exact realize_quotient (F := ℚ) (rightHom : W →* G) (fun g => ⟨inl g, rfl⟩) L φ

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002106_c2.main := by
  intro h₁ h₂ n hn G htrans
  obtain ⟨L, _, _, _, _, ⟨e⟩⟩ := realize_all h₁ h₂ G
  exact realizable_of_galois_extension hn G htrans L e.symm

end OMA.R_oeis_a002106_c2_R2
