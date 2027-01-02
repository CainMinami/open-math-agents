import OMAStatements.S_mo_124417_c2

open scoped MatrixGroups
open IntermediateField

namespace GroupFieldAnalogy

private theorem groupMaps (G : Type) [Group G] [Nontrivial G] :
    IsSimpleGroup G ↔ ∀ (H : Type) [Group H] (f : G →* H),
      f = 1 ∨ Function.Injective f := by
  constructor
  · intro h H _ f
    rw [← MonoidHom.ker_eq_top_iff, ← f.ker_eq_bot_iff]
    exact (h.eq_bot_or_eq_top_of_normal f.ker inferInstance).symm
  · intro h
    refine ⟨fun N hN => ?_⟩
    have q := h _ (QuotientGroup.mk' N)
    rw [← MonoidHom.ker_eq_top_iff, ← MonoidHom.ker_eq_bot_iff,
      QuotientGroup.ker_mk'] at q
    exact q.symm

private theorem groupCongruences (G : Type) [Group G] [Nontrivial G] :
    IsSimpleGroup G ↔ IsSimpleOrder (Con G) := by
  rw [groupMaps]
  constructor
  · intro h
    have : Nontrivial (Con G) := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne G
      refine ⟨⊥, ⊤, fun he => hxy ?_⟩
      change (⊥ : Con G) x y
      rw [he]
      trivial
    refine ⟨fun c => ?_⟩
    rcases h _ c.mk' with ht | hi
    · right
      apply top_unique
      intro x y _
      apply c.eq.mp
      change c.mk' x = c.mk' y
      rw [ht]
      rfl
    · left
      apply bot_unique
      intro x y hxy
      exact hi (c.eq.mpr hxy)
  · intro h H _ f
    rcases h.eq_bot_or_eq_top (Con.ker f) with hb | ht
    · right
      intro x y he
      have hh : Con.ker f x y := he
      rw [hb] at hh
      exact hh
    · left
      apply MonoidHom.ext
      intro x
      have hh : Con.ker f x 1 := by rw [ht]; trivial
      exact (show f x = f 1 from hh).trans (map_one f)

private theorem ringMaps (R : Type) [Ring R] [Nontrivial R] :
    IsSimpleRing R ↔ ∀ (S : Type) [Ring S] (f : R →ₙ+* S),
      f = 0 ∨ Function.Injective f := by
  constructor
  · intro h S _ f
    rcases h.simple.eq_bot_or_eq_top (TwoSidedIdeal.ker f) with hb | ht
    · exact Or.inr ((TwoSidedIdeal.ker_eq_bot f).mp hb)
    · left
      apply NonUnitalRingHom.ext
      intro x
      exact (TwoSidedIdeal.mem_ker f).mp (by rw [ht]; exact TwoSidedIdeal.mem_top R)
  · intro h
    apply IsSimpleRing.of_eq_bot_or_eq_top
    intro I
    rcases h _ I.ringCon.mk'.toNonUnitalRingHom with hz | hi
    · right
      apply top_unique
      intro x _
      apply (I.mem_iff x).mpr
      apply Quotient.eq'.mp
      change I.ringCon.mk'.toNonUnitalRingHom x = 0
      rw [hz]
      rfl
    · left
      rw [← I.ker_ringCon_mk', TwoSidedIdeal.ker_eq_bot]
      exact hi

private theorem largeField (F : Type) [Field F] (h : ¬ IsSimpleAddGroup F) :
    ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  by_contra! hall
  let s : Fin 3 → F := ![0, 1, -1]
  have hs : Function.Surjective s := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, hx.symm⟩
    rcases sq_eq_one_iff.mp (hall x hx) with h1 | h2
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩
  let : Finite F := Finite.of_surjective s hs
  let : Fintype F := Fintype.ofFinite F
  have h₁ : 1 < Fintype.card F := Fintype.one_lt_card
  have h₂ := Fintype.card_le_of_surjective s hs
  rw [Fintype.card_fin] at h₂
  apply h
  rw [AddCommGroup.is_simple_iff_prime_card, Nat.card_eq_fintype_card]
  interval_cases Fintype.card F <;> norm_num

open Matrix.SpecialLinearGroup in
private theorem additiveEmbedding (F : Type) [Field F] :
    ∃ u : Multiplicative F →* PSL(2, F), Function.Injective u := by
  let hij : (0 : Fin 2) ≠ 1 := zero_ne_one
  let t : Multiplicative F →* Matrix.SpecialLinearGroup (Fin 2) F :=
    { toFun := fun a => transvection hij a.toAdd
      map_one' := transvection_coeff_zero hij
      map_mul' := fun a b => transvection_add hij a.toAdd b.toAdd }
  let u : Multiplicative F →* PSL(2, F) :=
    (QuotientGroup.mk' (Subgroup.center _)).comp t
  refine ⟨u, (injective_iff_map_eq_one u).mpr ?_⟩
  intro a ha
  change (QuotientGroup.mk (transvection hij a.toAdd) : PSL(2, F)) = 1 at ha
  rw [QuotientGroup.eq_one_iff, transvection_mem_center_iff] at ha
  exact congrArg Multiplicative.ofAdd ha

private theorem galoisCriterion (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [Nontrivial (L ≃ₐ[K] L)] :
    IsSimpleGroup (L ≃ₐ[K] L) ↔
      ∀ E : IntermediateField K L, IsGalois K E → E = ⊥ ∨ E = ⊤ := by
  constructor
  · intro h E hE
    have he := IsGalois.fixedField_fixingSubgroup E
    rcases h.eq_bot_or_eq_top_of_normal E.fixingSubgroup inferInstance with hb | ht
    · right
      rw [hb, fixedField_bot] at he
      exact he.symm
    · left
      rw [ht, IsGalois.fixedField_top] at he
      exact he.symm
  · intro h
    refine ⟨fun N hN => ?_⟩
    have hn := fixingSubgroup_fixedField N
    rcases h (fixedField N) inferInstance with hb | ht
    · right
      rw [hb, fixingSubgroup_bot] at hn
      exact hn.symm
    · left
      rw [ht, fixingSubgroup_top] at hn
      exact hn.symm

open MvPolynomial

/- 左正则作用置换变量，固定变量 X 1 的群元只能是单位元。 -/
private noncomputable def variableAction (G : Type) [Group G] :
    MulSemiringAction G (MvPolynomial G ℚ) where
  smul g p := rename (g * ·) p
  one_smul p := by
    change rename (fun x : G => 1 * x) p = p
    simp only [one_mul]
    exact rename_id_apply p
  mul_smul g k p := by
    change rename (g * k * ·) p = rename (g * ·) (rename (k * ·) p)
    rw [rename_rename]
    simp only [Function.comp_def, mul_assoc]
  smul_zero g := map_zero (rename (g * ·))
  smul_add g x y := map_add (rename (g * ·)) x y
  smul_one g := map_one (rename (g * ·))
  smul_mul g x y := map_mul (rename (g * ·)) x y

private theorem fieldRealization (G : Type) [Group G] [Nontrivial G] :
    ∃ (L : Type) (_ : Field L) (K : Subfield L) (ρ : G →* (L ≃ₐ[K] L)),
      Function.Injective ρ ∧
      (Finite G → FiniteDimensional K L ∧ IsGalois K L ∧ Function.Surjective ρ ∧
        (IsSimpleGroup G ↔
          ∀ E : IntermediateField K L, IsGalois K E → E = ⊥ ∨ E = ⊤)) := by
  let B := MvPolynomial G ℚ
  let : MulSemiringAction G B := variableAction G
  let : FaithfulSMul G B := by
    constructor
    intro g k h
    have he := h (X 1)
    change rename (g * ·) (X 1 : MvPolynomial G ℚ) = rename (k * ·) (X 1) at he
    rw [rename_X, rename_X, mul_one, mul_one] at he
    exact X_injective he
  let L := FractionRing B
  let := IsFractionRing.mulSemiringAction G B L
  let := IsFractionRing.faithfulSMul G B L
  let K := FixedPoints.subfield G L
  let ρ := MulSemiringAction.toAlgAut G K L
  have hi : Function.Injective ρ := by
    intro g k h
    apply eq_of_smul_eq_smul (α := L)
    intro x
    exact DFunLike.congr_fun h x
  refine ⟨L, inferInstance, K, ρ, hi, fun hG => ?_⟩
  have hs : Function.Surjective ρ := FixedPoints.toAlgAut_surjective G L
  let e := MulEquiv.ofBijective ρ ⟨hi, hs⟩
  have : Nontrivial (L ≃ₐ[K] L) := e.symm.toEquiv.nontrivial
  exact ⟨inferInstance, inferInstance, hs, e.isSimpleGroup_congr.trans (galoisCriterion K L)⟩

end GroupFieldAnalogy

open GroupFieldAnalogy

theorem OMA.solution : type_of% @OMA.S_mo_124417_c2.main := by
  refine ⟨fun G _ _ => ⟨groupCongruences G, groupMaps G⟩, ?_,
    isSimpleRing_iff_isField, ?_, fieldRealization⟩
  · intro R _ _
    exact ⟨(isSimpleRing_iff R).trans TwoSidedIdeal.orderIsoRingCon.isSimpleOrder_iff,
      ringMaps R⟩
  · intro F _
    refine ⟨AddCommGroup.is_simple_iff_prime_card, fun h => ?_⟩
    have ha := largeField F h
    refine ⟨Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' ha, ?_, additiveEmbedding F⟩
    intro hc
    have he := (commutator_eq_bot_iff _).mpr hc
    rw [SL2Simple.PSL_commutator_eq_top ha] at he
    exact top_ne_bot he
