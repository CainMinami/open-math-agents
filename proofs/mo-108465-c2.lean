import OMAStatements.S_mo_108465_c2

open Module IntermediateField

namespace Elementary108465

/- 只用乘法特征的线性无关性来计算自同构数的上界。 -/
variable {K L : Type} [Field K] [Field L] [Algebra K L]

private theorem independentAut (K L : Type) [Field K] [Field L] [Algebra K L] :
    LinearIndependent L (fun σ : L ≃ₐ[K] L => σ.toAlgHom.toLinearMap) :=
  (linearIndependent_toLinearMap K L L).comp AlgEquiv.toAlgHom
    (fun _ _ h => AlgEquiv.ext fun x => DFunLike.congr_fun h x)

private theorem count {ι V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {f : ι → V} (h : LinearIndependent L f) : Nat.card ι ≤ finrank L V := by
  let : Fintype ι := @Fintype.ofFinite ι h.finite
  rw [Nat.card_eq_fintype_card]
  exact h.fintype_card_le_finrank

private theorem autFinite (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : Finite (L ≃ₐ[K] L) :=
  (independentAut K L).finite

private theorem homCount {A ι : Type} [Field A] [Algebra K A] [FiniteDimensional K A]
    {f : ι → A →ₗ[K] L} (hi : LinearIndependent L f) : Nat.card ι ≤ finrank K A :=
  (count hi).trans_eq (finrank_linearMap_self K L A)

private theorem autBound (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : Nat.card (L ≃ₐ[K] L) ≤ finrank K L :=
  (count (independentAut K L)).trans_eq (finrank_linearMap_self K L L)

/- 独立的轨道列位于 L^G 中。对每个有限独立集应用此界，故无需预设扩张有限。 -/
private theorem orbitBound (G L : Type) [Group G] [Field L] [MulSemiringAction G L]
    [Finite G] (h : ∀ s : Finset L, LinearIndepOn (FixedPoints.subfield G L) id (s : Set L) →
      LinearIndepOn L (fun x (g : G) => g • x) (s : Set L)) :
    finrank (FixedPoints.subfield G L) L ≤ Nat.card G := by
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ← @Nat.cast_le Cardinal, finrank_eq_rank]
  apply rank_le
  intro s hs
  have hi : LinearIndependent L (fun x : s => fun g : G => g • (x : L)) := h s hs
  simpa only [Fintype.card_coe, finrank_fintype_fun_eq_card] using hi.fintype_card_le_finrank

private theorem full (G L : Type) [Group G] [Field L] [MulSemiringAction G L]
    [Finite G] [FaithfulSMul G L] (hu : finrank (FixedPoints.subfield G L) L ≤ Nat.card G) :
    finrank (FixedPoints.subfield G L) L = Nat.card G ∧
    Function.Bijective (MulSemiringAction.toAlgAut G (FixedPoints.subfield G L) L) := by
  let K := FixedPoints.subfield G L
  let : Finite (L ≃ₐ[K] L) := autFinite K L
  have hi : Function.Injective (MulSemiringAction.toAlgAut G K L) :=
    MulSemiringAction.toAlgEquiv_injective K L
  have hl := Nat.card_le_card_of_injective _ hi
  have hb := autBound K L
  exact ⟨le_antisymm hu (hl.trans hb),
    (Nat.bijective_iff_injective_and_card _).2 ⟨hi, le_antisymm hl (hb.trans hu)⟩⟩

/- 两个自同构在 F 上相同，当且仅当它们给出同一个左陪集。 -/
private theorem cosets (F : IntermediateField K L) (σ τ : L ≃ₐ[K] L) :
    (QuotientGroup.mk σ : (L ≃ₐ[K] L) ⧸ F.fixingSubgroup) = QuotientGroup.mk τ ↔
      ∀ x : F, τ x = σ x := by
  rw [QuotientGroup.eq, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x => σ.symm_apply_eq.mp (h x x.property),
    fun h x hx => σ.symm_apply_eq.mpr (h ⟨x, hx⟩)⟩

private noncomputable def res (F : IntermediateField K L)
    (q : (L ≃ₐ[K] L) ⧸ F.fixingSubgroup) : F →ₐ[K] L :=
  q.out.toAlgHom.comp F.val

private theorem resApply (F : IntermediateField K L) (σ : L ≃ₐ[K] L) (x : F) :
    res F (QuotientGroup.mk σ) x = σ x := by
  exact (cosets F σ _).mp (QuotientGroup.out_eq' (s := F.fixingSubgroup)
    (QuotientGroup.mk σ)).symm x

private theorem independentRes (F : IntermediateField K L) :
    LinearIndependent L (fun q => (res F q).toLinearMap) := by
  apply (linearIndependent_toLinearMap K F L).comp (res F)
  intro p q hpq
  have he := (cosets F p.out q.out).mpr (fun x => DFunLike.congr_fun hpq.symm x)
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at he

private theorem independentFix (F : IntermediateField K L) :
    LinearIndependent L (fun σ : F.fixingSubgroup =>
      (F.fixingSubgroupEquiv σ).toAlgHom.toLinearMap) :=
  (independentAut F L).comp _ F.fixingSubgroupEquiv.injective

variable [fd : FiniteDimensional K L]
include fd

/- 两个上界相乘，由陪集计数与维数塔式公式可知乘积相等。 -/
private theorem sizes (F : IntermediateField K L)
    (h : Nat.card (L ≃ₐ[K] L) = finrank K L) :
    F.fixingSubgroup.index = finrank K F ∧ Nat.card F.fixingSubgroup = finrank F L := by
  have hi : F.fixingSubgroup.index ≤ finrank K F :=
    homCount (independentRes F)
  have hj := homCount (independentFix F)
  have he := F.fixingSubgroup.index_mul_card.trans (h.trans (finrank_mul_finrank K F L).symm)
  constructor
  · exact le_antisymm hi (Nat.le_of_mul_le_mul_right
      (he.symm.le.trans (Nat.mul_le_mul_left _ hj)) finrank_pos)
  · exact le_antisymm hj (Nat.le_of_mul_le_mul_left
      (he.symm.le.trans (Nat.mul_le_mul_right _ hi)) finrank_pos)

omit fd in
private theorem makeBasis {ι V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {f : ι → V} (hi : LinearIndependent L f) (he : Nat.card ι = finrank L V) :
    ∃ b : Basis ι L V, ∀ i, b i = f i := by
  let : Fintype ι := @Fintype.ofFinite ι hi.finite
  rw [Nat.card_eq_fintype_card] at he
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' f hi he,
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' f hi he) i⟩

private theorem fixedDegree (H : Subgroup (L ≃ₐ[K] L)) :
    finrank (fixedField H) L = Nat.card H := by
  let : Finite (L ≃ₐ[K] L) := autFinite K L
  exact (full H L (orbitBound H L fun _ =>
    FixedPoints.linearIndependent_smul_of_linearIndependent H L)).1

/- 在不变中间域上，逆映射也可以直接限制。 -/
omit fd in
private def restrictMap (F : IntermediateField K L)
    (hs : ∀ (σ : L ≃ₐ[K] L) (x : L), x ∈ F → σ x ∈ F) :
    (L ≃ₐ[K] L) →* (F ≃ₐ[K] F) where
  toFun σ :=
    { toFun := fun x => ⟨σ x, hs σ x x.property⟩
      invFun := fun x => ⟨σ.symm x, hs σ.symm x x.property⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul σ x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add σ x.val y.val)
      commutes' := fun k => Subtype.ext (σ.commutes k) }
  map_one' := by ext x; rfl
  map_mul' := by intros; ext x; rfl

private theorem restriction (F : IntermediateField K L)
    (hs : ∀ (σ : L ≃ₐ[K] L) (x : L), x ∈ F → σ x ∈ F)
    (hi : F.fixingSubgroup.index = finrank K F) :
    ∃ ρ : (L ≃ₐ[K] L) →* (F ≃ₐ[K] F),
      (∀ (σ : L ≃ₐ[K] L) (x : F), (ρ σ x : L) = σ x) ∧
      Function.Surjective ρ ∧ ρ.ker = F.fixingSubgroup := by
  let ρ := restrictMap F hs
  have hk : ρ.ker = F.fixingSubgroup := by
    ext σ
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx => congrArg Subtype.val (DFunLike.congr_fun h (⟨x, hx⟩ : F)),
      fun h => AlgEquiv.ext fun x => Subtype.ext (h x x.property)⟩
  refine ⟨ρ, fun _ _ => rfl, MonoidHom.range_eq_top.mp ?_, hk⟩
  let : Finite (F ≃ₐ[K] F) := autFinite K F
  apply Subgroup.eq_top_of_le_card
  rw [← Subgroup.index_ker, hk, hi]
  exact autBound K F

end Elementary108465

open Elementary108465

theorem OMA.solution : type_of% @OMA.S_mo_108465_c2.main := by
  intro L _ G _
  let K := FixedPoints.subfield G L
  have columns : ∀ s : Finset L, LinearIndepOn K id (s : Set L) →
      LinearIndepOn L (fun x (g : G) => g • x) (s : Set L) :=
    fun _ => FixedPoints.linearIndependent_smul_of_linearIndependent G L
  obtain ⟨hd, hb⟩ := full G L (orbitBound G L columns)
  have hc : Nat.card (L ≃ₐ[K] L) = finrank K L :=
    (Nat.card_congr (Equiv.ofBijective _ hb)).symm.trans hd.symm
  refine ⟨columns, inferInstance, hd, hb, ?_, ?_, ?_⟩
  · intro F
    obtain ⟨hi, hj⟩ := sizes F hc
    obtain ⟨b, hbb⟩ := makeBasis (independentRes F)
      (hi.trans (finrank_linearMap_self K L F).symm)
    obtain ⟨c, hcc⟩ := makeBasis (independentFix F)
      (hj.trans (finrank_linearMap_self F L L).symm)
    refine ⟨⟨b, fun σ x => ?_⟩, ⟨c, fun σ x => ?_⟩, ?_⟩
    · rw [hbb]
      exact resApply F σ x
    · rw [hcc]
      rfl
    · exact (IntermediateField.eq_of_le_of_finrank_eq'
        ((IntermediateField.le_iff_le _ _).mpr le_rfl)
        (hj.symm.trans (fixedDegree _).symm)).symm
  · intro H
    let : Finite (L ≃ₐ[K] L) := autFinite K L
    exact (Subgroup.eq_of_le_of_card_ge ((IntermediateField.le_iff_le _ _).mp le_rfl)
      ((sizes (fixedField H) hc).2.trans (fixedDegree H)).le).symm
  · intro F hF
    refine restriction F ?_ (sizes F hc).1
    intro σ
    obtain ⟨g, rfl⟩ := hb.surjective σ
    exact hF g
