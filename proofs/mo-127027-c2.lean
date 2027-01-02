import OMAStatements.S_mo_127027_c2

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open OMA.S_mo_127027_c2

namespace ModelComparison

noncomputable section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def genericInclusion (V : ValuationSubring K) : Spec (.of K) ⟶ Spec (.of V) :=
  Spec.map (CommRingCat.ofHom (algebraMap V K))

lemma generic_factor (T : Model k K) (u : T.space) :
    Spec.map (T.toField u) ≫ T.space.fromSpecStalk u = T.eta := by
  dsimp only [Model.toField, Model.eta]
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

/-- 支配局部环的赋值给出一个态射，其闭点与一般点的像均已指定。 -/
lemma center (T : Model k K) (u : T.space) (V : ValuationSubring K)
    (h : T.atPoint u ≤ V.toLocalSubring) :
    ∃ a : Spec (.of V) ⟶ T.space, genericInclusion V ≫ a = T.eta ∧
      a (closedPoint V) = u := by
  let f := (T.toField u).hom
  let i : f.range →+* V := Subring.inclusion h.1
  have hi : IsLocalHom i := h.2
  have hf : IsLocalHom f.rangeRestrict :=
    IsLocalHom.of_surjective _ f.rangeRestrict_surjective
  let b : T.space.presheaf.stalk u ⟶ .of V := CommRingCat.ofHom (i.comp f.rangeRestrict)
  have hb : IsLocalHom b.hom := RingHom.isLocalHom_comp i f.rangeRestrict
  refine ⟨Spec.map b ≫ T.space.fromSpecStalk u, ?_, ?_⟩
  · rw [genericInclusion, ← Spec.map_comp_assoc]
    exact generic_factor T u
  · erw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

/-- 一般点延拓到赋值环后，在其中心正则的函数都属于该赋值环。 -/
lemma regular_at_center (T : Model k K) (V : ValuationSubring K)
    (a : Spec (.of V) ⟶ T.space) (ha : genericInclusion V ≫ a = T.eta) :
    (T.atPoint (a (closedPoint V))).toSubring ≤ V.toSubring := by
  let u := a (closedPoint V)
  have e : T.toField u = Scheme.stalkClosedPointTo a ≫
      CommRingCat.ofHom (algebraMap V K) := by
    apply Spec.map_injective
    apply (cancel_mono (T.space.fromSpecStalk u)).mp
    rw [generic_factor, Spec.map_comp, Category.assoc]
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact ha.symm
  rintro x ⟨y, rfl⟩
  change T.toField u y ∈ V.toSubring
  rw [e]
  exact (Scheme.stalkClosedPointTo a y).property

lemma lift_proper {X Z : Model k K} (q : Arrow Z X) (hq : IsProper q.map)
    (V : ValuationSubring K) (a : Spec (.of V) ⟶ X.space)
    (ha : genericInclusion V ≫ a = X.eta) :
    ∃ b : Spec (.of V) ⟶ Z.space, genericInclusion V ≫ b = Z.eta ∧ b ≫ q.map = a := by
  have hc : UniversallyClosed q.map := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  obtain ⟨b, hb, e⟩ := (hc.1
    { R := V, K := K, i₁ := Z.eta, i₂ := a, commSq := ⟨q.generic.trans ha.symm⟩ }).exists_lift
  exact ⟨b, hb, e⟩

lemma unique_lift (Y : Model k K) (V : ValuationSubring K)
    (a b : Spec (.of V) ⟶ Y.space)
    (ha : genericInclusion V ≫ a = Y.eta) (hb : genericInclusion V ≫ b = Y.eta)
    (e : a ≫ Y.base = b ≫ Y.base) : a = b := by
  let sq : ValuativeCommSq Y.base :=
    { R := V, K := K, i₁ := Y.eta, i₂ := b ≫ Y.base
      commSq := ⟨by rw [← Category.assoc]; exact congrArg (· ≫ Y.base) hb.symm⟩ }
  have : IsSeparated Y.base := Y.separated
  have : Subsingleton sq.commSq.LiftStruct := IsSeparated.valuativeCriterion Y.base sq
  have he : (⟨a, ha, e⟩ : sq.commSq.LiftStruct) = ⟨b, hb, rfl⟩ := Subsingleton.elim _ _
  exact congrArg CommSq.LiftStruct.l he

/-- 以 w 为中心的赋值在 Z 上也有中心。固有性保证两个中心在 X 上的像相同，
分离性保证它们在 Y 上的像也相同。 -/
lemma compare_centers {X Y Z W : Model k K}
    (q : Arrow Z X) (p : Arrow Z Y) (hq : IsProper q.map)
    (t : Arrow W X) (s : Arrow W Y) (w : W.space)
    (V : ValuationSubring K) (hV : W.atPoint w ≤ V.toLocalSubring) :
    ∃ z : Z.space, q.map z = t.map w ∧ p.map z = s.map w ∧
      (Z.atPoint z).toSubring ≤ V.toSubring := by
  obtain ⟨a, ha, haw⟩ := center W w V hV
  obtain ⟨b, hb, hq'⟩ := lift_proper q hq V (a ≫ t.map)
    (by rw [← Category.assoc, ha, t.generic])
  have hbase : b ≫ Z.base = a ≫ W.base := by
    rw [← q.base_eq, ← Category.assoc, hq', Category.assoc, t.base_eq]
  have hp' : b ≫ p.map = a ≫ s.map := by
    apply unique_lift Y V
    · rw [← Category.assoc, hb, p.generic]
    · rw [← Category.assoc, ha, s.generic]
    · rw [Category.assoc, Category.assoc, p.base_eq, s.base_eq, hbase]
  refine ⟨b (closedPoint V), ?_, ?_, regular_at_center Z V b hb⟩
  · erw [← Scheme.Hom.comp_apply, hq', Scheme.Hom.comp_apply, haw]
  · erw [← Scheme.Hom.comp_apply, hp', Scheme.Hom.comp_apply, haw]

lemma descend {R : LocalSubring K} [IsIntegrallyClosedIn R.toSubring K] {r : K}
    (h : ∀ V : ValuationSubring K, R ≤ V.toLocalSubring → r ∈ V.toSubring) :
    r ∈ R.toSubring := by
  by_contra hn
  obtain ⟨V, hV, hnot⟩ := LocalSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := R) hn
  exact hnot (h V hV)

/-- 从一个支配赋值环取得局部基。对固定的基，矩阵系数由一般点唯一确定，
故可以对所有支配赋值环取交，同时降下该系数及其逆。 -/
lemma descend_iso {X Y : Model k K} {x : X.space} {y : Y.space}
    {R : LocalSubring K} [IsIntegrallyClosedIn R.toSubring K] {c : Kˣ}
    (h : ∀ V : ValuationSubring K, R ≤ V.toLocalSubring →
      Identifies (X := X) (Y := Y) c x y V.toSubring) :
    Identifies (X := X) (Y := Y) c x y R.toSubring := by
  obtain ⟨V₀, h₀⟩ := R.exists_le_valuationSubring
  obtain ⟨hx, hy, hgen⟩ := h V₀ h₀
  refine ⟨hx, hy, fun a b ha hb => ?_⟩
  obtain ⟨r, hr, _⟩ := hgen a b ha hb
  have hu : ∀ V : ValuationSubring K, R ≤ V.toLocalSubring →
      (r : K) ∈ V.toSubring ∧ ((r⁻¹ : Kˣ) : K) ∈ V.toSubring := by
    intro V hV
    obtain ⟨r', hr', hunit⟩ := (h V hV).2.2 a b ha hb
    have e : r = r' := Units.ext (smul_left_injective K hb.1 (hr.symm.trans hr'))
    exact e.symm ▸ hunit
  exact ⟨r, hr, descend (R := R) fun V hV => (hu V hV).1,
    descend (R := R) fun V hV => (hu V hV).2⟩

end
end ModelComparison

open ModelComparison

theorem OMA.solution : type_of% @OMA.S_mo_127027_c2.main := by
  intro k K _ _ _ X Y
  rintro ⟨Z, q, p, hq, c, hc⟩ W hW t s
  refine ⟨c, fun w => ?_⟩
  have := hW w
  apply descend_iso (X := X) (Y := Y) (R := W.atPoint w)
  intro V hV
  obtain ⟨z, hx, hy, hz⟩ := compare_centers q p hq t s w V hV
  have hu := hc z
  rw [hx, hy] at hu
  refine ⟨hu.1, hu.2.1, fun a b ha hb => ?_⟩
  obtain ⟨r, hr, h₁, h₂⟩ := hu.2.2 a b ha hb
  exact ⟨r, hr, hz h₁, hz h₂⟩
