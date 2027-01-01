import OMAStatements.S_mo_382704_c2

open AlgebraicGeometry CategoryTheory
open scoped ENat

namespace MO382704

private def FullHeight (R : Type) [CommRing R] : Prop :=
  ∀ M : Ideal R, M.IsMaximal → (M.height : WithBot ℕ∞) = ringKrullDim R

private lemma transfer {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : FullHeight S) : FullHeight R := by
  intro M hM
  rw [← e.height_map M, ringKrullDim_eq_of_ringEquiv e]
  exact h _ (Ideal.map_isMaximal_of_equiv e)

private lemma polyHeight (R : Type) [CommRing R] [IsNoetherianRing R] [IsJacobsonRing R]
    (h : FullHeight R) : FullHeight (Polynomial R) := by
  intro M hM
  have hm : (M.under R).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing M
  rw [Polynomial.height_eq_height_add_one (M.under R) M, WithBot.coe_add, WithBot.coe_one,
    h _ hm, Polynomial.ringKrullDim_of_isNoetherianRing]

private lemma mvHeight (k : Type) [Field k] (ι : Type) [Finite ι] :
    FullHeight (MvPolynomial ι k) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => exact transfer (MvPolynomial.renameEquiv k e.symm).toRingEquiv ih
  | h_empty =>
    apply transfer (MvPolynomial.isEmptyRingEquiv k _)
    intro M hM
    apply le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top)
    rw [ringKrullDim_eq_zero_of_field]
    exact WithBot.coe_le_coe.mpr zero_le
  | h_option ih =>
    exact transfer (MvPolynomial.optionEquivLeft k _).toRingEquiv (polyHeight _ ih)

/-- 由 Noether normalization、整扩张的不可比性及 going-down 比较极大理想高度。 -/
private lemma affineHeight (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] : FullHeight A := by
  have := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨n, g, hi, hg⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hi
  have : Algebra.IsIntegral R A := ⟨hg⟩
  intro M hM
  apply le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top)
  have hs : StrictMono (PrimeSpectrum.comap (algebraMap R A)) := by
    intro p q hpq
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := p.asIdeal) (J := q.asIdeal) hpq
  have hdim : ringKrullDim A ≤ ringKrullDim R := Order.krullDim_le_of_strictMono _ hs
  refine hdim.trans ?_
  rw [← mvHeight k (Fin n) (M.under R) (by infer_instance)]
  apply WithBot.coe_le_coe.mpr
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (M.under R) M]
  exact le_self_add

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]

private lemma chartFacts (π : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π]
    {R : CommRingCat.{0}} (i : Spec R ⟶ X) [IsOpenImmersion i] [Nonempty (Spec R)] :
    IsNoetherianRing R ∧ FullHeight R := by
  have := (affine_isIntegral_iff R).mp (isIntegral_of_isOpenImmersion i)
  let g := Spec.preimage (i ≫ π)
  have hf : LocallyOfFiniteType (Spec.map g) := by
    rw [show Spec.map g = i ≫ π from Spec.map_preimage _]
    infer_instance
  have ht : RingHom.FiniteType g.hom := HasRingHomProperty.Spec_iff.mp hf
  let : Algebra k R := g.hom.toAlgebra
  have : Algebra.FiniteType k R := ht
  exact ⟨Algebra.FiniteType.isNoetherianRing k R, affineHeight k R⟩

/-- 任取另一张仿射图，在两图的交集中选取闭点，通过该点的余高度比较维数。 -/
private lemma chartDim (π : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π]
    {R : CommRingCat.{0}} (i : Spec R ⟶ X) [IsOpenImmersion i] [Nonempty (Spec R)] :
    Order.krullDim X ≤ ringKrullDim R := by
  have := LocallyOfFiniteType.jacobsonSpace π
  rw [Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun x => ?_
  obtain ⟨S, j, hj, ⟨t, ht⟩, _⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (show x ∈ ⊤ from trivial)
  have : Nonempty (Spec S) := ⟨t⟩
  have hi' := i.isOpenEmbedding.isOpen_range
  have hj' := j.isOpenEmbedding.isOpen_range
  obtain ⟨z, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hz⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter hi' hj' (Set.range_nonempty _) (Set.range_nonempty _))
    (hi'.inter hj').isLocallyClosed
  have hv' : IsClosed ({v} : Set (Spec S)) :=
    preimage_closedPoints_subset j.isOpenEmbedding.injective j.continuous
      (show v ∈ j ⁻¹' closedPoints X by rw [Set.mem_preimage, hv]; exact hz)
  have hm : v.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal v).mp hv'
  have : t.asIdeal.IsPrime := t.isPrime
  have : u.asIdeal.IsPrime := u.isPrime
  rw [← ht, coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight]
  refine (Ideal.height_le_ringKrullDim_of_isPrime (I := t.asIdeal)).trans ?_
  rw [← (chartFacts π j).2 _ hm, idealHeight_eq_coheight S v,
    ← coheight_eq_of_isOpenImmersion j, hv, ← hu, coheight_eq_of_isOpenImmersion,
    ← idealHeight_eq_coheight]
  exact Ideal.height_le_ringKrullDim_of_isPrime

/-- 仿射图中一个非空主闭集的素理想链也给出 T 中的特化链。 -/
private lemma principalLower (π : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π]
    {R : CommRingCat.{0}} (i : Spec R ⟶ X) [IsOpenImmersion i]
    (T : Set X) (a : R) (x : Spec R) (hx : a ∈ x.asIdeal)
    (hT : ∀ p : Spec R, a ∈ p.asIdeal → i p ∈ T) :
    Order.krullDim X ≤ Order.krullDim T + 1 := by
  have : Nonempty (Spec R) := ⟨x⟩
  have := (chartFacts π i).1
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
  let I : Ideal R := Ideal.span {a}
  let q := Ideal.Quotient.mk I
  refine (chartDim π i).trans ?_
  rw [← (chartFacts π i).2 M hM]
  refine (Ideal.height_le_ringKrullDim_quotient_add_one (p := M) (r := a) (hle hx)).trans
    (add_le_add_left ?_ _)
  let j := Spec.map (CommRingCat.ofHom q)
  have hj : StrictMono j := by
    intro p r h
    apply (specOrderIsoPrimeSpectrum R).lt_iff_lt.mp
    exact (RingHom.strictMono_comap_of_surjective (f := q) Ideal.Quotient.mk_surjective).dual
      ((specOrderIsoPrimeSpectrum (CommRingCat.of (R ⧸ I))).strictMono h)
  have hi : StrictMono i := by
    intro p r h
    exact ⟨i.isOpenEmbedding.isInducing.specializes_iff.mpr h.1,
      fun h' => h.2 (i.isOpenEmbedding.isInducing.specializes_iff.mp h')⟩
  have hmem (p : Spec (CommRingCat.of (R ⧸ I))) : i (j p) ∈ T := by
    apply hT
    change q a ∈ p.asIdeal
    have hzero : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [hzero]
    exact p.asIdeal.zero_mem
  have hdim := Order.krullDim_le_of_strictMono (fun p => (⟨i (j p), hmem p⟩ : T))
    (fun _ _ h => hi (hj h))
  rw [Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum _),
    Order.krullDim_orderDual] at hdim
  exact hdim

private lemma upper (T : Set X) [Nonempty T] (H : Set X) (hH : IsClosed H)
    (hp : H ≠ Set.univ) (ht : T ⊆ H) :
    Order.krullDim T + 1 ≤ Order.krullDim X := by
  rw [Order.krullDim_eq_iSup_height_of_nonempty, ← Order.height_top_eq_krullDim,
    ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe, ENat.iSup_add]
  refine iSup_le fun x => ?_
  have hlt : x.val < (⊤ : X) := by
    refine ⟨(le_top : x.val ≤ (⊤ : X)), fun h => hp (Set.eq_univ_of_forall fun y => ?_)⟩
    exact (Scheme.le_iff_specializes.mp (le_trans (le_top : y ≤ ⊤) h)).mem_closed hH (ht x.2)
  have hs : StrictMono (Subtype.val : T → X) := fun _ _ h => h
  exact le_trans (add_le_add_left (Order.height_le_height_apply_of_strictMono _ hs x) _)
    (Order.height_add_one_le hlt)

private lemma cut {B : Type} [CommRing B] [IsNoetherianRing B] [IsJacobsonRing B]
    (π : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π]
    (f : X ⟶ Spec (CommRingCat.of B)) [IsDominant f]
    (hf : ∀ y : Spec (CommRingCat.of B), IsClosed ({y} : Set _) → Nonempty (f ⁻¹' {y}))
    (b : B) :
    let Z : Set (Spec (CommRingCat.of B)) := PrimeSpectrum.zeroLocus {b}
    Z ≠ Set.univ → ∀ C ∈ irreducibleComponents Z,
      Order.krullDim (f ⁻¹' (Subtype.val '' C)) + 1 = Order.krullDim X := by
  intro Z hproper C hC
  -- 在 Z 内先避开其他分支，再在所得开集中选取闭点。
  have hZ : IsClosed Z := PrimeSpectrum.isClosed_zeroLocus {b}
  have : JacobsonSpace Z := .of_isClosedEmbedding hZ.isClosedEmbedding_subtypeVal
  obtain ⟨U, hU, hne, hsub⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
  obtain ⟨y, hy, hcy⟩ := nonempty_inter_closedPoints hne hU.isLocallyClosed
  have hclosed : IsClosed ({y.val} : Set (Spec (CommRingCat.of B))) := by
    rw [← Set.image_singleton]
    exact hZ.isClosedMap_subtype_val _ hcy
  obtain ⟨⟨x, hx⟩⟩ := hf y.val hclosed
  change f x = y.val at hx
  let T : Set X := f ⁻¹' (Subtype.val '' C)
  have : Nonempty T := ⟨⟨x, y, hsub hy, hx.symm⟩⟩
  apply le_antisymm
  · apply upper T (f ⁻¹' Z) (hZ.preimage f.continuous)
    · intro he
      apply hproper
      apply Set.eq_univ_of_forall
      intro z
      refine closure_minimal ?_ hZ (f.denseRange z)
      rintro _ ⟨w, rfl⟩
      change w ∈ f ⁻¹' Z
      rw [he]
      trivial
    · rintro w ⟨z, _, hz⟩
      change f w ∈ Z
      rw [← hz]
      exact z.property
  · have hv : x ∈ f ⁻¹' V := by
      rw [Set.mem_preimage, hx]
      exact (show y ∈ Subtype.val ⁻¹' V by rw [hVU]; exact hy)
    let W : X.Opens := ⟨f ⁻¹' V, hV.preimage f.continuous⟩
    obtain ⟨R, i, hi, ⟨t, ht⟩, hr⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (show x ∈ W from hv)
    let g := Spec.preimage (i ≫ f)
    have he (p : Spec R) : f (i p) ∈ Z ↔ g.hom b ∈ p.asIdeal := by
      rw [← Scheme.Hom.comp_apply, ← show Spec.map g = i ≫ f from Spec.map_preimage _]
      change PrimeSpectrum.comap g.hom p ∈ PrimeSpectrum.zeroLocus {b} ↔ _
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      rfl
    apply principalLower π i T (g.hom b) t
    · apply (he t).mp
      rw [ht, hx]
      exact y.property
    · intro p hp
      refine ⟨⟨f (i p), (he p).mpr hp⟩, hsub ?_, rfl⟩
      rw [← hVU]
      exact hr (Set.mem_range_self p)

end MO382704

theorem OMA.solution : type_of% @OMA.S_mo_382704_c2.main := by
  intro k _ _ B _ _ _ _ X _ f _ π _ _ _ n hdim b Z _ hproper
  have := Algebra.FiniteType.isNoetherianRing k B
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  refine MO382704.cut π f ?_ b hproper
  intro y hy
  apply Order.krullDim_nonneg_iff.mp
  rw [hdim y hy]
  exact Nat.cast_nonneg n
