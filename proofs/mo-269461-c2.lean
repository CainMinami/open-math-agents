import OMAStatements.S_mo_269461_c2
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace CoverConstruction

/-! 取有限仿射覆盖，将各片的坐标环嵌入公共函数域 K。在 K 上的多项式环中
选取和为 1 的权重 tᵢ，在第 i 个顶点取值为 1，其余顶点取值为 0。
用所有 tᵢ 和各片加权后的有限生成元 tᵢ a 生成 k 子代数 B。
局部化后可除去 tᵢ，顶点求值给出回缩。各片在公共分式域上一致，
由分离性可粘合。此构造对任意域上的分离有限型整概形均成立。 -/

variable {k : Type} [Field k]

set_option maxHeartbeats 1200000 in
private lemma factor {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    [Algebra k A] [Algebra k B] [Algebra k D]
    (u : A →ₐ[k] D) (v : B →ₐ[k] D) (hv : Function.Injective v)
    (h : ∀ a, u a ∈ v.range) :
    ∃ w : A →ₐ[k] B, ∀ a, v (w a) = u a := by
  let e := AlgEquiv.ofInjective v hv
  refine ⟨e.symm.toAlgHom.comp (u.codRestrict v.range h), fun a => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (u.codRestrict v.range h a))

set_option maxHeartbeats 1200000 in
private lemma weights (I K : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Field K] :
    ∃ t : I → MvPolynomial I K, (∑ i, t i) = 1 ∧
      ∀ i, ∃ e : MvPolynomial I K →ₐ[K] K, ∀ j, e (t j) = if j = i then 1 else 0 := by
  classical
  let b := Classical.arbitrary I
  refine ⟨fun i => MvPolynomial.X i + if i = b then 1 - ∑ j : I, MvPolynomial.X j else 0,
    by simp [Finset.sum_add_distrib], fun i => ?_⟩
  refine ⟨MvPolynomial.aeval (fun j => if j = i then 1 else 0), fun j => ?_⟩
  by_cases hj : j = b <;> simp [hj, map_sum]

set_option maxHeartbeats 1200000 in
private lemma patch {A B F : Type} [CommRing A] [CommRing B] [Field F]
    [Algebra k A] [Algebra k B] [Algebra k F]
    (s : Finset A) (hs : Algebra.adjoin k (s : Set A) = ⊤)
    (j : B →ₐ[k] F) (hj : Function.Injective j) (u : A →ₐ[k] F)
    (r : B →ₐ[k] A) (t : B) (ht : j t ≠ 0) (hr : r t = 1)
    (h : ∀ a ∈ s, ∃ b, j b = j t * u a ∧ r b = a) :
    ∃ (v : A →ₐ[k] Localization.Away t) (w : Localization.Away t →ₐ[k] F)
      (z : Localization.Away t →ₐ[k] A),
      (∀ b, w (algebraMap B _ b) = j b) ∧ (∀ a, w (v a) = u a) ∧
      (∀ a, z (v a) = a) := by
  let L := Localization.Away t
  let m := algebraMap B L
  let w : L →ₐ[k] F := IsLocalization.Away.liftAlgHom t (isUnit_iff_ne_zero.mpr ht)
  let z : L →ₐ[k] A := IsLocalization.Away.liftAlgHom t (show IsUnit (r t) by rw [hr]; exact isUnit_one)
  have wm (b : B) : w (m b) = j b := by simp [w, m]
  have zm (b : B) : z (m b) = r b := by simp [z, m]
  have hw : Function.Injective w := by
    simp only [w, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift,
      IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun e => (wm x).symm.trans ((congrArg w e).trans (wm y)),
      fun e => congrArg m (hj e)⟩
  obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.mp (IsLocalization.Away.algebraMap_isUnit t (S := L))
  have rep (a : A) (ha : a ∈ s) : ∃ l, w l = u a ∧ z l = a := by
    obtain ⟨b, hb, hb'⟩ := h a ha
    refine ⟨m b * d, ?_, ?_⟩
    · have E := congrArg w hd
      change w (m t * d) = w 1 at E
      rw [map_mul, wm, map_one] at E
      rw [map_mul, wm, hb, mul_right_comm, E, one_mul]
    · have E := congrArg z hd
      change z (m t * d) = z 1 at E
      rw [map_mul, zm, hr, one_mul, map_one] at E
      rw [map_mul, zm, hb', E, mul_one]
  have H : Algebra.adjoin k (s : Set A) ≤ w.range.comap u :=
    Algebra.adjoin_le fun a ha => (rep a ha).imp fun _ e => e.1
  rw [hs] at H
  obtain ⟨v, hv⟩ := factor u w hw (fun a => H (show a ∈ (⊤ : Subalgebra k A) from trivial))
  refine ⟨v, w, z, wm, hv, ?_⟩
  have E : z.comp v = AlgHom.id k A := by
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro a ha
    obtain ⟨l, hl, hl'⟩ := rep a ha
    change z (v a) = a
    rw [hw ((hv a).trans hl.symm), hl']
  exact fun a => DFunLike.congr_fun E a


set_option maxHeartbeats 1200000 in
private lemma glue {Y X D : Scheme.{0}} [AlgebraicGeometry.IsReduced Y] [X.IsSeparated] [Nonempty X]
    (c : Y.OpenCover) (g : D ⟶ Y) [IsDominant g] (h : D ⟶ X)
    (f : ∀ i, c.X i ⟶ X)
    (H : ∀ i, ∃ l : D ⟶ c.X i, l ≫ c.f i = g ∧ l ≫ f i = h)
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (f i)) :
    ∃ a : Y ⟶ X, Surjective a ∧ g ≫ a = h := by
  choose l hl hl' using H
  have compat (i j : c.I₀) :
      pullback.fst (c.f i) (c.f j) ≫ f i = pullback.snd _ _ ≫ f j := by
    let d := pullback.lift (l i) (l j) ((hl i).trans (hl j).symm)
    let b := pullback.fst (c.f i) (c.f j) ≫ c.f i
    have := isReduced_of_isOpenImmersion b
    have : IsDominant (d ≫ b) := by
      dsimp [b, d]
      rw [pullback.lift_fst_assoc, hl]
      infer_instance
    have := IsDominant.of_comp_of_isOpenImmersion d b
    apply ext_of_isDominant d
    unfold d
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, hl', hl']
  let a := c.glueMorphisms f compat
  have ha (i) : c.f i ≫ a = f i := c.ι_glueMorphisms _ _ i
  refine ⟨a, ⟨fun x => ?_⟩, ?_⟩
  · obtain ⟨i, y, rfl⟩ := cov x
    exact ⟨c.f i y, congrArg (fun p : c.X i ⟶ X => p y) (ha i)⟩
  · obtain ⟨i, _⟩ := cov (Classical.arbitrary X)
    rw [← hl i, Category.assoc, ha, hl']


set_option maxHeartbeats 1200000 in
private lemma build {I K : Type} [Fintype I] [Nonempty I] [Field K] [Algebra k K]
    (A : I → Type) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    [∀ i, Algebra.FiniteType k (A i)]
    (u : ∀ i, A i →ₐ[k] K) (hu : ∀ i, Function.Injective (u i)) :
    ∃ (B F : Type) (_ : CommRing B) (_ : Field F) (_ : Algebra k B)
      (_ : Algebra k F) (_ : IsDomain B) (_ : Algebra.FiniteType k B)
      (j : B →ₐ[k] F) (d : K →ₐ[k] F) (t : I → B),
      Function.Injective j ∧ Ideal.span (Set.range t) = ⊤ ∧
      ∀ i, ∃ (v : A i →ₐ[k] Localization.Away (t i))
        (w : Localization.Away (t i) →ₐ[k] F)
        (z : Localization.Away (t i) →ₐ[k] A i),
        (∀ b, w (algebraMap B _ b) = j b) ∧ (∀ a, w (v a) = d (u i a)) ∧
        (∀ a, z (v a) = a) := by
  classical
  choose s hs using fun i => (inferInstance : Algebra.FiniteType k (A i)).out
  let P := MvPolynomial I K
  obtain ⟨t, ht, he⟩ := weights I K
  choose e he using he
  let C : K →ₐ[k] P := IsScalarTower.toAlgHom k K P
  let G (i : I) (a : A i) := t i * C (u i a)
  let S : Set P := Set.range t ∪ ⋃ i, G i '' (s i : Set (A i))
  have hS : S.Finite := (Set.finite_range t).union
    (Set.finite_iUnion fun i => (s i).finite_toSet.image _)
  let B := Algebra.adjoin k S
  let T (i : I) : B := ⟨t i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩ : t i ∈ S)⟩
  let F := FractionRing P
  let E : P →ₐ[k] F := IsScalarTower.toAlgHom k P F
  let j := E.comp B.val
  have hj : Function.Injective j := (IsFractionRing.injective P F).comp Subtype.val_injective
  refine ⟨B, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.FiniteType.adjoin_of_finite hS, j, E.comp C, T, hj, ?_, fun i => ?_⟩
  · apply (Ideal.eq_top_iff_one _).mpr
    have eq : ∑ i, T i = 1 := by
      apply Subtype.ext
      change B.val (∑ i, T i) = B.val 1
      rw [map_sum, map_one]
      exact ht
    rw [← eq]
    exact Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨i, rfl⟩
  let ev := (e i).restrictScalars k
  have ec (x : K) : ev (C x) = x := (e i).commutes x
  have evalG (l : I) (a : A l) : ev (G l a) = (if l = i then 1 else 0) * u l a := by
    rw [show G l a = t l * C (u l a) from rfl, map_mul, ec]
    exact congrArg (· * u l a) (he i l)
  have sub : B ≤ (u i).range.comap ev := by
    apply Algebra.adjoin_le
    rintro x (⟨l, rfl⟩ | hx)
    · change e i (t l) ∈ (u i).range
      rw [he]
      split
      · exact one_mem _
      · exact zero_mem _
    · obtain ⟨l, a, ha, rfl⟩ := Set.mem_iUnion.mp hx
      change ev (G l a) ∈ (u i).range
      rw [evalG]
      by_cases h : l = i
      · subst l
        rw [if_pos rfl, one_mul]
        exact ⟨a, rfl⟩
      · rw [if_neg h, zero_mul]
        exact zero_mem _
  obtain ⟨r, hr⟩ := factor (ev.comp B.val) (u i) (hu i) (fun b => sub b.property)
  have rt : r (T i) = 1 := by
    apply hu i
    rw [hr, map_one]
    exact (he i i).trans (if_pos rfl)
  have ne : j (T i) ≠ 0 := by
    intro h
    have eq := hj (h.trans (map_zero j).symm)
    rw [eq, map_zero] at rt
    exact zero_ne_one ((map_zero (u i)).symm.trans ((congrArg (u i) rt).trans (map_one _)))
  apply patch (s i) (hs i) j hj ((E.comp C).comp (u i)) r (T i) ne rt
  intro a ha
  let b : B := ⟨G i a, Algebra.subset_adjoin (Or.inr
    (Set.mem_iUnion.mpr ⟨i, a, ha, rfl⟩) : G i a ∈ S)⟩
  refine ⟨b, map_mul E _ _, hu i ?_⟩
  rw [hr]
  change ev (G i a) = _
  rw [evalG, if_pos rfl, one_mul]


set_option maxHeartbeats 1200000 in
private lemma assemble {X : Scheme.{0}} [IsIntegral X] [X.IsSeparated]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    {I : Type} [Fintype I] [Nonempty I] (A : I → CommRingCat.{0})
    (K : Type) [Field K]
    (a : ∀ i, Spec (A i) ⟶ X) [∀ i, IsOpenImmersion (a i)]
    (h : Spec (CommRingCat.of K) ⟶ X) (u : ∀ i, A i ⟶ CommRingCat.of K)
    (hu : ∀ i, Function.Injective (u i))
    (ha : ∀ i, Spec.map (u i) ≫ a i = h)
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (a i)) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
      IsAffine Y ∧ IsIntegral Y ∧ IsSeparated q ∧ LocallyOfFiniteType q ∧
      QuasiCompact q ∧ f ≫ p = q ∧ Surjective f := by
  classical
  let algA : ∀ i, Algebra k (A i) := fun i => (Spec.preimage (a i ≫ p)).hom.toAlgebra
  let algK : Algebra k K := (Spec.preimage (h ≫ p)).hom.toAlgebra
  have ft : ∀ i, Algebra.FiniteType k (A i) := by
    intro i
    change (Spec.preimage (a i ≫ p)).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [Spec.map_preimage]
    infer_instance
  have com (i : I) : Spec.preimage (a i ≫ p) ≫ u i = Spec.preimage (h ≫ p) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, ha]
  let U (i : I) : A i →ₐ[k] K :=
    { (u i).hom with commutes' := fun x => congrArg (fun m : CommRingCat.of k ⟶ CommRingCat.of K => m x) (com i) }
  obtain ⟨B,F,cb,cf,ab,af,db,fb,j,d,t,hj,ht,H⟩ :=
    build (k := k) (fun i => ↥(A i)) U hu
  choose v w z hw hv hz using H
  let Y := Spec (CommRingCat.of B)
  let q := Spec.map (CommRingCat.ofHom (algebraMap k B))
  let g := Spec.map (CommRingCat.ofHom j.toRingHom)
  let D := Spec.map (CommRingCat.ofHom d.toRingHom)
  have dom : IsDominant g := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical j.toRingHom).mpr
    rw [(RingHom.injective_iff_ker_eq_bot j.toRingHom).mp hj]
    exact bot_le
  let c := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of B) t ht).openCover
  let V (i : I) := Spec.map (CommRingCat.ofHom (v i).toRingHom)
  let W (i : I) := Spec.map (CommRingCat.ofHom (w i).toRingHom)
  let Z (i : I) := Spec.map (CommRingCat.ofHom (z i).toRingHom)
  have e₁ (i : I) : W i ≫ c.f i = g := by
    change W i ≫ Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (t i)))) = g
    unfold W g
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext b
    exact hw i b
  have e₂ (i : I) : W i ≫ V i = D ≫ Spec.map (u i) := by
    unfold W V D
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact hv i x
  have e₃ (i : I) : Z i ≫ V i = 𝟙 (Spec (A i)) := by
    unfold Z V
    rw [← Spec.map_comp]
    apply Spec.map_eq_id.mpr
    ext x
    exact hz i x
  have e₄ (i : I) : W i ≫ V i ≫ a i = D ≫ h := by
    rw [← Category.assoc, e₂, Category.assoc, ha]
  obtain ⟨f, hf, hg⟩ := glue c g (D ≫ h) (fun i => V i ≫ a i)
    (fun i => ⟨W i, e₁ i, e₄ i⟩)
    (by
      intro x
      obtain ⟨i, y, rfl⟩ := cov x
      refine ⟨i, Z i y, ?_⟩
      exact congrArg (fun m : Spec (A i) ⟶ Spec (A i) => a i (m y)) (e₃ i))
  have fq : LocallyOfFiniteType q := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr fb)
  refine ⟨Y, q, f, inferInstance, inferInstance, inferInstance, fq, inferInstance, ?_, hf⟩
  apply ext_of_isDominant g
  rw [← Category.assoc, hg, Category.assoc, ← Spec.map_preimage (h ≫ p)]
  unfold D g q
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact (d.commutes x).trans (j.commutes x).symm


end CoverConstruction

open CoverConstruction
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_269461_c2.main := by
  intro k _ _ X _ p _ _ _ _
  classical
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from p]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace p
  choose V hV hx htop using fun x : X =>
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x : X => (V x : Set X))
    (fun x => (V x).isOpen.mem_nhds (hx x))
  have cov (x : X) : ∃ i : s, x ∈ V i := by
    have h : x ∈ (⊤ : Set X) := trivial
    rw [← hs, Set.mem_iUnion] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨⟨i, (Set.mem_iUnion.mp hi).choose⟩, (Set.mem_iUnion.mp hi).choose_spec⟩
  have : Nonempty s := ⟨(cov (genericPoint X)).choose⟩
  have ne : ∀ x : X, Nonempty (V x) := fun x => ⟨⟨x, hx x⟩⟩
  exact assemble p (fun i : s => Γ(X, V i)) X.functionField
    (fun i => (hV i).fromSpec) (X.fromSpecStalk (genericPoint X))
    (fun i => X.germToFunctionField (V i))
    (fun i => X.germToFunctionField_injective (V i))
    (fun i => (hV i).fromSpecStalk_eq_fromSpecStalk
      (((genericPoint_spec X).mem_open_set_iff (V i).isOpen).mpr ⟨i, trivial, hx i⟩))
    (fun x => by
      obtain ⟨i, hi⟩ := cov x
      exact ⟨i, by rw [(hV i).range_fromSpec]; exact hi⟩)

