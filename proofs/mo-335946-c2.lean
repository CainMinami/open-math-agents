import OMAStatements.S_mo_335946_c2

namespace OMA.S_mo_335946_c2
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial

variable {n k : ℕ} {S T : Scheme.{0}}

private lemma eval_form {R : Type} [CommRing R] (l : Module.Dual R (Coord n → R))
    (v : Coord n → R) :
    eval v (∑ i, X i * C (l (Pi.basisFun R (Coord n) i))) = l v := by
  simpa [map_sum, smul_eq_mul] using congrArg l ((Pi.basisFun R (Coord n)).sum_repr v)

/- 商模投射，故对偶能分离商模上的点。这里保留任意底环，以便也能从
   非约化基上的方程恢复原子模。 -/
private lemma cone_iff {R : Type} [CommRing R] (V : Submodule R (Coord n → R))
    [Module.Projective R ((Coord n → R) ⧸ V)] (v : Coord n → R) :
    (∀ p ∈ linearIdeal V, eval v p = 0) ↔ v ∈ V := by
  constructor
  · intro h
    apply (Submodule.Quotient.mk_eq_zero V).mp
    apply (Module.forall_dual_apply_eq_zero_iff R _).mp
    intro l
    have hl : l.comp V.mkQ ∈ V.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hw,
        map_zero]
    have he := h _ (Ideal.subset_span (Set.mem_image_of_mem _ hl))
    rw [eval_form] at he
    exact he
  · intro hv
    have h : linearIdeal V ≤ RingHom.ker (eval v) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, eval_form]
      exact (Submodule.mem_dualAnnihilator l).mp hl v hv
    exact fun _ hp => RingHom.mem_ker.mp (h hp)

/- 域上，坐标子空间维数恰等于商的维数，因此只需检查交为零。 -/
private lemma field_test (hkn : k ≤ n) (I : Index n k) {K : Type} [Field K]
    (V : Module.Grassmannian K (Coord n → K) (n - k)) :
    Avoids I (linearIdeal V.toSubmodule) ↔
      IsCompl V.toSubmodule (Pi.spanSubset K (I.val : Set (Coord n))) := by
  have hr : Module.finrank K ((Coord n → K) ⧸ V.toSubmodule) = n - k := by
    have h := V.rankAtStalk_eq (⊥ : PrimeSpectrum K)
    simpa using h
  have hd : Module.finrank K V.toSubmodule = k + 1 := by
    have h := V.toSubmodule.finrank_quotient_add_finrank
    rw [hr, Module.finrank_pi, Fintype.card_fin] at h
    omega
  rw [Submodule.isCompl_iff_disjoint, Submodule.disjoint_def]
  · constructor
    · intro h v hv hi
      exact h v (Pi.mem_spanSubset_iff.mp hi) ((cone_iff _ _).mpr hv)
    · intro h v hi hv
      exact h v ((cone_iff _ _).mp hv) (Pi.mem_spanSubset_iff.mpr hi)
  · rw [hd, Pi.dim_spanSubset, Set.ncard_coe_finset, I.property,
      Module.finrank_pi, Fintype.card_fin]
    omega

private lemma unique_space {U U' : Grass n k S} {Z : Hilbert n k S}
    (h : Projectivizes U Z) (h' : Projectivizes U' Z) : U = U' := by
  have he : U.space = U'.space := by
    funext R s
    apply Module.Grassmannian.ext
    ext v
    rw [← cone_iff, ← cone_iff, ← h R s, ← h' R s]
  cases U
  cases U'
  congr

private lemma unique_family {U : Grass n k S} {Z Z' : Hilbert n k S}
    (h : Projectivizes U Z) (h' : Projectivizes U Z') : Z = Z' := by
  have he : Z.ideal = Z'.ideal := by
    funext R s
    rw [h R s, h' R s]
  cases Z
  cases Z'
  congr

/- 同一个开集既控制域值测试，也控制任意 T → S 上的拉回。
   用 T 的剩余域点检测映射的像是否落在开集中。 -/
private lemma open_test (hkn : k ≤ n) {U : Grass n k S} {Z : Hilbert n k S}
    (h : Projectivizes U Z) (I : Index n k) (W : S.Opens)
    (hw : ∀ R (s : Spec R ⟶ S), Complementary I U R s ↔ ∀ t, s t ∈ W) :
    locus I Z = (W : Set S) ∧
    ∀ (T : Scheme.{0}) (f : T ⟶ S),
      Hilbert.pull f Z ∈ (hilbertChart I).obj (op T) ↔ ∀ t, f t ∈ W := by
  have he (K : Type) [Field K] (s : Spec (.of K) ⟶ S) :
      Avoids I (Z.ideal (.of K) s) ↔ ∀ t, s t ∈ W := by
    rw [h _ s]
    exact (field_test hkn I (U.space (.of K) s)).trans (hw _ s)
  constructor
  · ext x
    change Avoids I (Z.ideal (S.residueField x) (S.fromSpecResidueField x)) ↔ x ∈ W
    have hx : Avoids I (Z.ideal (S.residueField x) (S.fromSpecResidueField x)) ↔
        ∀ u : Spec (S.residueField x), S.fromSpecResidueField x u ∈ W :=
      he (S.residueField x) (S.fromSpecResidueField x)
    rw [hx]
    simp
  · intro T f
    constructor
    · intro hz t
      have ht : ∀ u : Spec (T.residueField t), (T.fromSpecResidueField t ≫ f) u ∈ W :=
        (he (T.residueField t) (T.fromSpecResidueField t ≫ f)).mp
          (hz (T.residueField t) (T.fromSpecResidueField t))
      simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using ht default
    · intro ht K _ s
      apply (he K (s ≫ f)).mpr
      intro t
      rw [Scheme.Hom.comp_apply]
      exact ht (s t)

private lemma chart_iff (hkn : k ≤ n) (hc : StandardCover n k) {U : Grass n k S}
    {Z : Hilbert n k S} (h : Projectivizes U Z) (I : Index n k) :
    Z ∈ (hilbertChart I).obj (op S) ↔ U ∈ (grassChart I).obj (op S) := by
  obtain ⟨W, _, hw⟩ := hc S U
  constructor
  · intro hz R s
    apply (hw I R s).mpr
    intro t
    have hl : s t ∈ locus I Z :=
      hz (S.residueField (s t)) (S.fromSpecResidueField (s t))
    rw [(open_test hkn h I (W I) (hw I)).1] at hl
    exact hl
  · intro hu K _ s
    change Avoids I (Z.ideal (.of K) s)
    rw [h _ s]
    exact (field_test hkn I (U.space (.of K) s)).mpr (hu _ s)

private lemma cover (hkn : k ≤ n) (hc : StandardCover n k)
    (hp : PlaneClassification n k) (Z : Hilbert n k S) :
    (∀ I, IsOpen (locus I Z)) ∧ (∀ x : S, ∃ I, x ∈ locus I Z) ∧
    ∀ I (T : Scheme.{0}) (f : T ⟶ S),
      Hilbert.pull f Z ∈ (hilbertChart I).obj (op T) ↔ ∀ t, f t ∈ locus I Z := by
  obtain ⟨U, h⟩ := (hp S).2 Z
  obtain ⟨W, hcov, hw⟩ := hc S U
  have he (I : Index n k) := open_test hkn h I (W I) (hw I)
  refine ⟨fun I => ?_, fun x => ?_, fun I T f => ?_⟩
  · rw [(he I).1]
    exact (W I).isOpen
  · obtain ⟨I, hx⟩ := hcov x
    exact ⟨I, (he I).1.symm ▸ hx⟩
  · rw [(he I).1]
    exact (he I).2 T f

/- 从双向存在性构造各图之间的双射。自然性由各个仿射测试上的
   线性理想公式和闭子概形的唯一性推出。 -/
private lemma chart_iso (hkn : k ≤ n) (hc : StandardCover n k)
    (hp : PlaneClassification n k) (I : Index n k) :
    ∃ e : (grassChart I).toFunctor ≅ (hilbertChart I).toFunctor,
      ∀ (S : Scheme.{0}) (U : (grassChart I).toFunctor.obj (op S)),
        Projectivizes U.val (e.hom.app (op S) U).val := by
  let F (A : Scheme.{0}ᵒᵖ) (U : (grassChart I).toFunctor.obj A) :
      (hilbertChart I).toFunctor.obj A :=
    ⟨((hp A.unop).1 U.val).choose,
      (chart_iff hkn hc ((hp A.unop).1 U.val).choose_spec I).mpr U.property⟩
  have hf (A : Scheme.{0}ᵒᵖ) (U : (grassChart I).toFunctor.obj A) :
      Projectivizes U.val (F A U).val := ((hp A.unop).1 U.val).choose_spec
  have hb (A : Scheme.{0}ᵒᵖ) : Function.Bijective (F A) := by
    constructor
    · intro U V he
      have hu := hf A U
      rw [he] at hu
      exact Subtype.ext (unique_space hu (hf A V))
    · intro Z
      obtain ⟨U, hu⟩ := (hp A.unop).2 Z.val
      let u : (grassChart I).toFunctor.obj A :=
        ⟨U, (chart_iff hkn hc hu I).mp Z.property⟩
      exact ⟨u, Subtype.ext (unique_family (hf A u) hu)⟩
  let e (A : Scheme.{0}ᵒᵖ) : (grassChart I).toFunctor.obj A ≅
      (hilbertChart I).toFunctor.obj A := (Equiv.ofBijective (F A) (hb A)).toIso
  have natural {A B : Scheme.{0}ᵒᵖ} (f : A ⟶ B) :
      (grassChart I).toFunctor.map f ≫ (e B).hom =
        (e A).hom ≫ (hilbertChart I).toFunctor.map f := by
    apply ConcreteCategory.hom_ext
    intro U
    apply Subtype.ext
    change (F B ((grassChart I).toFunctor.map f U)).val =
      Hilbert.pull f.unop (F A U).val
    apply unique_family (hf B ((grassChart I).toFunctor.map f U))
    intro R s
    exact hf A U R (s ≫ f.unop)
  exact ⟨NatIso.ofComponents e natural, fun S U => hf (op S) U⟩

end OMA.S_mo_335946_c2

open OMA.S_mo_335946_c2

theorem OMA.solution : type_of% @OMA.S_mo_335946_c2.main := by
  intro n k hkn hc hp
  exact ⟨fun _ Z => cover hkn hc hp Z, fun _ _ _ h => chart_iff hkn hc h,
    chart_iso hkn hc hp⟩
