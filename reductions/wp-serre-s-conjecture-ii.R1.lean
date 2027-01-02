import OMAStatements.S_wp_serre_s_conjecture_ii

-- Reduction wp-serre-s-conjecture-ii.R1 of Serre's conjecture II
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_serre_s_conjecture_ii_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj BigOperators
open OMA.S_wp_serre_s_conjecture_ii
universe u
noncomputable section

-- In a prime cyclic quotient, the norm equation for one generator suffices.
-- The solution and the datum both have to be defined over the kernel field.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] [Countable K] [Infinite K],
    CohomologicalDimensionAtMostTwo K →
    ∀ (G : KGroup K), IsSemisimple G → IsSimplyConnected G →
    ∀ (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
      (H : Subgroup (Gal(E/K))) (N : Subgroup H) [N.Normal],
      Nat.Prime (Nat.card (H ⧸ N)) →
      let t : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
        fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
      let q : Galois K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
      let U := H.comap q
      let π := (QuotientGroup.mk' N).comp (q.subgroupComap H)
      ∀ σ : U, Subgroup.zpowers (π σ) = ⊤ →
      ∀ a : geometricPoint K ⟶ G.X, (∀ τ : U, π τ = 1 → t τ.val ≫ a = a) →
        ((List.range (Nat.card (H ⧸ N))).map (fun i => t (σ.val ^ i) ≫ a)).prod = 1 →
        ∃ b : geometricPoint K ⟶ G.X,
          (∀ τ : U, π τ = 1 → t τ.val ≫ b = b) ∧ a * (t σ.val ≫ b) = b

-- In the noncyclic simple case we only need compatibility of two local solutions.
-- The restriction at a maximal subgroup is normalized to the identity. Factor the
-- other solution into two elements fixed on the respective subgroups.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] [Countable K] [Infinite K],
    CohomologicalDimensionAtMostTwo K →
    ∀ (G : KGroup K), IsSemisimple G → IsSimplyConnected G →
    ∀ (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
      (H : Subgroup (Gal(E/K))) (N : Subgroup H) [N.Normal],
      IsSimpleGroup (H ⧸ N) → ¬ IsCyclic (H ⧸ N) →
      let t : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
        fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
      let q : Galois K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
      let U := H.comap q
      let π := (QuotientGroup.mk' N).comp (q.subgroupComap H)
      ∃ J : Subgroup (H ⧸ N), IsCoatom J ∧ ∃ s : H ⧸ N, s ∉ J ∧
      ∀ d : U → (geometricPoint K ⟶ G.X),
        (∀ σ τ, d (σ * τ) = d σ * (t σ.val ≫ d τ)) →
        (∀ σ, π σ ∈ J → d σ = 1) →
        (∀ T : Subgroup (H ⧸ N), T ≠ ⊤ → ∃ b, ∀ σ : U, π σ ∈ T → d σ * (t σ.val ≫ b) = b) →
        ∀ z : geometricPoint K ⟶ G.X,
          (∀ σ : U, π σ ∈ Subgroup.zpowers s → d σ * (t σ.val ≫ z) = z) →
          ∃ b e : geometricPoint K ⟶ G.X,
            (∀ σ : U, π σ ∈ J → t σ.val ≫ b = b) ∧
            (∀ σ : U, π σ ∈ Subgroup.zpowers s → t σ.val ≫ e = e) ∧ z = b * e

variable {K : Type u} [Field K] {Y : KScheme K} {G : KGroup K} {a : Y ⊗ G.X ⟶ Y}

-- A closed point gives a geometric point with finite orbit. The shear isomorphism
-- gives the cocycle, and an invariant point descends without assuming the torsor affine.
lemma geoExists (h : IsTorsor G Y a) : Nonempty (geometricPoint K ⟶ Y) := by
  let : Smooth Y.hom := h.2.1
  let : Nonempty Y.left := h.1
  let f : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) := (geometricPoint K).hom
  let p := pullback.fst f Y.hom
  let q := pullback.snd f Y.hom
  have : Surjective f := ⟨fun y => ⟨IsLocalRing.closedPoint (AlgebraicClosure K), Subsingleton.elim _ _⟩⟩
  have : Nonempty ↥(pullback f Y.hom) := by
    obtain ⟨x, _⟩ := q.surjective (Classical.arbitrary Y.left)
    exact ⟨x⟩
  have : JacobsonSpace ↥(pullback f Y.hom) := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty (α := ↥(pullback f Y.hom))) isOpen_univ.isLocallyClosed
  obtain ⟨e, he⟩ := (pointEquivClosedPoint (K := AlgebraicClosure K) p).symm ⟨x, hx⟩
  exact ⟨Over.homMk (e ≫ q) (by
    change (e ≫ q) ≫ Y.hom = f
    rw [Category.assoc, show q ≫ Y.hom = p ≫ f from pullback.condition.symm,
      ← Category.assoc, he, Category.id_comp])⟩

lemma twist_mul (σ τ : Galois K) :
    let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
    twist (σ * τ) = twist σ ≫ twist τ := by
  intro twist
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  rfl

lemma fixedMap [PerfectField K] {R : CommRingCat.{u}} (φ : R ⟶ CommRingCat.of (AlgebraicClosure K))
    (h : ∀ σ : Galois K, φ ≫ CommRingCat.ofHom σ.toAlgHom.toRingHom = φ) :
    ∃ ψ : R ⟶ CommRingCat.of K, ψ ≫ CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) = φ := by
  let i := algebraMap K (AlgebraicClosure K)
  have hr (x : R) : ∃ y : K, i y = φ x := by
    apply IntermediateField.mem_bot.mp
    apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
    intro σ
    exact congrArg (fun (f : R ⟶ CommRingCat.of (AlgebraicClosure K)) => f x) (h σ)
  choose f hf using hr
  let g : R →+* K :=
    { toFun := f
      map_one' := i.injective (by rw [hf, map_one, map_one])
      map_zero' := i.injective (by rw [hf, map_zero, map_zero])
      map_add' := fun x y => i.injective (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun x y => i.injective (by rw [hf, map_mul, map_mul, hf, hf]) }
  exact ⟨CommRingCat.ofHom g, by ext x; exact hf x⟩

lemma descend [PerfectField K] (z : geometricPoint K ⟶ Y)
    : let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
      (∀ σ : Galois K, twist σ ≫ z = z) →
    Nonempty (Over.mk (𝟙 (FieldSpec K)) ⟶ Y) := by
  intro twist hz
  obtain ⟨⟨x, φ⟩, hφ⟩ := (Scheme.SpecToEquivOfField (AlgebraicClosure K) Y.left).symm.surjective z.left
  change Spec.map φ ≫ Y.left.fromSpecResidueField x = z.left at hφ
  have hinv (σ : Galois K) : φ ≫ CommRingCat.ofHom σ.toAlgHom.toRingHom = φ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← cancel_mono (Y.left.fromSpecResidueField x), Category.assoc, hφ]
    exact congrArg Over.Hom.left (hz σ)
  obtain ⟨ψ,hψ⟩ := fixedMap φ hinv
  let i := CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))
  let p := Spec.map ψ ≫ Y.left.fromSpecResidueField x
  refine ⟨Over.homMk p ?_⟩
  change p ≫ Y.hom = 𝟙 (Spec (.of K))
  have hi : Epi (Spec.map i) := by infer_instance
  rw [← cancel_epi (Spec.map i), Category.comp_id, ← Category.assoc]
  have hz' : Spec.map i ≫ p = z.left := by
    unfold p
    rw [← Category.assoc, ← Spec.map_comp, show ψ ≫ i = φ from hψ]
    exact hφ
  exact (congrArg (· ≫ Y.hom) hz').trans (Over.w z)

lemma act_comp {S T : KScheme K} (i : S ⟶ T) (x : T ⟶ Y) (b : T ⟶ G.X) :
    i ≫ act a x b = act a (i ≫ x) (i ≫ b) := by
  rw [act, act, ← Category.assoc, comp_lift]

lemma unique_move (h : IsTorsor G Y a) {T : KScheme K} (x y : T ⟶ Y) :
    ∃! b : T ⟶ G.X, act a x b = y := by
  let F := lift (fst Y G.X) a
  have : IsIso F := h.2.2.1
  let p := lift x y ≫ inv F
  have hp : p ≫ F = lift x y := by simp [p]
  have h₁ : p ≫ fst Y G.X = x := by
    simpa [F] using congrArg (· ≫ fst Y Y) hp
  have h₂ : p ≫ a = y := by
    simpa [F] using congrArg (· ≫ snd Y Y) hp
  refine ⟨p ≫ snd Y G.X, ?_, ?_⟩
  · change lift x (p ≫ snd Y G.X) ≫ a = y
    rw [← h₁, ← comp_lift, lift_fst_snd, Category.comp_id]
    exact h₂
  · intro b hb
    have eql : lift x b = p := by
      rw [← cancel_mono F, hp]
      unfold F
      rw [comp_lift, lift_fst, show lift x b ≫ a = y from hb]
    rw [← eql, lift_snd]

lemma finite_point (h : IsTorsor G Y a) :
    let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
    ∃ z : geometricPoint K ⟶ Y, ∃ s : Finset (AlgebraicClosure K), ∀ σ τ : Galois K,
    (∀ t ∈ s, σ t = τ t) → twist σ ≫ z = twist τ ≫ z := by
  intro twist
  classical
  have : Smooth Y.hom := h.2.1
  have : Nonempty Y.left := h.1
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty (α := Y.left)) isOpen_univ.isLocallyClosed
  have : IsClosedImmersion (Y.left.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  let i := Y.left.fromSpecResidueField x
  let f : CommRingCat.of K ⟶ Y.left.residueField x := Spec.preimage (i ≫ Y.hom)
  have hf : Spec.map f = i ≫ Y.hom := Spec.map_preimage _
  have hfin : f.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hf, isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  let E := Y.left.residueField x
  let : Field E := inferInstanceAs (Field (Y.left.residueField x))
  let : Algebra K E := f.hom.toAlgebra
  have : Module.Finite K E := hfin
  let j : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let g : E ⟶ CommRingCat.of (AlgebraicClosure K) := CommRingCat.ofHom j.toRingHom
  have hg : (Spec.map g ≫ i) ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := by
    rw [Category.assoc, ← hf, ← Spec.map_comp]
    apply congrArg Spec.map
    ext v
    exact j.commutes v
  let b := Module.finBasis K E
  refine ⟨Over.homMk (Spec.map g ≫ i) hg, Finset.univ.image (fun m => j (b m)), ?_⟩
  intro σ τ he
  have heq : σ.toAlgHom.toLinearMap.comp j.toLinearMap = τ.toAlgHom.toLinearMap.comp j.toLinearMap :=
    b.ext (fun m => he (j (b m)) (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩))
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ Spec.map g ≫ i =
    Spec.map (CommRingCat.ofHom τ.toAlgHom.toRingHom) ≫ Spec.map g ≫ i
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  ext v
  exact LinearMap.congr_fun heq v

lemma cocycle_of_point (h : IsTorsor G Y a) (z : geometricPoint K ⟶ Y) :
    let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
    ∃ c : Galois K → (geometricPoint K ⟶ G.X),
      (∀ σ, act a z (c σ) = twist σ ≫ z) ∧
      ∀ σ τ, c (σ * τ) = c σ * (twist σ ≫ c τ) := by
  intro twist
  choose c hc using fun σ : Galois K => (unique_move h z (twist σ ≫ z)).exists
  refine ⟨c, hc, ?_⟩
  intro σ τ
  apply (unique_move h z (twist (σ * τ) ≫ z)).unique (hc _)
  have hw : twist (σ * τ) = twist σ ≫ twist τ := twist_mul σ τ
  rw [← (h.2.2.2 _ z).2, hc, ← act_comp, hc, hw, Category.assoc]

lemma torsor_section [PerfectField K] (h : IsTorsor G Y a)
    : let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
      (∀ c : Galois K → (geometricPoint K ⟶ G.X),
      (∃ s : Finset (AlgebraicClosure K), ∀ σ τ : Galois K,
        (∀ t ∈ s, σ t = τ t) → c σ = c τ) →
      (∀ σ τ, c (σ * τ) = c σ * (twist σ ≫ c τ)) →
      ∃ b : geometricPoint K ⟶ G.X, ∀ σ, c σ * (twist σ ≫ b) = b) →
    Nonempty (Over.mk (𝟙 (FieldSpec K)) ⟶ Y) := by
  intro twist kill
  obtain ⟨z,s,hs⟩ := finite_point h
  obtain ⟨c,hc,hm⟩ := cocycle_of_point h z
  obtain ⟨b,hb⟩ := kill c ⟨s, fun σ τ he => (unique_move h z (twist σ ≫ z)).unique
    (hc σ) ((hc τ).trans (hs σ τ he).symm)⟩ hm
  apply descend (act a z b)
  intro σ
  change twist σ ≫ act a z b = _
  erw [act_comp, ← hc, (h.2.2.2 _ z).2, hb]

-- Over finite fields, Frobenius factors through square-zero quotients. The resulting
-- lift makes the twisted orbit maps smooth. Open orbits and connectedness give Lang's
-- conclusion on geometric points.
section lang

lemma smooth_spec {A B : CommRingCat.{u}} (f : A ⟶ B)
    (h : LocallyOfFinitePresentation (Spec.map f)) (hl : ((fun {X Y : Scheme.{u}} (f : X ⟶ Y) =>
    ∀ (C : Type u) [CommRing C] (I : Ideal C), I ^ 2 = ⊥ →
    ∀ (x : Spec (.of (C ⧸ I)) ⟶ X) (y : Spec (.of C) ⟶ Y),
    x ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y →
    ∃ z : Spec (.of C) ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z = x ∧ z ≫ f = y)) (Spec.map f)) :
    Smooth (Spec.map f) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)] at h
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  let _ : Algebra A B := f.hom.toAlgebra
  refine Algebra.Smooth.mk ?_ h
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro C _ _ I hI x
  let a := CommRingCat.ofHom x.toRingHom
  let b := CommRingCat.ofHom (algebraMap A C)
  let p := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have comm : Spec.map a ≫ Spec.map f = Spec.map p ≫ Spec.map b := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext v
    exact x.commutes v
  obtain ⟨z,hz,hf⟩ := hl C I hI _ _ comm
  obtain ⟨g, rfl⟩ := Spec.map_surjective z
  rw [← Spec.map_comp, Spec.map_injective.eq_iff] at hz hf
  let w : B →ₐ[A] C :=
    { g.hom with
      commutes' := fun v => congrArg (fun (e : A ⟶ CommRingCat.of C) => e v) hf }
  exact ⟨w, by ext v; exact congrArg (fun (e : B ⟶ CommRingCat.of (C ⧸ I)) => e v) hz⟩

lemma smooth_affine {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (hl : ((fun {X Y : Scheme.{u}} (f : X ⟶ Y) =>
    ∀ (C : Type u) [CommRing C] (I : Ideal C), I ^ 2 = ⊥ →
    ∀ (x : Spec (.of (C ⧸ I)) ⟶ X) (y : Spec (.of C) ⟶ Y),
    x ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y →
    ∃ z : Spec (.of C) ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z = x ∧ z ≫ f = y)) f) : Smooth f := by
  let e := X.isoSpec
  let d := Y.isoSpec
  let g := e.inv ≫ f ≫ d.hom
  have hg : ((fun {X Y : Scheme.{u}} (f : X ⟶ Y) =>
    ∀ (C : Type u) [CommRing C] (I : Ideal C), I ^ 2 = ⊥ →
    ∀ (x : Spec (.of (C ⧸ I)) ⟶ X) (y : Spec (.of C) ⟶ Y),
    x ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y →
    ∃ z : Spec (.of C) ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z = x ∧ z ≫ f = y)) g := by
    intro C _ I hI x y hxy
    let p := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    have he : (x ≫ e.inv) ≫ f = p ≫ (y ≫ d.inv) := by
      have eq := congrArg (· ≫ d.inv) hxy
      simpa [g, p] using eq
    obtain ⟨z,hz,hf⟩ := hl _ I hI _ _ he
    refine ⟨z ≫ e.hom, ?_, ?_⟩
    · rw [← Category.assoc, hz, Category.assoc, e.inv_hom_id, Category.comp_id]
    · simp [g]
      rw [← Category.assoc, hf]
      simp
  have hgp : LocallyOfFinitePresentation g := by unfold g; infer_instance
  have hgs : Smooth g := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective g
    rw [← hφ] at hgp hg ⊢
    exact smooth_spec φ hgp hg
  have : Smooth (e.hom ≫ g ≫ d.inv) := by infer_instance
  simpa [g] using this

lemma fp_self {X B : Scheme.{u}} (f : X ⟶ X) (p : X ⟶ B) [Smooth p]
    [IsLocallyNoetherian B] (he : f ≫ p = p) : LocallyOfFinitePresentation f := by
  have : LocallyOfFiniteType (f ≫ p) := by rw [he]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  infer_instance

variable [Fintype K]

lemma fst_lift (C : Type u) [CommRing C] [Algebra K C] (I : Ideal C) (hI : I ^ 2 = ⊥) :
    ∃ ρ : C ⧸ I →+* C, ∀ x : C, ρ (Ideal.Quotient.mk I x) = x ^ Fintype.card K := by
  let F := (FiniteField.frobeniusAlgHom K C).toRingHom
  have he (x : C) (hx : x ∈ I) : F x = 0 := by
    have ha := Ideal.pow_le_pow_right (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
      (Ideal.pow_mem_pow hx _)
    rw [hI] at ha
    exact ha
  exact ⟨Ideal.Quotient.lift I F he, fun _ => rfl⟩

omit [Fintype K] in
lemma orbit_cover {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [JacobsonSpace X]
    {I : Type u} (c : I → X) (hc : ∀ x ∈ closedPoints X, ∃ i, c i = x)
    (S : I → Set X) (ho : ∀ i, IsOpen (S i)) (hself : ∀ i, c i ∈ S i)
    (heq : ∀ i j k, c k ∈ S i → c k ∈ S j → c i ∈ S j)
    (i j : I) : c j ∈ S i := by
  let V : Set X := ⋃ l : I, ⋃ (_ : c l ∉ S i), S l
  have hv : IsOpen V := isOpen_iUnion fun l => isOpen_iUnion fun _ => ho l
  have disj : Disjoint (S i) V := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra he
    obtain ⟨x, ⟨hi,hx⟩, hcl⟩ := nonempty_inter_closedPoints (Set.nonempty_iff_ne_empty.mpr he)
      ((ho i).inter hv).isLocallyClosed
    obtain ⟨k,rfl⟩ := hc x hcl
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hne, hmem⟩ := Set.mem_iUnion.mp hl
    exact hne (heq l i k hmem hi)
  have hcover : Set.univ ⊆ S i ∪ V := by
    intro x _
    by_contra hx
    obtain ⟨y,hy,hcl⟩ := nonempty_inter_closedPoints (show ((S i ∪ V)ᶜ).Nonempty from ⟨x,hx⟩)
      ((ho i).union hv).isClosed_compl.isLocallyClosed
    obtain ⟨l,rfl⟩ := hc y hcl
    exact hy (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr
      ⟨fun e => hy (Or.inl e),hself l⟩⟩))
  have hdis : Set.univ ∩ (S i ∩ V) = ∅ := by
    rw [Set.univ_inter, Set.disjoint_iff_inter_eq_empty.mp disj]
  have hor := isPreconnected_iff_subset_of_disjoint.mp isPreconnected_univ (S i) V
    (ho i) hv hcover hdis
  rcases hor with hh|hh
  · exact hh (Set.mem_univ _)
  · exact (Set.disjoint_left.mp disj (hself i) (hh (Set.mem_univ _))).elim

omit [Fintype K] in
lemma pair_section {B : KScheme K} (p : B.left ⟶ (B ⊗ G.X).left)
    (he : p ≫ (fst B G.X).left = 𝟙 _) :
    ∃ y : B ⟶ G.X, (lift (𝟙 B) y).left = p := by
  have hp : p ≫ (B ⊗ G.X).hom = B.hom := by
    rw [← Over.w (fst B G.X), ← Category.assoc, he, Category.id_comp]
  let q : B ⟶ B ⊗ G.X := Over.homMk p hp
  have hq : q ≫ fst B G.X = 𝟙 _ := Over.OverMorphism.ext he
  refine ⟨q ≫ snd _ _, ?_⟩
  rw [← hq, ← comp_lift, lift_fst_snd, Category.comp_id]
  rfl

omit [Fintype K] in
lemma section_closed {L : Type u} [Field L] [IsAlgClosed L] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of L)) [LocallyOfFiniteType p] (x : X) (hx : x ∈ closedPoints X) :
    ∃ f : Spec (.of L) ⟶ X, f ≫ p = 𝟙 _ ∧ f (IsLocalRing.closedPoint L) = x := by
  obtain ⟨⟨f,hf⟩,he⟩ := (pointEquivClosedPoint p).surjective ⟨x,hx⟩
  exact ⟨f,hf,congrArg Subtype.val he⟩

omit [Fintype K] in
lemma section_in_range {L : Type u} [Field L] [IsAlgClosed L] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of L)) [LocallyOfFiniteType p]
    {u : X ⟶ X} (hu : u ≫ p = p)
    (g : Spec (.of L) ⟶ X) (hg : g ≫ p = 𝟙 _)
    (h : g (IsLocalRing.closedPoint L) ∈ Set.range u) :
    ∃ f : Spec (.of L) ⟶ X, f ≫ p = 𝟙 _ ∧ f ≫ u = g := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  have hc : IsClosed {g (IsLocalRing.closedPoint L)} := ((pointEquivClosedPoint p) ⟨g,hg⟩).property
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy,hcl⟩ := nonempty_inter_closedPoints
    (show (u ⁻¹' {g (IsLocalRing.closedPoint L)}).Nonempty from ⟨x,hx⟩)
    (hc.preimage u.continuous).isLocallyClosed
  obtain ⟨f,hf,he⟩ := section_closed p y hcl
  refine ⟨f,hf,ext_of_apply_closedPoint_eq p (by rw [Category.assoc, hu, hf]) hg ?_⟩
  change u (f (IsLocalRing.closedPoint L)) = _
  rw [he]
  exact hy

set_option maxHeartbeats 2400000 in
lemma lang_shift [IsAffine G.X.left] (h : IsLinearConnected G) (a b : geometricPoint K ⟶ G.X) :
    let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
    ∃ g : geometricPoint K ⟶ G.X, g⁻¹ * a *
      (twist (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)) ≫ g) = b := by
  intro twist
  let liftsNil {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
    ∀ (C : Type u) [CommRing C] (I : Ideal C), I ^ 2 = ⊥ →
      ∀ (x : Spec (.of (C ⧸ I)) ⟶ X) (y : Spec (.of C) ⟶ Y),
      x ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y →
      ∃ z : Spec (.of C) ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z = x ∧ z ≫ f = y

  let powSpec {C : CommRingCat.{u}} (p : Spec C ⟶ FieldSpec K) : Spec C ⟶ Spec C :=
    let _ : Algebra K C := (Spec.preimage p).hom.toAlgebra
    Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K C).toRingHom)

  have powSpec_natural {C D : CommRingCat.{u}} (p : Spec C ⟶ FieldSpec K)
      (q : Spec D ⟶ FieldSpec K) (f : Spec C ⟶ Spec D) :
      powSpec p ≫ f = f ≫ powSpec q := by
    obtain ⟨φ,rfl⟩ := Spec.map_surjective f
    unfold powSpec
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext v
    exact (map_pow φ.hom v (Fintype.card K)).symm

  have powSpec_comm {C : CommRingCat.{u}} (p : Spec C ⟶ FieldSpec K) :
      powSpec p ≫ p = p := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective (show Spec C ⟶ Spec (.of K) from p)
    unfold powSpec
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext v
    exact (map_pow φ.hom v (Fintype.card K)).symm.trans
      (congrArg φ.hom (FiniteField.pow_card v))

  let powAffine (X : Scheme.{u}) [IsAffine X] (p : X ⟶ FieldSpec K) : X ⟶ X :=
    X.isoSpec.hom ≫ powSpec (X.isoSpec.inv ≫ p) ≫ X.isoSpec.inv

  have powAffine_comm (X : Scheme.{u}) [IsAffine X] (p : X ⟶ FieldSpec K) :
      powAffine X p ≫ p = p := by
    unfold powAffine
    simp only [Category.assoc, powSpec_comm]
    simp

  let qFrob (T : KScheme K) [IsAffine T.left] : T ⟶ T :=
    Over.homMk (powAffine _ T.hom) (powAffine_comm _ _)

  have qFrob_natural {X : KScheme K} [IsAffine X.left] {C : CommRingCat.{u}}
      (p : Spec C ⟶ FieldSpec K) (x : Over.mk p ⟶ X) :
      (Over.homMk (powSpec p) (powSpec_comm p) : Over.mk p ⟶ Over.mk p) ≫ x = x ≫ qFrob X := by
    apply Over.OverMorphism.ext
    change powSpec p ≫ x.left = x.left ≫ powAffine _ X.hom
    have he := powSpec_natural p (X.left.isoSpec.inv ≫ X.hom) (x.left ≫ X.left.isoSpec.hom)
    have he' := congrArg (· ≫ X.left.isoSpec.inv) he
    simpa [powAffine] using he'

  let shift {T : KScheme K} (y g : T ⟶ G.X) : T ⟶ G.X :=
    g⁻¹ * y * (g ≫ qFrob G.X)

  have shift_comp {T S : KScheme K} (r : S ⟶ T) (y g : T ⟶ G.X) :
      r ≫ shift y g = shift (r ≫ y) (r ≫ g) := by
    simp only [shift, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]

  have shift_lift {T T₀ : KScheme K} (r : T₀ ⟶ T) (d : T ⟶ T₀)
      (ht : ∀ g : T ⟶ G.X, d ≫ r ≫ g = g ≫ qFrob G.X)
      (ht₀ : ∀ g : T₀ ⟶ G.X, r ≫ d ≫ g = g ≫ qFrob G.X)
      (y b : T ⟶ G.X) (g : T₀ ⟶ G.X) (he : shift (r ≫ y) g = r ≫ b) :
      ∃ z : T ⟶ G.X, r ≫ z = g ∧ shift y z = b := by
    let z := y * (d ≫ g) * b⁻¹
    have hr : r ≫ z = g := by
      unfold z
      rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ht₀, ← he]
      unfold shift
      group
    refine ⟨z, hr, ?_⟩
    unfold shift
    rw [← ht, hr]
    unfold z
    group

  let orbitMap {B : KScheme K} (y : B ⟶ G.X) : B ⊗ G.X ⟶ B ⊗ G.X :=
    lift (fst _ _) (shift (fst _ _ ≫ y) (snd _ _))

  have orbitMap_pair {B T : KScheme K} (y : B ⟶ G.X) (r : T ⟶ B) (g : T ⟶ G.X) :
      lift r g ≫ orbitMap y = lift r (shift (r ≫ y) g) := by
    unfold orbitMap
    rw [comp_lift, shift_comp, lift_fst, lift_snd,
      ← Category.assoc, lift_fst]

  have squareLift (C : Type u) [CommRing C] (I : Ideal C) (hI : I ^ 2 = ⊥)
      (p : Spec (.of C) ⟶ FieldSpec K) :
      let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
      let r : Over.mk (i ≫ p) ⟶ Over.mk p := Over.homMk i rfl
      ∃ d : Over.mk p ⟶ Over.mk (i ≫ p),
        (∀ g : Over.mk p ⟶ G.X, d ≫ r ≫ g = g ≫ qFrob G.X) ∧
        (∀ g : Over.mk (i ≫ p) ⟶ G.X, r ≫ d ≫ g = g ≫ qFrob G.X) := by
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let r : Over.mk (i ≫ p) ⟶ Over.mk p := Over.homMk i rfl
    let _ : Algebra K C := (Spec.preimage p).hom.toAlgebra
    obtain ⟨ρ, hρ⟩ := fst_lift (K := K) C I hI
    let j := Spec.map (CommRingCat.ofHom ρ)
    have hj : j ≫ i = powSpec p := by
      unfold j i powSpec
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext v
      exact hρ v
    have hi : i ≫ j = powSpec (i ≫ p) := by
      unfold j i powSpec
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro v
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
      change Ideal.Quotient.mk I (ρ (Ideal.Quotient.mk I x)) = (Ideal.Quotient.mk I x) ^ Fintype.card K
      rw [hρ, map_pow]
    let d : Over.mk p ⟶ Over.mk (i ≫ p) := Over.homMk j (by
      change j ≫ i ≫ p = p
      rw [← Category.assoc, hj, powSpec_comm])
    refine ⟨d, ?_, ?_⟩
    · intro g
      exact (Category.assoc d r g).symm.trans
        ((congrArg (· ≫ g) (Over.OverMorphism.ext hj)).trans (qFrob_natural p g))
    · intro g
      exact (Category.assoc r d g).symm.trans
        ((congrArg (· ≫ g) (Over.OverMorphism.ext hi)).trans (qFrob_natural (i ≫ p) g))

  have orbit_lift_aux {T T₀ B : KScheme K} (r : T₀ ⟶ T) (d : T ⟶ T₀)
      (ht : ∀ g : T ⟶ G.X, d ≫ r ≫ g = g ≫ qFrob G.X)
      (ht₀ : ∀ g : T₀ ⟶ G.X, r ≫ d ≫ g = g ≫ qFrob G.X)
      (y : B ⟶ G.X) (x : T₀ ⟶ B ⊗ G.X) (b : T ⟶ B ⊗ G.X)
      (hx : x ≫ orbitMap y = r ≫ b) :
      ∃ z : T ⟶ B ⊗ G.X, r ≫ z = x ∧ z ≫ orbitMap y = b := by
    have h₁ : x ≫ fst _ _ = r ≫ b ≫ fst _ _ := by
      simpa [orbitMap] using congrArg (· ≫ fst B G.X) hx
    have h₂ : shift (r ≫ (b ≫ fst _ _) ≫ y) (x ≫ snd _ _) = r ≫ b ≫ snd _ _ := by
      have h' := congrArg (· ≫ snd B G.X) hx
      simp only [orbitMap, Category.assoc, lift_snd, shift_comp] at h'
      rw [← Category.assoc x, h₁] at h'
      simpa only [Category.assoc] using h'
    obtain ⟨z,hz,he⟩ := shift_lift r d ht ht₀ _ _ _ h₂
    refine ⟨lift (b ≫ fst _ _) z, ?_, ?_⟩
    · rw [comp_lift, hz, ← h₁, ← comp_lift, lift_fst_snd, Category.comp_id]
    · rw [orbitMap_pair, he, ← comp_lift, lift_fst_snd, Category.comp_id]

  have orbit_lifts {B : KScheme K} (y : B ⟶ G.X) :
      liftsNil (orbitMap y).left := by
    intro C _ I hI x b he
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let p := b ≫ (B ⊗ G.X).hom
    let r : Over.mk (i ≫ p) ⟶ Over.mk p := Over.homMk i rfl
    let b' : Over.mk p ⟶ B ⊗ G.X := Over.homMk b rfl
    have he' : x ≫ (B ⊗ G.X).hom = i ≫ p := by
      calc
        _ = x ≫ (orbitMap y).left ≫ (B ⊗ G.X).hom := by rw [Over.w]
        _ = _ := by rw [← Category.assoc, he, Category.assoc]
    let x' : Over.mk (i ≫ p) ⟶ B ⊗ G.X := Over.homMk x he'
    obtain ⟨d,hd,h₀⟩ := squareLift C I hI p
    obtain ⟨z,hz,hf⟩ := orbit_lift_aux r d hd h₀ y x' b' (Over.OverMorphism.ext he)
    exact ⟨z.left, congrArg Over.Hom.left hz, congrArg Over.Hom.left hf⟩

  have orbit_pr {B : KScheme K} (y : B ⟶ G.X) :
      (orbitMap y).left ≫ (fst B G.X).left = (fst B G.X).left :=
    congrArg Over.Hom.left (lift_fst _ _)

  have orbit_smooth (h : IsLinearConnected G) {B : KScheme K}
      [IsAffine B.left] [IsLocallyNoetherian B.left] (y : B ⟶ G.X) :
      Smooth (orbitMap y).left := by
    have : IsAffineHom G.X.hom := h.1
    have : Smooth G.X.hom := h.2.1
    have : Smooth (fst B G.X).left := by rw [Over.fst_left]; infer_instance
    have : IsAffine (B ⊗ G.X).left := by
      rw [Over.tensorObj_left]
      infer_instance
    have := fp_self _ _ (orbit_pr y)
    exact smooth_affine _ (orbit_lifts y)

  have geometric_frob (x : geometricPoint K ⟶ G.X) :
      x ≫ qFrob G.X = twist (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)) ≫ x := by
    let p : Spec (.of (AlgebraicClosure K)) ⟶ FieldSpec K := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    have e : (Over.homMk (powSpec p) (powSpec_comm p) : Over.mk p ⟶ Over.mk p) =
        twist (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)) := by
      apply Over.OverMorphism.ext
      change powSpec p = Spec.map _
      apply congrArg Spec.map
      ext v
      rfl
    exact (qFrob_natural p x).symm.trans (congrArg (· ≫ x) e)

  have shift_join (a b g h : geometricPoint K ⟶ G.X)
      (he : shift a g = shift b h) :
      ∃ u : geometricPoint K ⟶ G.X, shift b u = a := by
    refine ⟨h * g⁻¹, ?_⟩
    unfold shift at *
    rw [geometric_frob, MonObj.comp_mul, GrpObj.comp_inv]
    rw [geometric_frob, geometric_frob] at he
    have e : g * (h⁻¹ * b * (twist (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)) ≫ h)) *
        (twist (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)) ≫ g)⁻¹ = a := by
      rw [← he]
      group
    refine Eq.trans ?_ e
    group

  have lang_orbit (h : IsLinearConnected G) (a b : geometricPoint K ⟶ G.X) :
      ∃ g : geometricPoint K ⟶ G.X, shift a g = b := by
    let B := geometricPoint K
    let Z := (B ⊗ G.X).left
    let p : Z ⟶ Spec (.of (AlgebraicClosure K)) := (fst B G.X).left
    let t : ↥(Spec (.of (AlgebraicClosure K))) := IsLocalRing.closedPoint (AlgebraicClosure K)
    have : Smooth G.X.hom := h.2.1
    have : GeometricallyConnected G.X.hom := h.2.2
    have : IsAffine B.left := inferInstanceAs (IsAffine (Spec (.of (AlgebraicClosure K))))
    have : IsLocallyNoetherian B.left := inferInstanceAs (IsLocallyNoetherian (Spec (.of (AlgebraicClosure K))))
    have : Smooth p := by
      change Smooth (pullback.fst B.hom G.X.hom)
      infer_instance
    have : GeometricallyConnected p := by
      change GeometricallyConnected (pullback.fst B.hom G.X.hom)
      infer_instance
    have : ConnectedSpace Z := GeometricallyConnected.connectedSpace_of_subsingleton p
    have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace p
    let secPt := fun x : B ⟶ G.X => (show Spec (.of (AlgebraicClosure K)) ⟶ Z from (lift (𝟙 B) x).left)
    let c := fun x : B ⟶ G.X => secPt x t
    let S := fun y : B ⟶ G.X => Set.range ((orbitMap y).left : Z ⟶ Z)
    have hsecPt (x : B ⟶ G.X) : secPt x ≫ p = 𝟙 _ := congrArg Over.Hom.left (lift_fst (𝟙 B) x)
    have hc : ∀ x ∈ closedPoints Z, ∃ y, c y = x := by
      intro x hx
      obtain ⟨f,hf,he⟩ := section_closed p x hx
      obtain ⟨y, hy⟩ := pair_section (G := G) (B := B) f hf
      exact ⟨y, (congrArg (fun e : Spec (.of (AlgebraicClosure K)) ⟶ Z => e t) hy).trans he⟩
    have ho (y : B ⟶ G.X) : IsOpen (S y) := by
      have := orbit_smooth h y
      exact (orbitMap y).left.isOpenMap.isOpen_range
    have hom (y g : B ⟶ G.X) :
        secPt g ≫ (orbitMap y).left = secPt (shift y g) := by
      have he := orbitMap_pair y (𝟙 B) g
      rw [Category.id_comp] at he
      exact congrArg Over.Hom.left he
    have hmem (y x : B ⟶ G.X) : c x ∈ S y ↔ ∃ g, shift y g = x := by
      constructor
      · intro hcy
        obtain ⟨f,hf,hfx⟩ := section_in_range p (orbit_pr y) (secPt x) (hsecPt x) hcy
        obtain ⟨g, hg⟩ := pair_section (B := B) f hf
        have he : secPt g = f := hg
        rw [← he, hom] at hfx
        have e : lift (𝟙 B) (shift y g) = lift (𝟙 B) x :=
          Over.OverMorphism.ext hfx
        exact ⟨g, by simpa using congrArg (· ≫ snd B G.X) e⟩
      · rintro ⟨g, rfl⟩
        exact ⟨c g, congrArg (fun e : Spec (.of (AlgebraicClosure K)) ⟶ Z => e t) (hom y g)⟩
    apply (hmem a b).mp
    refine orbit_cover c hc S ho ?_ ?_ a b
    · intro y
      apply (hmem y y).mpr
      exact ⟨1, by unfold shift; rw [geometric_frob, MonObj.comp_one, inv_one, one_mul, mul_one]⟩
    · intro y z x hy hz
      obtain ⟨g,hg⟩ := (hmem y x).mp hy
      obtain ⟨u,hu⟩ := (hmem z x).mp hz
      exact (hmem z y).mpr (shift_join y z g u (hg.trans hu.symm))

  obtain ⟨g,hg⟩ := lang_orbit h a b
  exact ⟨g, by unfold shift at hg; rw [geometric_frob] at hg; exact hg⟩

lemma frobenius_fixed (x : (AlgebraicClosure K))
    (hx : FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K) x = x) (σ : Galois K) : σ x = x := by
  let f : Polynomial K := Polynomial.X ^ Fintype.card K - Polynomial.X
  have hs : f.Splits := by
    unfold f
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      ← Finset.card_def, Finset.card_univ, FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
  have he : (Polynomial.map (algebraMap K (AlgebraicClosure K)) f).IsRoot x := by
    change x ^ Fintype.card K = x at hx
    simp [f, Polynomial.IsRoot.def, hx]
  obtain ⟨v, rfl⟩ := hs.mem_range_of_isRoot
    (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card) he
  exact σ.commutes v

lemma frobenius_descend [PerfectField K] (z : geometricPoint K ⟶ Y)
    : let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
      (twist (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)) ≫ z = z) →
    Nonempty (Over.mk (𝟙 (FieldSpec K)) ⟶ Y) := by
  intro twist hz
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)
  obtain ⟨⟨x, φ⟩, hφ⟩ := (Scheme.SpecToEquivOfField (AlgebraicClosure K) Y.left).symm.surjective z.left
  change Spec.map φ ≫ Y.left.fromSpecResidueField x = z.left at hφ
  have he : φ ≫ CommRingCat.ofHom F.toAlgHom.toRingHom = φ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← cancel_mono (Y.left.fromSpecResidueField x), Category.assoc, hφ]
    exact congrArg Over.Hom.left hz
  apply descend z
  intro σ
  have he' : φ ≫ CommRingCat.ofHom σ.toAlgHom.toRingHom = φ := by
    ext v
    exact frobenius_fixed (K := K) (φ v)
      (congrArg (fun (f : Y.left.residueField x ⟶ CommRingCat.of (AlgebraicClosure K)) => f v) he) σ
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ z.left = z.left
  rw [← hφ, ← Category.assoc, ← Spec.map_comp, he']

lemma finite_field [PerfectField K] (h : IsLinearConnected G) (ht : IsTorsor G Y a) :
    Nonempty (Over.mk (𝟙 (FieldSpec K)) ⟶ Y) := by
  have : IsAffineHom G.X.hom := h.1
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
    fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
  obtain ⟨z⟩ := geoExists ht
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)
  obtain ⟨d,hd,-⟩ := unique_move ht z (twist F ≫ z)
  obtain ⟨b,hb⟩ := lang_shift (G := G) h d 1
  rw [mul_assoc, inv_mul_eq_one] at hb
  apply frobenius_descend (act a z b)
  change twist F ≫ act a z b = _
  erw [act_comp, ← show act a z d = twist (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)) ≫ z from hd,
    (ht.2.2.2 _ z).2, ← hb]

end lang

-- Build a countable subfield which retains the cohomological bound. After labelling
-- the finite module by a finite ordinal, the differential is a constraint on a finite
-- list of values. Only finitely many such constraints depend on any given finite support.
-- Keep one solution support for each soluble constraint, then close under this operation.
section transfer
variable [PerfectField K]
set_option maxHeartbeats 1200000 in
lemma supports (hK : CohomologicalDimensionAtMostTwo K) :
    ∃ enlarge : Finset (AlgebraicClosure K) → Set (AlgebraicClosure K),
      (∀ S, (enlarge S).Countable) ∧
      ∀ {M : Type u} [AddCommGroup M] [Finite M]
      (ρ : Galois K →* Multiplicative (AddAut M))
      (n : ℕ) (c : (Fin (n+3) → Galois K) → M) (S : Finset (AlgebraicClosure K)),
      (∀ σ τ : Galois K, (∀ x ∈ S, σ x = τ x) → ρ σ = ρ τ) →
      (∀ g h : Fin (n+3) → Galois K, (∀ i a, a ∈ S → g i a = h i a) → c g = c h) →
      coboundary ρ c = 0 →
      ∃ (T : Finset (AlgebraicClosure K)) (b : (Fin (n+2) → Galois K) → M),
        ↑T ⊆ enlarge S ∧
        (∀ g h : Fin (n+2) → Galois K, (∀ i a, a ∈ T → g i a = h i a) → b g = b h) ∧ coboundary ρ b = c := by
  classical
  let Pattern (d m : ℕ) := Fin m × (Fin d → Fin m) × Fin m

  let Rule (d m : ℕ) :=
    (Fin (d+1) → Galois K) → Set (Pattern d m)

  let faces {d m : ℕ} (b : (Fin d → Galois K) → Fin m) (g : Fin (d+1) → Galois K) :
      Pattern d m :=
    (b (g ∘ Fin.succ), fun i => b (mergeArguments g i), b (g ∘ Fin.castSucc))

  let controlled {n : ℕ} {M : Type} (S : Finset (AlgebraicClosure K))
      (c : (Fin n → Galois K) → M) : Prop :=
    ∀ g h : Fin n → Galois K, (∀ i a, a ∈ S → g i a = h i a) → c g = c h

  have finite_controlled {n : ℕ} {M : Type} [Finite M] (S : Finset (AlgebraicClosure K)) :
      {c : (Fin n → Galois K) → M | controlled S c}.Finite := by
    let E := FiniteGaloisIntermediateField.adjoin K (S : Set (AlgebraicClosure K))
    let q : Galois K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
    have hq : Function.Surjective q := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
    choose r hr using hq
    let test := fun c : {c : (Fin n → Galois K) → M // controlled S c} =>
      fun g : Fin n → Gal(E/K) => c.val (r ∘ g)
    apply Set.finite_coe_iff.mp
    apply Finite.of_injective test
    intro a b h
    ext1
    funext g
    have he (i : Fin n) (x : (AlgebraicClosure K)) (hx : x ∈ S) :
        g i x = (r ∘ (q ∘ g)) i x := by
      let t : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K (S : Set (AlgebraicClosure K)) hx⟩
      have hi (σ : Galois K) : (q σ t : (AlgebraicClosure K)) = σ x :=
        AlgEquiv.restrictNormalHom_apply E.toIntermediateField σ t
      exact (hi _).symm.trans ((congrArg (fun e : Gal(E/K) => (e t : (AlgebraicClosure K))) (hr _).symm).trans (hi _))
    exact (a.property _ _ he).trans ((congrFun h (q ∘ g)).trans (b.property _ _ he).symm)

  let primitives {d m : ℕ} (R : Rule d m) (T : Finset (AlgebraicClosure K)) : Prop :=
    ∃ b : (Fin d → Galois K) → Fin m, controlled T b ∧ ∀ g, faces b g ∈ R g

  let witnessSupport {d m : ℕ} (R : Rule d m) : Finset (AlgebraicClosure K) := by
    classical
    exact if h : ∃ T, primitives R T then h.choose else ∅

  let enlarge (S : Finset (AlgebraicClosure K)) : Set (AlgebraicClosure K) :=
    ⋃ d : ℕ, ⋃ m : ℕ, ⋃ R : {R : Rule d m // controlled S R},
      (witnessSupport R.val : Set (AlgebraicClosure K))

  have enlarge_countable (S : Finset (AlgebraicClosure K)) : (enlarge S).Countable := by
    apply Set.countable_iUnion
    intro d
    apply Set.countable_iUnion
    intro m
    have : Finite {R : Rule d m // controlled S R} :=
      Set.finite_coe_iff.mpr (finite_controlled S)
    apply Set.countable_iUnion
    intro R
    exact (Finset.finite_toSet _).countable

  have primitive_on_enlargement {d m : ℕ} {R : Rule d m} {S : Finset (AlgebraicClosure K)}
      (hc : controlled S R) (h : ∃ T, primitives R T) :
      ∃ T : Finset (AlgebraicClosure K), ↑T ⊆ enlarge S ∧ primitives R T := by
    refine ⟨witnessSupport R, ?_, ?_⟩
    · exact Set.subset_iUnion_of_subset d (Set.subset_iUnion_of_subset m
        (Set.subset_iUnion (fun r : {R : Rule d m // controlled S R} =>
          (witnessSupport r.val : Set (AlgebraicClosure K))) ⟨R,hc⟩))
    · unfold witnessSupport
      rw [dif_pos h]
      exact h.choose_spec

  let codeRule {M : Type u} [AddCommGroup M] {d m : ℕ} (e : M ≃ Fin m)
      (ρ : Galois K →* Multiplicative (AddAut M)) (c : (Fin (d+1) → Galois K) → M) :
      Rule d m :=
    fun g => {v | (Multiplicative.toAdd (ρ (g 0))) (e.symm v.1) +
      (∑ i : Fin d, (-1 : ℤ)^(i.val+1) • e.symm (v.2.1 i)) +
      (-1 : ℤ)^(d+1) • e.symm v.2.2 = c g}
  refine ⟨enlarge,enlarge_countable,?_⟩
  intro M _ _ ρ n c S hρ hc hz
  let _ := Fintype.ofFinite M
  let e := Fintype.equivFin M
  let R := codeRule e ρ c
  have hr : controlled S R := by
    intro g h he
    unfold R codeRule
    rw [hc _ _ he, hρ _ _ (he 0)]
  have hρ' (x : M) : FiniteDependence K (n := 1)
      (fun g => (Multiplicative.toAdd (ρ (g 0))) x) :=
    ⟨S, fun g h he => congrArg (fun r => (Multiplicative.toAdd r) x) (hρ _ _ (he 0))⟩
  obtain ⟨b, ⟨T,hb⟩, he⟩ := hK M ρ hρ' n c ⟨S,hc⟩ hz
  have hp : primitives R T := by
    refine ⟨e ∘ b, (fun g h hgh => congrArg e (hb g h hgh)), ?_⟩
    intro g
    have hx := congrFun he g
    simpa only [R, codeRule, Set.mem_ofPred_eq, faces, Function.comp_apply,
      Equiv.symm_apply_apply, coboundary] using hx
  obtain ⟨T',hT',b',hb',he'⟩ := primitive_on_enlargement hr ⟨T,hp⟩
  exact ⟨T', e.symm ∘ b', hT', (fun g h hgh => congrArg e.symm (hb' g h hgh)), funext he'⟩

lemma finite_in_stage {α : Type*} (C : ℕ → Set α) (hc : Monotone C)
    (s : Finset α) (hs : ↑s ⊆ ⋃ n, C n) : ∃ n, ↑s ⊆ C n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs.1
    obtain ⟨m, hm⟩ := ih hs.2
    exact ⟨max n m, by
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hc (le_max_left _ _) hn, hm.trans (hc (le_max_right _ _))⟩⟩

open Polynomial

lemma closure_countable {A : Type*} (s : Set A) (hs : s.Countable)
    (op : Finset A → Set A) (hop : ∀ F, (op F).Countable) :
    ∃ T : Set A, T.Countable ∧ s ⊆ T ∧ ∀ F : Finset A, ↑F ⊆ T → op F ⊆ T := by
  classical
  let step := fun t : Set A => t ∪ ⋃ F : Finset t, op (F.image Subtype.val)
  have cs (t : Set A) (ht : t.Countable) : (step t).Countable := by
    have := ht.to_subtype
    exact ht.union (Set.countable_iUnion fun F => hop _)
  have ex (t : Set A) (F : Finset A) (h : ↑F ⊆ t) : op F ⊆ step t := by
    let f := fun i : F => (⟨i.val, h i.property⟩ : t)
    let J : Finset t := F.attach.image f
    have hJ : J.image Subtype.val = F := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact i.property
      · intro hx
        let i : F := ⟨x, hx⟩
        exact Finset.mem_image.mpr ⟨f i, Finset.mem_image.mpr ⟨i, F.mem_attach i, rfl⟩, rfl⟩
    exact Set.Subset.trans (by exact (congrArg op hJ).ge)
      (Set.Subset.trans (Set.subset_iUnion (fun J : Finset t => op (J.image Subtype.val)) J)
        Set.subset_union_right)
  let C : ℕ → Set A := fun n => step^[n] s
  have hsucc (n) : C (n+1) = step (C n) := Function.iterate_succ_apply' step n s
  have hmono : Monotone C := monotone_nat_of_le_succ fun n => by
    rw [hsucc]; exact Set.subset_union_left
  refine ⟨⋃ n, C n, Set.countable_iUnion ?_, Set.subset_iUnion C 0, ?_⟩
  · intro n
    induction n with
    | zero => exact hs
    | succ n ih => rw [hsucc]; exact cs _ ih
  · intro F hF
    obtain ⟨n, hn⟩ := finite_in_stage C hmono F hF
    exact Set.subset_iUnion_of_subset (n+1) (by rw [hsucc]; exact ex _ F hn)

lemma roots_small {A : Type*} [Field A] (s : Finset A) :
    {x : A | ∃ p : Polynomial A, (∀ n : ℕ, p.coeff n ∈ s) ∧ p ≠ 0 ∧ p.IsRoot x}.Countable := by
  classical
  let P := fun d : ℕ => {p : Polynomial A | (∀ n : ℕ, p.coeff n ∈ s) ∧ p.natDegree ≤ d}
  have hP (d : ℕ) : (P d).Finite := by
    let v := fun p : P d => fun i : Fin (d+1) => (⟨p.val.coeff i.val, p.property.1 _⟩ : s)
    apply Set.finite_coe_iff.mp
    apply Finite.of_injective v
    intro p q he
    apply Subtype.ext
    apply Polynomial.ext
    intro n
    by_cases hn : n ≤ d
    · exact congrArg Subtype.val (congrFun he ⟨n, Nat.lt_succ_of_le hn⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p.property.2 (lt_of_not_ge hn)),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt q.property.2 (lt_of_not_ge hn))]
  have hz (p : Polynomial A) : {x | x ∈ p.roots}.Countable :=
    ((p.roots.toFinset.finite_toSet).subset (fun _ hx => Multiset.mem_toFinset.mpr hx)).countable
  refine (Set.countable_iUnion (fun d => (hP d).countable.biUnion
    (fun p _ => hz p))).mono ?_
  rintro x ⟨p,hp,hne,hx⟩
  exact Set.mem_iUnion.mpr ⟨p.natDegree, Set.mem_iUnion.mpr
    ⟨p, Set.mem_iUnion.mpr ⟨⟨hp,le_rfl⟩, (mem_roots hne).mpr hx⟩⟩⟩

-- Close under field operations, algebraic roots and the coefficients of minimal
-- polynomials as well. This gives a stable image in the algebraic closure.
set_option maxHeartbeats 1000000 in
lemma build_subfield (hK : CohomologicalDimensionAtMostTwo K)
    (s : Set (AlgebraicClosure K)) (hs : s.Countable) :
    ∃ T : Subfield (AlgebraicClosure K), s ⊆ (T : Set (AlgebraicClosure K)) ∧ (T : Set (AlgebraicClosure K)).Countable ∧
      (∀ x ∈ T, ∀ n, algebraMap K (AlgebraicClosure K) ((minpoly K x).coeff n) ∈ T) ∧
      (∀ {x : AlgebraicClosure K} {p : Polynomial (AlgebraicClosure K)}, p ≠ 0 →
        (∀ n, p.coeff n ∈ T) → p.IsRoot x → x ∈ T) ∧
      ∀ {M : Type u} [AddCommGroup M] [Finite M]
      (ρ : Galois K →* Multiplicative (AddAut M))
      (n : ℕ) (c : (Fin (n+3) → Galois K) → M) (S : Finset (AlgebraicClosure K)),
      (∀ σ τ : Galois K, (∀ x ∈ S, σ x = τ x) → ρ σ = ρ τ) →
      (∀ g h : Fin (n+3) → Galois K, (∀ i a, a ∈ S → g i a = h i a) → c g = c h) →
      coboundary ρ c = 0 → ↑S ⊆ (T : Set (AlgebraicClosure K)) →
      ∃ (V : Finset (AlgebraicClosure K)) (b : (Fin (n+2) → Galois K) → M),
        ↑V ⊆ (T : Set (AlgebraicClosure K)) ∧
        (∀ g h : Fin (n+2) → Galois K, (∀ i a, a ∈ V → g i a = h i a) → b g = b h) ∧ coboundary ρ b = c := by
  classical
  obtain ⟨enlarge,enlarge_countable,hprim⟩ := supports hK
  let addData (s : Finset (AlgebraicClosure K)) : Set (AlgebraicClosure K) :=
    enlarge s ∪
    {x | ∃ p : Polynomial (AlgebraicClosure K), (∀ n : ℕ, p.coeff n ∈ s) ∧ p ≠ 0 ∧ p.IsRoot x} ∪
    Set.range (fun t : (↥s × ℕ) =>
      algebraMap K (AlgebraicClosure K) ((minpoly K t.1.val).coeff t.2)) ∪
    Set.range (fun t : (↥s × ↥s) => t.1.val + t.2.val) ∪
    Set.range (fun t : (↥s × ↥s) => t.1.val * t.2.val) ∪
    Set.range (fun t : ↥s => -t.val) ∪
    Set.range (fun t : ↥s => t.val⁻¹)

  have countable_data (s : Finset (AlgebraicClosure K)) : (addData s).Countable := by
    unfold addData
    repeat' first | apply Set.Countable.union | apply enlarge_countable | apply roots_small | apply Set.countable_range

  obtain ⟨W, hc, hle, he⟩ := closure_countable (insert 0 (insert 1 s))
    ((hs.insert _).insert _) addData countable_data
  have h0 : 0 ∈ W := hle (by simp)
  have h1 : 1 ∈ W := hle (by simp)
  let T : Subfield (AlgebraicClosure K) :=
    { carrier := W
      zero_mem' := h0
      one_mem' := h1
      add_mem' := by
        classical
        intro a b ha hb
        apply he {a,b} (by simp [Set.insert_subset_iff,ha,hb])
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(⟨a, by simp⟩,⟨b,by simp⟩),rfl⟩)))
      mul_mem' := by
        classical
        intro a b ha hb
        apply he {a,b} (by simp [Set.insert_subset_iff,ha,hb])
        exact Or.inl (Or.inl (Or.inr ⟨(⟨a, by simp⟩,⟨b,by simp⟩),rfl⟩))
      neg_mem' := by
        classical
        intro a ha
        apply he {a} (by simpa using ha)
        exact Or.inl (Or.inr ⟨⟨a, by simp⟩, rfl⟩)
      inv_mem' := by
        classical
        intro a ha
        apply he {a} (by simpa using ha)
        exact Or.inr ⟨⟨a, by simp⟩, rfl⟩ }
  refine ⟨T, fun x hx => hle (by simp [hx]), hc, ?_, ?_, ?_⟩
  · intro x hx n
    apply he {x} (by simpa using (show x ∈ W from hx))
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(⟨x,by simp⟩,n),rfl⟩))))
  · intro x p hne hc hx
    let s := insert (0 : (AlgebraicClosure K)) (p.support.image p.coeff)
    have hs : ↑s ⊆ W := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact h0
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact hc i
    apply he s hs
    have hp : ∀ n, p.coeff n ∈ s := by
      intro n
      by_cases he : p.coeff n = 0
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr
          (Finset.mem_image.mpr ⟨n, Polynomial.mem_support_iff.mpr he, rfl⟩))
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p,hp,hne,hx⟩)))))

  · intro M _ _ ρ n c S hρ hc hz hS
    obtain ⟨V,b,hV,hb,hb'⟩ := hprim ρ n c S hρ hc hz
    exact ⟨V,b,fun x hx => he S hS (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (hV hx))))))),hb,hb'⟩

section fieldlift

variable {k : Type} [Field k] [Algebra k K]
    {T : Set (AlgebraicClosure K)}
    (h : ∀ x ∈ T, ∀ n, algebraMap K (AlgebraicClosure K) ((minpoly K x).coeff n) ∈ T)
    (hr : ∀ {x : AlgebraicClosure K} {p : Polynomial (AlgebraicClosure K)}, p ≠ 0 →
        (∀ n, p.coeff n ∈ T) → p.IsRoot x → x ∈ T) (he : ∀ y : K, y ∈ Set.range (algebraMap k K) ↔ algebraMap K (AlgebraicClosure K) y ∈ T)

include h he

omit [PerfectField K] in
lemma coeff_descent {x : (AlgebraicClosure K)} (hx : x ∈ T) :
    ∃ p : Polynomial k, p.map (algebraMap k K) = minpoly K x := by
  classical
  suffices hh : minpoly K x ∈ Polynomial.lifts (algebraMap k K) from hh
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro n
  apply (he _).mpr
  exact h x hx n

omit [PerfectField K] in
include hr in
lemma small_image (j : AlgebraicClosure k →ₐ[k] (AlgebraicClosure K)) : Set.range j = T := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    let p := minpoly k a
    apply hr (p := p.map (algebraMap k (AlgebraicClosure K)))
    · exact Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
    · intro n
      rw [coeff_map, IsScalarTower.algebraMap_eq k K (AlgebraicClosure K)]
      exact (he _).mp ⟨_,rfl⟩
    · rw [IsRoot.def, eval_map_algebraMap, aeval_algHom_apply]
      simp [p]
  · intro hx
    obtain ⟨p,hp⟩ := coeff_descent h he hx
    let q := p.map (algebraMap k (AlgebraicClosure k))
    have hn : p ≠ 0 := by
      intro hz
      apply minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := K) x)
      rw [← hp, hz, Polynomial.map_zero]
    apply (IsAlgClosed.splits q).mem_range_of_isRoot (Polynomial.map_ne_zero hn) (i := j.toRingHom)
    unfold q
    rw [IsRoot.def, Polynomial.map_map, show j.toRingHom.comp (algebraMap k (AlgebraicClosure k)) = algebraMap k (AlgebraicClosure K) from j.comp_algebraMap, eval_map_algebraMap,
      ← aeval_map_algebraMap K, hp, minpoly.aeval]

include hr in
lemma small_perfect (j : AlgebraicClosure k →ₐ[k] (AlgebraicClosure K)) : PerfectField k := by
  rw [perfectField_iff_isSeparable_algebraicClosure k (AlgebraicClosure k)]
  constructor
  intro a
  obtain ⟨p,hp⟩ := coeff_descent h he (show j a ∈ T by rw [← small_image h hr he j]; exact ⟨a,rfl⟩)
  have hs : p.Separable := (separable_map (algebraMap k K)).mp (by
    rw [hp]
    exact PerfectField.separable_of_irreducible
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)))
  apply hs.of_dvd
  apply minpoly.dvd
  apply (show Function.Injective (fun v => j v) from j.injective)
  change j (aeval a p) = j 0
  rw [← aeval_algHom_apply j, ← aeval_map_algebraMap K, hp, minpoly.aeval, map_zero]

end fieldlift

-- The restriction on absolute Galois groups is onto by closedness of its image
-- and equality of fixed fields.
section restrictions
variable {k : Type} [Field k] [Algebra k K]

omit [PerfectField K] in
lemma continuous_gal (j : AlgebraicClosure k →ₐ[k] (AlgebraicClosure K))
    (π : Galois K →* Galois k)
    (hπ : ∀ σ x, j (π σ x) = σ (j x)) : Continuous π := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, Filter.tendsto_def]
  intro s hs
  obtain ⟨E,hE,he⟩ := (krullTopology_mem_nhds_one_iff k (AlgebraicClosure k) s).mp hs
  let b := Module.finBasis k E
  let F := IntermediateField.adjoin K (Set.range (fun i => j (b i)))
  have : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    (fun t _ => Algebra.IsIntegral.isIntegral t)
  apply (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) _).mpr
  refine ⟨F, inferInstance, ?_⟩
  intro σ hσ
  apply he
  apply (IntermediateField.mem_fixingSubgroup_iff E (π σ)).mpr
  have eq : ((π σ).toAlgHom.comp E.val).toLinearMap = E.val.toLinearMap := by
    apply b.ext
    intro i
    change π σ (b i) = (b i : AlgebraicClosure k)
    apply j.injective
    change j (π σ (b i)) = j (b i)
    rw [hπ]
    exact (F.mem_fixingSubgroup_iff σ).mp hσ _
      (IntermediateField.subset_adjoin K _ (Set.mem_range_self i))
  intro x hx
  exact LinearMap.congr_fun eq (⟨x,hx⟩ : E)

lemma restriction_onto [PerfectField k] (j : AlgebraicClosure k →ₐ[k] (AlgebraicClosure K))
    (he : ∀ y : K, y ∈ Set.range (algebraMap k K) ↔ algebraMap K (AlgebraicClosure K) y ∈ Set.range j) :
    ∃ π : Galois K →* Galois k, Function.Surjective π ∧ ∀ σ x, j (π σ x) = σ (j x) := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := j.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq (fun r => (j.commutes r).symm)
  let π : Galois K →* Galois k :=
    (AlgEquiv.restrictNormalHom (AlgebraicClosure k)).comp (AlgEquiv.restrictScalarsHom k)
  have hπ (σ : Galois K) (x : AlgebraicClosure k) : j (π σ x) = σ (j x) :=
    (σ.restrictScalars k).restrictNormal_commutes (AlgebraicClosure k) x
  refine ⟨π, ?_, hπ⟩
  let H : ClosedSubgroup (Galois k) :=
    ⟨π.range, (isCompact_range (continuous_gal j π hπ)).isClosed⟩
  have hfix : IntermediateField.fixedField π.range = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    have hj : j x ∈ Set.range (algebraMap K (AlgebraicClosure K)) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro σ
      rw [← hπ, (IntermediateField.mem_fixedField_iff π.range x).mp hx _ ⟨σ, rfl⟩]
    obtain ⟨y,hy⟩ := hj
    obtain ⟨z,rfl⟩ := (he y).mpr ⟨x,hy.symm⟩
    apply IntermediateField.mem_bot.mpr
    refine ⟨z,j.injective ?_⟩
    change j (algebraMap k (AlgebraicClosure k) z) = j x
    rw [j.commutes, IsScalarTower.algebraMap_eq k K (AlgebraicClosure K)]
    exact hy
  apply MonoidHom.range_eq_top.mp
  have h : (IntermediateField.fixedField π.range).fixingSubgroup = π.range :=
    InfiniteGalois.fixingSubgroup_fixedField H
  rw [hfix, IntermediateField.fixingSubgroup_bot] at h
  exact h.symm

end restrictions

-- Inflate the finite module and cocycle. The support construction lets the primitive
-- descend, because it only depends on elements of the smaller algebraic closure.
section project
variable {k : Type} [Field k] (π : Galois K →* Galois k)

set_option maxHeartbeats 1500000 in
omit [PerfectField K] in
lemma small_cd (hp : Function.Surjective π)
    (j : AlgebraicClosure k → AlgebraicClosure K) (hj : Function.Injective j)
    (hπ : ∀ σ x, j (π σ x) = σ (j x))
    (h : ∀ {M : Type u} [AddCommGroup M] [Finite M]
      (ρ : Galois K →* Multiplicative (AddAut M))
      (n : ℕ) (c : (Fin (n+3) → Galois K) → M) (S : Finset (AlgebraicClosure K)),
      (∀ σ τ : Galois K, (∀ x ∈ S, σ x = τ x) → ρ σ = ρ τ) →
      (∀ g h : Fin (n+3) → Galois K, (∀ i a, a ∈ S → g i a = h i a) → c g = c h) →
      coboundary ρ c = 0 → ↑S ⊆ Set.range j →
      ∃ (V : Finset (AlgebraicClosure K)) (b : (Fin (n+2) → Galois K) → M),
        ↑V ⊆ Set.range j ∧
        (∀ g h : Fin (n+2) → Galois K, (∀ i a, a ∈ V → g i a = h i a) → b g = b h) ∧ coboundary ρ b = c) :
    CohomologicalDimensionAtMostTwo k := by
  intro M _ _ ρ hρ n c hc hz
  let N := ULift.{u} M
  let e : M ≃+ N := AddEquiv.ulift.symm
  let controlled {n : ℕ} {M : Type u} (S : Finset (AlgebraicClosure K))
      (c : (Fin n → Galois K) → M) : Prop :=
    ∀ g h : Fin n → Galois K, (∀ i a, a ∈ S → g i a = h i a) → c g = c h

  let liftAction : Galois K →* Multiplicative (AddAut N) :=
    { toFun σ := Multiplicative.ofAdd
        ((e.symm.trans (Multiplicative.toAdd (ρ (π σ)))).trans e)
      map_one' := by
        rw [map_one, map_one]
        apply Multiplicative.toAdd.injective
        ext1 x
        exact e.apply_symm_apply x
      map_mul' σ τ := by
        rw [map_mul, map_mul]
        apply Multiplicative.toAdd.injective
        ext1 x
        change e ((Multiplicative.toAdd (ρ (π σ))) ((Multiplicative.toAdd (ρ (π τ))) (e.symm x))) =
          e ((Multiplicative.toAdd (ρ (π σ))) (e.symm (e _)))
        rw [e.symm_apply_apply]
        rfl }

  let inflate {d : ℕ} (c : (Fin d → Galois k) → M) (g : Fin d → Galois K) : N :=
    e (c (π ∘ g))

  have coboundary_inflate {d : ℕ} (c : (Fin d → Galois k) → M) :
      coboundary (liftAction) (inflate c) = inflate (coboundary ρ c) := by
    funext g
    have hm (i : Fin d) : π ∘ mergeArguments g i = mergeArguments (π ∘ g) i := by
      funext j
      simp only [Function.comp_apply, mergeArguments, apply_ite π, map_mul]
    simp only [coboundary, inflate, map_add, map_sum, map_zsmul, hm, Function.comp_assoc]
    have hd (x : M) : Multiplicative.toAdd (liftAction (g 0)) (e x) =
        e (Multiplicative.toAdd (ρ (π (g 0))) x) := by
      change e (Multiplicative.toAdd (ρ (π (g 0))) (e.symm (e x))) = _
      rw [e.symm_apply_apply]
    rw [hd]
    rfl

  have inflate_inj {d : ℕ} :
      Function.Injective (inflate (d := d)) := by
    obtain ⟨r,hr⟩ := hp.hasRightInverse
    intro c c' h
    funext g
    have he : π ∘ (r ∘ g) = g := funext fun i => hr _
    have ht := e.injective (congrFun h (r ∘ g))
    simpa [he] using ht

  have descend_primitive {d : ℕ}
      {T : Finset (AlgebraicClosure K)} (ht : ↑T ⊆ Set.range j)
      {b : (Fin d → Galois K) → N} (hb : controlled T b) :
      ∃ a : (Fin d → Galois k) → M, FiniteDependence k a ∧ inflate a = b := by
    classical
    obtain ⟨r,hr⟩ := hp.hasRightInverse
    let a := fun g : Fin d → Galois k => e.symm (b (r ∘ g))
    have hT := T.finite_toSet.preimage hj.injOn
    refine ⟨a, ⟨hT.toFinset, ?_⟩, ?_⟩
    · intro g g' h
      apply congrArg e.symm
      apply hb
      intro i x hx
      obtain ⟨v,rfl⟩ := ht hx
      have hv : v ∈ hT.toFinset := hT.mem_toFinset.mpr hx
      simp only [Function.comp_apply, ← hπ, hr (g i), hr (g' i), h i v hv]
    · funext g
      simp only [inflate, a, e.apply_symm_apply]
      apply hb
      intro i x hx
      obtain ⟨v,rfl⟩ := ht hx
      simp only [Function.comp_apply, ← hπ, hr (π (g i))]

  have union_control {d : ℕ} {c : (Fin d → Galois k) → M} (hc : FiniteDependence k c) :
      ∃ S : Finset (AlgebraicClosure K), ↑S ⊆ Set.range j ∧
        (∀ σ τ : Galois K, (∀ x ∈ S, σ x = τ x) → liftAction σ = liftAction τ) ∧
        controlled S (inflate c) := by
    classical
    let _ := Fintype.ofFinite M
    choose V hV using hρ
    obtain ⟨W,hW⟩ := hc
    let s := W ∪ Finset.univ.biUnion V
    let S := s.image j
    have ht (σ τ : Galois K) (he : ∀ x ∈ S, σ x = τ x) (t : AlgebraicClosure k)
        (h : t ∈ s) : π σ t = π τ t :=
      hj ((hπ σ t).trans ((he _ (Finset.mem_image_of_mem j h)).trans (hπ τ t).symm))
    refine ⟨S, fun _ hx => ?_, ?_, ?_⟩
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨x,rfl⟩
    · intro σ τ he
      have hh : ρ (π σ) = ρ (π τ) := by
        apply Multiplicative.toAdd.injective
        ext m
        exact hV m (fun _ => π σ) (fun _ => π τ) (fun _ t hh =>
          ht σ τ he t (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨m,Finset.mem_univ _,hh⟩))))
      simp only [liftAction, MonoidHom.coe_mk, OneHom.coe_mk, hh]
    · intro g g' he
      exact congrArg e (hW (π ∘ g) (π ∘ g') (fun i t h =>
        ht (g i) (g' i) (he i) t (Finset.mem_union.mpr (Or.inl h))))
  obtain ⟨S,hS,hR,hc'⟩ := union_control hc
  have hz' : coboundary liftAction (inflate c) = 0 := by
    rw [coboundary_inflate, hz]
    funext g
    exact map_zero e
  obtain ⟨T,b,hs,hb,he⟩ := h _ n _ S hR hc' hz' hS
  obtain ⟨a,ha,eq⟩ := descend_primitive hs hb
  refine ⟨a, ha, inflate_inj ?_⟩
  rw [← coboundary_inflate, eq, he]

end project

omit [PerfectField K] in
lemma emb_small (k : Type) [Field k] [Algebra k K] :
    Nonempty (AlgebraicClosure k →ₐ[k] AlgebraicClosure K) := ⟨IsAlgClosed.lift⟩

lemma countable_field (hK : CohomologicalDimensionAtMostTwo K)
    (s : Set K) (hs : s.Countable) (t : Set (AlgebraicClosure K)) (ht : t.Countable) :
    ∃ (k : Type) (_ : Field k) (_ : PerfectField k) (i : k →+* K)
      (j : AlgebraicClosure k →+* (AlgebraicClosure K)) (π : Galois K →* Galois k),
      Countable k ∧ CohomologicalDimensionAtMostTwo k ∧ s ⊆ Set.range i ∧ t ⊆ Set.range j ∧
      (∀ x, j (algebraMap k (AlgebraicClosure k) x) = algebraMap K (AlgebraicClosure K) (i x)) ∧
      Function.Surjective π ∧ ∀ σ x, j (π σ x) = σ (j x) := by
  obtain ⟨W,hT,hc',h,hr,hsup⟩ := build_subfield hK _ ((hs.image (algebraMap K (AlgebraicClosure K))).union ht)
  let T := (W : Set (AlgebraicClosure K))
  let base := W.comap (algebraMap K (AlgebraicClosure K))
  have hc : Countable base := (hc'.preimage (algebraMap K (AlgebraicClosure K)).injective).to_subtype
  let _ : Small.{0} base := Countable.toSmall _
  let k := Shrink.{0} base
  let e : k ≃ base := (equivShrink _).symm
  let _ : Field k := e.field
  let i : k →+* K := base.subtype.comp e.ringEquiv.toRingHom
  let _ : Algebra k K := i.toAlgebra
  have he (y : K) : y ∈ Set.range (algebraMap k K) ↔ algebraMap K (AlgebraicClosure K) y ∈ T := by
    constructor
    · rintro ⟨x,rfl⟩
      exact (e x).property
    · intro hy
      exact ⟨e.symm ⟨y,hy⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  let j : AlgebraicClosure k →ₐ[k] (AlgebraicClosure K) := Classical.choice (emb_small (K := K) k)
  have hj := small_image (T := T) h hr he j
  have hk := small_perfect (T := T) h hr he j
  obtain ⟨π,hp,hπ⟩ := restriction_onto j (by rw [hj]; exact he)
  have hcd := small_cd π hp j j.injective hπ (by rw [hj]; exact hsup)
  refine ⟨k, inferInstance, hk, i, j.toRingHom, π, e.injective.countable, hcd,
    fun x hx => (he x).mpr (hT (Or.inl ⟨x,hx,rfl⟩)), ?_, ?_, hp, hπ⟩
  · exact (show t ⊆ T from fun x hx => hT (Or.inr hx)).trans hj.ge
  · intro x
    exact j.commutes x

end transfer

-- A finite type algebra has a countable basis. Retaining the structure constants
-- of the ring and of all three Hopf operations lets us transport the algebra to Type.
section models
open Module
open scoped TensorProduct
variable {A : Type u} [CommRing A] [Algebra K A]

lemma affine_basis (K A : Type u) [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ I : Type, Countable I ∧ Nonempty (Basis I K A) := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K A)
  let b := MvPolynomial.basisMonomials (↥n) K
  let S := f.toLinearMap '' Set.range b
  have hS : S.Countable := (Set.countable_range b).image _
  have hspan : Submodule.span K S = ⊤ := by
    rw [← Submodule.map_span, b.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hf
  obtain ⟨s,hs,hb,hl⟩ := exists_linearIndependent K S
  have : Countable s := (hS.mono hs).to_subtype
  let _ : Small.{0} s := Countable.toSmall _
  let e := equivShrink.{0} s
  let v := Basis.mk hl (by rw [Subtype.range_coe,hb,hspan])
  exact ⟨Shrink.{0} s, e.surjective.countable, ⟨v.reindex e⟩⟩

variable {I : Type} [Countable I] (b : Basis I K A)

lemma coords (S : Set A) (hs : S.Countable) :
    ∃ W : Set K, W.Countable ∧ ∀ x ∈ S, ∀ i, b.repr x i ∈ W := by
  have := hs.to_subtype
  exact ⟨_, Set.countable_range (fun t : ↥S × I => b.repr t.1.val t.2),
    fun x hx i => ⟨(⟨x,hx⟩,i),rfl⟩⟩

variable {k : Type} [Field k] [Algebra k K] [Algebra k A] [IsScalarTower k K A]

omit [Countable I] in
lemma span_iff_coeff (x : A) (hx : ∀ i, b.repr x i ∈ Set.range (algebraMap k K)) :
    x ∈ Submodule.span k (Set.range b) := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨c,hc⟩ := hx i
  rw [← hc, algebraMap_smul]
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self _))

omit [Countable I] [Algebra k K] [IsScalarTower k K A] in
lemma product_span
    (hm : ∀ i j, b i * b j ∈ Submodule.span k (Set.range b))
    (x y : A) (hx : x ∈ Submodule.span k (Set.range b))
    (hy : y ∈ Submodule.span k (Set.range b)) : x * y ∈ Submodule.span k (Set.range b) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy => obtain ⟨i,rfl⟩ := hx; obtain ⟨j,rfl⟩ := hy; exact hm i j
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul_left r _ _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r a
  | smul_right r _ _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ r a

omit [Countable I] in
lemma ring_form
    (h₁ : (1:A) ∈ Submodule.span k (Set.range b))
    (hm : ∀ i j, b i * b j ∈ Submodule.span k (Set.range b)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (v : Basis I k B)
      (f : B →ₐ[k] A), ∀ i, f (v i) = b i := by
  let S := (Submodule.span k (Set.range b)).toSubalgebra h₁ (product_span b hm)
  let w : Basis I k S := Basis.span (b.linearIndependent.restrict_scalars' k)
  let _ : Small.{0} S := Small.mk' w.repr.toEquiv
  let B := Shrink.{0} S
  let e : B ≃ S := (equivShrink _).symm
  let _ : CommRing B := e.commRing
  let _ : Algebra k B := e.algebra k
  let ϕ : B ≃ₐ[k] S := e.algEquiv k
  refine ⟨B, inferInstance, inferInstance, w.map ϕ.symm.toLinearEquiv,
    S.val.comp ϕ.toAlgHom, fun i => ?_⟩
  rw [Basis.map_apply]
  change (ϕ (ϕ.symm (w i))).val = _
  rw [ϕ.apply_symm_apply]
  exact Basis.coe_span_apply _ _

variable {B : Type} [CommRing B] [Algebra k B]

open Algebra.TensorProduct in
omit [Countable I] in
lemma form_iso (v : Basis I k B) (f : B →ₐ[k] A) (h : ∀ i, f (v i) = b i) :
    ∃ e : K ⊗[k] B ≃ₐ[K] A, ∀ x, e (1 ⊗ₜ[k] x) = f x := by
  let g : K ⊗[k] B →ₐ[K] A :=
    Algebra.TensorProduct.lift (Algebra.ofId K A) f (fun _ _ => Commute.all _ _)
  have hg (x : B) : g (1 ⊗ₜ[k] x) = f x := by simp [g]
  have he : g.toLinearMap = ((v.baseChange K).equiv b (Equiv.refl _)).toLinearMap := by
    apply (v.baseChange K).ext
    intro i
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, AlgHom.toLinearMap_apply,
      Basis.baseChange_apply, hg, h]
    rfl
  have hb : Function.Bijective g := by
    change Function.Bijective g.toLinearMap
    rw [he]
    exact LinearEquiv.bijective _
  exact ⟨AlgEquiv.ofBijective g hb, hg⟩

variable {C : Type u} [CommRing C] [Algebra K C] [Algebra k C] [IsScalarTower k K C]

omit [Countable I] [Algebra k K] [Algebra K C] [IsScalarTower k K C] in
lemma takes_span (w : Basis I k B) (s : Subalgebra k C) (f : B →ₐ[k] C)
    (hw : ∀ i, f (w i) ∈ s) (x : B) : f x ∈ s := by
  have h : Submodule.span k (Set.range w) ≤ s.toSubmodule.comap f.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hw i)
  exact h (show x ∈ Submodule.span k (Set.range w) by rw [w.span_eq]; trivial)

omit [Countable I] in
lemma takes_coeff (s : Subalgebra k C) (f : A →ₐ[K] C) (hw : ∀ i, f (b i) ∈ s)
    {x : A} (hx : ∀ i, b.repr x i ∈ Set.range (algebraMap k K)) :
    f x ∈ s := by
  have h : Submodule.span k (Set.range b) ≤ s.toSubmodule.comap (f.restrictScalars k).toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hw i)
  exact h (span_iff_coeff b _ hx)

open Algebra.TensorProduct in
omit [Countable I] in
lemma takes_tensor (s : Subalgebra k C) (f g : A →ₐ[K] C)
    (hf : ∀ i, f (b i) ∈ s) (hg : ∀ i, g (b i) ∈ s) {x : A ⊗[K] A}
    (hx : ∀ i, (b.tensorProduct b).repr x i ∈ Set.range (algebraMap k K)) :
    Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) x ∈ s := by
  apply takes_coeff (b.tensorProduct b) s _ _ hx
  rintro ⟨i,j⟩
  rw [Basis.tensorProduct_apply, Algebra.TensorProduct.lift_tmul]
  exact s.mul_mem (hf i) (hg j)

omit [Countable I] in
lemma extend_point (w : Basis I k B) (l : B →ₐ[k] A) (hl : ∀ i, l (w i) = b i)
    (f : B →ₐ[k] C) : ∃! g : A →ₐ[K] C, ∀ i, g (b i) = f (w i) := by
  obtain ⟨e,he⟩ := form_iso b w l hl
  let g : A →ₐ[K] C := (Algebra.TensorProduct.lift (Algebra.ofId K C) f
    (fun _ _ => Commute.all _ _)).comp e.symm.toAlgHom
  have hg (i : I) : g (b i) = f (w i) := by
    rw [← hl, ← he]
    simp [g]
  refine ⟨g,hg,fun u hu => ?_⟩
  have hh : u.toLinearMap = g.toLinearMap :=
    b.ext (fun i => (hu i).trans (hg i).symm)
  exact AlgHom.ext (fun x => DFunLike.congr_fun hh x)

omit [Countable I] in
lemma restrict_point {D : Type} [CommRing D] [Algebra k D]
    (w : Basis I k B) (l : B →ₐ[k] A) (hl : ∀ i, l (w i) = b i)
    (j : D →ₐ[k] C) (hj : Function.Injective j) (g : A →ₐ[K] C)
    (hg : ∀ i, g (b i) ∈ j.range) : ∃! f : B →ₐ[k] D, ∀ i, g (b i) = j (f (w i)) := by
  let r := (g.restrictScalars k).comp l
  have hr (i) : r (w i) ∈ j.range := by
    change g (l (w i)) ∈ _
    rw [hl]
    exact hg i
  let q := r.codRestrict j.range (takes_span w _ _ hr)
  let e := AlgEquiv.ofInjective j hj
  let f := e.symm.toAlgHom.comp q
  have hf (i) : g (b i) = j (f (w i)) := by
    rw [← hl]
    exact congrArg Subtype.val (e.apply_symm_apply (q (w i))).symm
  refine ⟨f,hf,fun x hx => ?_⟩
  have h : x.toLinearMap = f.toLinearMap :=
    w.ext (fun i => hj ((hx i).symm.trans (hf i)))
  exact AlgHom.ext (fun a => DFunLike.congr_fun h a)

lemma coeff_seed (Δ : A →ₐ[K] A ⊗[K] A) (S : A →ₐ[K] A) (ε : A →ₐ[K] K) :
    ∃ s : Set K, s.Countable ∧
      (∀ i, b.repr 1 i ∈ s) ∧ (∀ i j a, b.repr (b i * b j) a ∈ s) ∧
      (∀ i a, (b.tensorProduct b).repr (Δ (b i)) a ∈ s) ∧
      (∀ i a, b.repr (S (b i)) a ∈ s) ∧ (∀ i, ε (b i) ∈ s) := by
  let f : I × I → A := fun p => b p.1 * b p.2
  obtain ⟨t,ht,ht'⟩ := coords b (insert 1 (Set.range f ∪ Set.range (S ∘ b)))
    (((Set.countable_range f).union (Set.countable_range _)).insert _)
  obtain ⟨d,hd,hd'⟩ := coords (b.tensorProduct b) _ (Set.countable_range (Δ ∘ b))
  refine ⟨t ∪ d ∪ Set.range (ε ∘ b), (ht.union hd).union (Set.countable_range _),
    fun i => Or.inl (Or.inl (ht' _ (Set.mem_insert _ _) i)),
    fun i j a => Or.inl (Or.inl (ht' _ (Or.inr (Or.inl ⟨(i,j),rfl⟩)) a)),
    fun i a => Or.inl (Or.inr (hd' _ ⟨i,rfl⟩ a)),
    fun i a => Or.inl (Or.inl (ht' _ (Or.inr (Or.inr ⟨i,rfl⟩)) a)), fun i => Or.inr ⟨i,rfl⟩⟩

end models

-- Compare tensor products on the chosen bases, including the triple tensor
-- product needed for coassociativity.
section scalar
open Module
open scoped TensorProduct
open Algebra.TensorProduct
variable {k : Type} [Field k] [Algebra k K]
  {A C : Type u} [CommRing A] [CommRing C] [Algebra K A] [Algebra K C]
  [Algebra k A] [IsScalarTower k K A] [Algebra k C] [IsScalarTower k K C]
  {B D : Type} [CommRing B] [CommRing D] [Algebra k B] [Algebra k D]
  {I J : Type}

lemma form_inj (b : Basis I K A) (w : Basis I k B) (l : B →ₐ[k] A)
    (hl : ∀ i, l (w i) = b i) : Function.Injective l := by
  obtain ⟨e,he⟩ := form_iso b w l hl
  intro x y h
  rw [← he, ← he] at h
  exact includeRight_injective (B := B) (algebraMap k K).injective (e.injective h)

lemma tensor_inc (l : B →ₐ[k] A) (m : D →ₐ[k] C) :
    ∃ t : B ⊗[k] D →ₐ[k] A ⊗[K] C, ∀ x y, t (x ⊗ₜ[k] y) = l x ⊗ₜ[K] m y := by
  let f : A →ₐ[K] A ⊗[K] C := includeLeft
  let g : C →ₐ[K] A ⊗[K] C := includeRight
  refine ⟨Algebra.TensorProduct.lift ((f.restrictScalars k).comp l)
    ((g.restrictScalars k).comp m) (fun _ _ => Commute.all _ _), fun x y => ?_⟩
  rw [lift_tmul]
  change (l x ⊗ₜ[K] (1:C)) * ((1:A) ⊗ₜ[K] m y) = _
  rw [tmul_mul_tmul, mul_one, one_mul]

omit [IsScalarTower k K C] in
lemma form_inc (b : Basis I K A) (w : Basis I k B) (c : Basis J K C) (v : Basis J k D)
    (l : B →ₐ[k] A) (m : D →ₐ[k] C) (t : B ⊗[k] D →ₐ[k] A ⊗[K] C)
    (hl : ∀ i, l (w i) = b i) (hm : ∀ i, m (v i) = c i)
    (ht : ∀ x y, t (x ⊗ₜ[k] y) = l x ⊗ₜ[K] m y) :
    ∀ i, t ((w.tensorProduct v) i) = (b.tensorProduct c) i := by
  rintro ⟨i,j⟩
  rw [Basis.tensorProduct_apply, Basis.tensorProduct_apply, ht, hl, hm]

end scalar

section transfer_hopf
open Module
open scoped TensorProduct
open Algebra.TensorProduct
open Bialgebra CoalgebraStruct
variable {k : Type} [Field k] [Algebra k K]
  {A : Type u} [CommRing A] [HopfAlgebra K A] [Algebra k A] [IsScalarTower k K A]
  {B : Type} [CommRing B] [Algebra k B]
  {I : Type}
  (b : Basis I K A) (w : Basis I k B) (l : B →ₐ[k] A)
  (t : B ⊗[k] B →ₐ[k] A ⊗[K] A)
  (hl : ∀ i, l (w i) = b i) (ht : ∀ x y, t (x ⊗ₜ[k] y) = l x ⊗ₜ[K] l y)
  (d : B →ₐ[k] B ⊗[k] B) (e : B →ₐ[k] k) (s : B →ₐ[k] B)
  (hd : ∀ x, t (d x) = comul (R := K) (l x))
  (he : ∀ x, algebraMap k K (e x) = counit (R := K) (l x))
  (hs : ∀ x, l (s x) = HopfAlgebraStruct.antipode K (l x))

include b w hl ht hd in
lemma small_assoc :
    (Algebra.TensorProduct.assoc k k k B B B).toAlgHom.comp
        ((Algebra.TensorProduct.map d (AlgHom.id k B)).comp d) =
      (Algebra.TensorProduct.map (AlgHom.id k B) d).comp d := by
  obtain ⟨u,hu⟩ := tensor_inc (K := K) l t
  have hi := form_inj _ _ u (form_inc b w (b.tensorProduct b) (w.tensorProduct w)
    l t u hl (form_inc b w b w l l t hl hl ht) hu)
  let a := Algebra.TensorProduct.assoc k k k B B B
  let a' := TensorProduct.assoc K A A A
  have hp (v : B ⊗[k] B) (x : B) :
      u (a (v ⊗ₜ[k] x)) = a' ((t v) ⊗ₜ[K] l x) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => simp [a,a',hu,ht]
    | add v w hv hw => simp only [map_add, TensorProduct.add_tmul, hv, hw]
  have h₁ (v : B ⊗[k] B) :
      u (a ((Algebra.TensorProduct.map d (AlgHom.id k B)) v)) =
        a' ((LinearMap.rTensor A comul) (t v)) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [map_tmul, AlgHom.id_apply, hp, hd, ht, LinearMap.rTensor_tmul]
    | add v w hv hw => simp only [map_add, hv, hw]
  have h₂ (v : B ⊗[k] B) :
      u ((Algebra.TensorProduct.map (AlgHom.id k B) d) v) =
        (LinearMap.lTensor A comul) (t v) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [map_tmul, AlgHom.id_apply, hu, hd, ht, LinearMap.lTensor_tmul]
    | add v w hv hw => simp only [map_add, hv, hw]
  apply AlgHom.ext
  intro x
  apply hi
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.comp_apply]
  rw [h₁, h₂, hd]
  exact Coalgebra.coassoc_apply _

include b w hl ht hd he in
lemma small_counit :
    (Algebra.TensorProduct.map e (AlgHom.id k B)).comp d = (Algebra.TensorProduct.lid k B).symm.toAlgHom ∧
    (Algebra.TensorProduct.map (AlgHom.id k B) e).comp d = (Algebra.TensorProduct.rid k k B).symm.toAlgHom := by
  have hi := form_inj b w l hl
  have h₁ (v : B ⊗[k] B) :
      l (Algebra.TensorProduct.lid k B ((Algebra.TensorProduct.map e (AlgHom.id k B)) v)) =
        TensorProduct.lid K A ((LinearMap.rTensor A counit) (t v)) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [ht, ← he, algebraMap_smul]
    | add v w hv hw => simp only [map_add, hv, hw]
  have h₂ (v : B ⊗[k] B) :
      l (Algebra.TensorProduct.rid k k B ((Algebra.TensorProduct.map (AlgHom.id k B) e) v)) =
        TensorProduct.rid K A ((LinearMap.lTensor A counit) (t v)) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [ht, ← he, algebraMap_smul]
    | add v w hv hw => simp only [map_add, hv, hw]
  constructor
  · apply AlgHom.ext
    intro x
    apply (Algebra.TensorProduct.lid k B).injective
    apply hi
    rw [AlgHom.comp_apply, h₁, hd, Coalgebra.rTensor_counit_comul]
    simp
  · apply AlgHom.ext
    intro x
    apply (Algebra.TensorProduct.rid k k B).injective
    apply hi
    rw [AlgHom.comp_apply, h₂, hd, Coalgebra.lTensor_counit_comul]
    simp

include b w hl ht hd he hs in
lemma small_inv :
    (Algebra.TensorProduct.lift s (AlgHom.id k B) (fun _ _ => Commute.all _ _)).comp d =
      (Algebra.ofId k B).comp e ∧
    (Algebra.TensorProduct.lift (AlgHom.id k B) s (fun _ _ => Commute.all _ _)).comp d =
      (Algebra.ofId k B).comp e := by
  have hi := form_inj b w l hl
  have h₁ (v : B ⊗[k] B) :
      l (Algebra.TensorProduct.lift s (AlgHom.id k B) (fun _ _ => Commute.all _ _) v) =
        LinearMap.mul' K A ((LinearMap.rTensor A (HopfAlgebraStruct.antipode K)) (t v)) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [ht, hs]
    | add v w hv hw => simp only [map_add, hv, hw]
  have h₂ (v : B ⊗[k] B) :
      l (Algebra.TensorProduct.lift (AlgHom.id k B) s (fun _ _ => Commute.all _ _) v) =
        LinearMap.mul' K A ((LinearMap.lTensor A (HopfAlgebraStruct.antipode K)) (t v)) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [ht, hs]
    | add v w hv hw => simp only [map_add, hv, hw]
  have h₃ (x : B) : algebraMap K A (counit (R := K) (l x)) = l (algebraMap k B (e x)) := by
    rw [← he, AlgHom.commutes, IsScalarTower.algebraMap_apply k K A]
  constructor
  · apply AlgHom.ext
    intro x
    apply hi
    rw [AlgHom.comp_apply, h₁, hd, HopfAlgebra.mul_antipode_rTensor_comul_apply]
    exact h₃ x
  · apply AlgHom.ext
    intro x
    apply hi
    rw [AlgHom.comp_apply, h₂, hd, HopfAlgebra.mul_antipode_lTensor_comul_apply]
    exact h₃ x

end transfer_hopf
section change_hopf
open Module
open scoped TensorProduct
open Bialgebra CoalgebraStruct
variable {k : Type} [Field k] [Algebra k K]
  {A : Type u} [CommRing A] [HopfAlgebra K A] [Algebra k A] [IsScalarTower k K A]
  {B : Type} [CommRing B] [HopfAlgebra k B]

lemma change_comul (l : B →ₐ[k] A)
    (t : B ⊗[k] B →ₐ[k] A ⊗[K] A)
    (ht : ∀ x y, t (x ⊗ₜ[k] y) = l x ⊗ₜ[K] l y)
    (f : K ⊗[k] B ≃ₐ[K] A) (hf : ∀ x, f (1 ⊗ₜ[k] x) = l x) (x : B) :
    Algebra.TensorProduct.map f.toAlgHom f.toAlgHom
      (comul (R := K) ((1:K) ⊗ₜ[k] x)) = t (comul (R := k) x) := by
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  generalize comul (R := k) x = v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [ht, hf]
  | add v w hv hw => simp only [map_add, TensorProduct.tmul_add, hv, hw]

lemma change_bialg (l : B →ₐ[k] A)
    (t : B ⊗[k] B →ₐ[k] A ⊗[K] A)
    (ht : ∀ x y, t (x ⊗ₜ[k] y) = l x ⊗ₜ[K] l y)
    (f : K ⊗[k] B ≃ₐ[K] A) (hf : ∀ x, f (1 ⊗ₜ[k] x) = l x)
    (hd : ∀ x, t (comul (R := k) x) = comul (R := K) (l x))
    (he : ∀ x, algebraMap k K (counit (R := k) x) = counit (R := K) (l x)) :
    ∃ F : K ⊗[k] B ≃ₐc[K] A, ∀ x, F (1 ⊗ₜ[k] x) = l x := by
  refine ⟨BialgEquiv.ofAlgEquiv f ?_ ?_,hf⟩
  · apply Algebra.TensorProduct.ext
    · ext
    · apply AlgHom.ext
      intro x
      change counit (R := K) (f ((1:K) ⊗ₜ[k] x)) = counit (R := K) ((1:K) ⊗ₜ[k] x)
      rw [hf, ← he, TensorProduct.counit_tmul, Bialgebra.counit_one, Algebra.smul_def, mul_one]
  · apply Algebra.TensorProduct.ext
    · ext
    · apply AlgHom.ext
      intro x
      change Algebra.TensorProduct.map f.toAlgHom f.toAlgHom (comul (R := K) ((1:K) ⊗ₜ[k] x)) =
        comul (R := K) (f ((1:K) ⊗ₜ[k] x))
      rw [change_comul l t ht f hf, hf, hd]

end change_hopf

section model_hopf
open Module
open scoped TensorProduct
open Bialgebra CoalgebraStruct
variable {k : Type} [Field k] [Algebra k K]
  {A : Type u} [CommRing A] [HopfAlgebra K A] [Algebra k A] [IsScalarTower k K A]
  {B : Type} [CommRing B] [Algebra k B] {I : Type}

lemma pull_map {D : Type} [CommRing D] [Algebra k D]
    {C : Type u} [CommRing C] [Algebra K C] [Algebra k C] [IsScalarTower k K C]
    (b : Basis I K A) (w : Basis I k B) (l : B →ₐ[k] A)
    (hl : ∀ i, l (w i) = b i) (j : D →ₐ[k] C) (hj : Function.Injective j)
    (g : A →ₐ[K] C) (hg : ∀ i, g (b i) ∈ j.range) :
    ∃ f : B →ₐ[k] D, ∀ x, j (f x) = g (l x) := by
  obtain ⟨f,hf,_⟩ := restrict_point b w l hl j hj g hg
  have h : (j.comp f).toLinearMap = ((g.restrictScalars k).comp l).toLinearMap := by
    apply w.ext
    intro i
    change j (f (w i)) = g (l (w i))
    rw [hl, hf]
  exact ⟨f, fun x => DFunLike.congr_fun h x⟩

lemma model_hopf (b : Basis I K A)
    (h₁ : ∀ i, b.repr 1 i ∈ Set.range (algebraMap k K))
    (hm : ∀ i j a, b.repr (b i * b j) a ∈ Set.range (algebraMap k K))
    (hΔ : ∀ i a, (b.tensorProduct b).repr (comul (R := K) (b i)) a ∈ Set.range (algebraMap k K))
    (hS : ∀ i a, b.repr (HopfAlgebraStruct.antipode K (b i)) a ∈ Set.range (algebraMap k K))
    (hε : ∀ i, counit (R := K) (b i) ∈ Set.range (algebraMap k K)) :
    ∃ (D : Type) (_ : CommRing D) (_ : HopfAlgebra k D)
      (F : K ⊗[k] D ≃ₐc[K] A) (v : Basis I k D), ∀ i, F (1 ⊗ₜ[k] v i) = b i := by
  obtain ⟨B,cr,alg,w,l,hl⟩ := ring_form b (span_iff_coeff b _ h₁)
    (fun i j => span_iff_coeff b _ (hm i j))
  obtain ⟨t,ht⟩ := tensor_inc (K := K) l l
  have hu := form_inc b w b w l l t hl hl ht
  have ht' := form_inj _ _ _ hu
  have hl' := form_inj b w l hl
  have hd' (i) : comul (R := K) (b i) ∈ t.range := by
    have hle : Submodule.span k (Set.range (b.tensorProduct b)) ≤ t.range.toSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact ⟨_,hu a⟩)
    exact hle (span_iff_coeff _ _ (hΔ i))
  have hs' (i) : HopfAlgebraStruct.antipode K (b i) ∈ l.range := by
    have hle : Submodule.span k (Set.range b) ≤ l.range.toSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact ⟨_,hl a⟩)
    exact hle (span_iff_coeff _ _ (hS i))
  obtain ⟨d,hd⟩ := pull_map b w l hl t ht' (comulAlgHom K A) hd'
  obtain ⟨s,hs⟩ := pull_map b w l hl l hl' (HopfAlgebra.antipodeAlgHom K A) hs'
  obtain ⟨e,he⟩ := pull_map b w l hl (Algebra.ofId k K) (algebraMap k K).injective
    (counitAlgHom K A) hε
  obtain ⟨cl,cr'⟩ := small_counit b w l t hl ht d e hd he
  let _ := Bialgebra.ofAlgHom d e (small_assoc b w l t hl ht d hd) cl cr'
  obtain ⟨il,ir⟩ := small_inv b w l t hl ht d e s hd he hs
  let _ := HopfAlgebra.ofAlgHom s il ir
  obtain ⟨f,hf⟩ := form_iso b w l hl
  obtain ⟨F,hF⟩ := change_bialg l t ht f hf hd he
  exact ⟨B,cr,inferInstance,F,w,fun i => (hF (w i)).trans (hl i)⟩

end model_hopf

-- Geometric connectedness can be read from idempotents after extension to fields.
-- A single offending tensor lies over a field generated by finitely many scalars.
section geometric
open scoped TensorProduct
universe v

lemma conn_idem (R : Type*) [CommRing R] [Nontrivial R] :
    ConnectedSpace (PrimeSpectrum R) ↔ ∀ x : R, x * x = x → x = 0 ∨ x = 1 := by
  constructor
  · intro h x hx
    have hc : IsClopen (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)) :=
      PrimeSpectrum.isClopen_iff.mpr ⟨x,hx,rfl⟩
    rcases preconnectedSpace_iff_clopen.mp h.toPreconnectedSpace _ hc with he|he
    · left
      apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem hx IsIdempotentElem.zero
      rw [PrimeSpectrum.basicOpen_zero]
      exact SetLike.ext' he
    · right
      apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem hx IsIdempotentElem.one
      rw [PrimeSpectrum.basicOpen_one]
      exact SetLike.ext' he
  · intro h
    rw [connectedSpace_iff]
    refine ⟨preconnectedSpace_iff_clopen.mpr ?_,inferInstance⟩
    intro s hs
    obtain ⟨x,hx,rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
    rcases h x hx with rfl|rfl <;> simp

lemma geom_iff (K A : Type u) [Field K] [CommRing A] [Algebra K A] [Nontrivial A] :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap K A))) ↔
      ∀ (L : Type u) [Field L] [Algebra K L], ∀ x : L ⊗[K] A, x * x = x → x = 0 ∨ x = 1 := by
  rw [geometricallyConnected_iff]
  constructor
  · intro h L _ _
    let p := Spec.map (CommRingCat.ofHom (algebraMap K A))
    let q := Spec.map (CommRingCat.ofHom (algebraMap K L))
    have h' : ConnectedSpace ↥(pullback q p) :=
      h q _ _ (IsPullback.of_hasPullback q p).flip
    let e := Scheme.homeoOfIso (pullbackSpecIso K L A)
    exact (conn_idem _).mp (e.surjective.connectedSpace e.continuous)
  · intro h L _ y Z fst snd hp
    obtain ⟨f,rfl⟩ := Spec.map_surjective y
    let _ : Algebra K L := f.hom.toAlgebra
    have hc := (conn_idem _).mpr (h L)
    let e := hp.flip.isoPullback ≪≫ pullbackSpecIso K L A
    have : ConnectedSpace ↥(Spec (.of (L ⊗[K] A))) := hc
    let v := (Scheme.homeoOfIso e).symm
    exact v.surjective.connectedSpace v.continuous

variable {k : Type} [Field k] {B : Type} [CommRing B] [Algebra k B]

lemma finite_extension_small (k : Type) [Field k] [Countable k] [Algebra k K] (s : Set K)
    (hs : s.Countable) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (j : E →ₐ[k] K), s ⊆ Set.range j := by
  let T := IntermediateField.adjoin k s
  let f : MvPolynomial (↥s) k × MvPolynomial (↥s) k → K :=
    fun p => MvPolynomial.aeval Subtype.val p.1 / MvPolynomial.aeval Subtype.val p.2
  have := hs.to_subtype
  have : Countable (MvPolynomial (↥s) k) :=
    (MvPolynomial.basisMonomials (↥s) k).repr.injective.countable
  have hc : (T : Set K).Countable := by
    apply (Set.countable_range f).mono
    intro x hx
    obtain ⟨r,t,he⟩ := (IntermediateField.mem_adjoin_iff k x).mp hx
    exact ⟨(r,t),he.symm⟩
  let _ : Small.{0} T := @Countable.toSmall _ hc.to_subtype
  let E := Shrink.{0} T
  let e : E ≃ T := (equivShrink _).symm
  let _ : Field E := e.field
  let _ : Algebra k E := (e.ringEquiv.symm.toRingHom.comp (algebraMap k T)).toAlgebra
  let g : E →ₐ[k] T :=
    { e.ringEquiv.toRingHom with commutes' := fun x => e.apply_symm_apply _ }
  refine ⟨E,inferInstance,inferInstance,T.val.comp g,fun x hx => ?_⟩
  let y : T := ⟨x,IntermediateField.subset_adjoin k s hx⟩
  exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩

lemma tensor_field_inj {E : Type*} [Field E] [Algebra k E] [Algebra k K] (f : E →ₐ[k] K) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id k B)) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := B) f.toLinearMap f.injective

lemma scalar_connected [Countable k] [Nontrivial B]
    (h : GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k B))))
    (L : Type u) [Field L] [Algebra k L] (x : L ⊗[k] B) (hx : x * x = x) :
    x = 0 ∨ x = 1 := by
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset x
  obtain ⟨E,_,_,j,hj⟩ := finite_extension_small k _ (S.countable_toSet.image Prod.fst)
  let f := Algebra.TensorProduct.map j (AlgHom.id k B)
  have hi := tensor_field_inj (B := B) j
  have hmem : x ∈ f.range := by
    rw [hS]
    refine Subalgebra.sum_mem _ (fun p hp => ?_)
    obtain ⟨y,hy⟩ := hj ⟨p,hp,rfl⟩
    exact ⟨y ⊗ₜ[k] p.2, by simp [f,hy]⟩
  obtain ⟨y,rfl⟩ := hmem
  have hy : y * y = y := hi (by rw [map_mul]; exact hx)
  rcases (geom_iff k B).mp h E y hy with rfl | rfl <;> simp

lemma idem_inj {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hi : Function.Injective f) (h : ∀ x : S, x * x = x → x = 0 ∨ x = 1) :
    ∀ y : R, y * y = y → y = 0 ∨ y = 1 := by
  intro y hy
  rcases h (f y) (by rw [← map_mul, hy]) with h'|h'
  · exact Or.inl (hi (h'.trans (map_zero f).symm))
  · exact Or.inr (hi (h'.trans (map_one f).symm))

lemma geom_change (k : Type) [Field k] [Countable k] (K : Type u) [Field K] [Algebra k K]
    (B : Type) [CommRing B] [Algebra k B] [Nontrivial B] :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] B)))) ↔
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  constructor
  · intro h
    apply (geom_iff k B).mpr
    intro L _ _
    obtain ⟨m,hm⟩ := Ideal.exists_maximal (K ⊗[k] L)
    let E := (K ⊗[k] L) ⧸ m
    let _ : Field E := Ideal.Quotient.field m
    let j : L →ₐ[k] E := (Ideal.Quotient.mkₐ k m).comp Algebra.TensorProduct.includeRight
    let f := Algebra.TensorProduct.map j (AlgHom.id k B)
    let e := Algebra.TensorProduct.cancelBaseChange k K E E B
    apply idem_inj f.toRingHom (tensor_field_inj (B := B) j)
    exact idem_inj e.symm.toRingEquiv.toRingHom e.symm.injective ((geom_iff K _).mp h E)
  · intro h
    apply (geom_iff K _).mpr
    intro L _ _
    let _ : Algebra k L := Algebra.compHom L (algebraMap k K)
    let _ : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let e := Algebra.TensorProduct.cancelBaseChange k K L L B
    exact idem_inj e.toRingEquiv.toRingHom e.injective (scalar_connected h L)

end geometric

-- Smoothness descends by faithful flatness. Use the affine Hopf presentation
-- for the group and for every candidate subgroup or cover.
section linear
open scoped TensorProduct
open Opposite
variable {A : Type u} [CommRing A] [HopfAlgebra K A]

lemma linear_spec (K A : Type u) [Field K] [CommRing A] [HopfAlgebra K A] :
    IsLinearConnected ((hopfSpec (.of K)).obj (op (.of K A))) ↔
      Algebra.Smooth K A ∧ GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap K A))
  change (IsAffineHom p ∧ Smooth p ∧ GeometricallyConnected p) ↔ _
  have h : Smooth p ↔ Algebra.Smooth K A := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap
  rw [h, and_iff_right (inferInstance : IsAffineHom p)]

lemma linear_change (k : Type) [Field k] [Countable k] (K : Type u) [Field K] [Algebra k K]
    (B : Type) [CommRing B] [HopfAlgebra k B] :
    IsLinearConnected ((hopfSpec (.of K)).obj (op (.of K (K ⊗[k] B)))) ↔
      IsLinearConnected ((hopfSpec (.of k)).obj (op (.of k B))) := by
  have : Nontrivial B := (Bialgebra.counitAlgHom k B).domain_nontrivial
  rw [linear_spec,linear_spec,geom_change]
  exact and_congr ⟨fun h => Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K,
    fun h => Algebra.Smooth.baseChange k B K⟩ Iff.rfl

lemma linear_iso {H : KGroup K} (e : G ≅ H) (h : IsLinearConnected H) :
    IsLinearConnected G := by
  have ha := h.1
  have hs := h.2.1
  have hc := h.2.2
  have hi : IsIso e.hom.hom.hom.left := by
    change IsIso (((Grp.forget _) ⋙ Over.forget _).map e.hom)
    infer_instance
  unfold IsLinearConnected
  rw [← Over.w e.hom.hom.hom]
  refine ⟨inferInstance,inferInstance, (geometricallyConnected_iff _).mpr ?_⟩
  intro L _ y Z x z h
  have he : IsPullback e.hom.hom.hom.left (e.hom.hom.hom.left ≫ H.X.hom) H.X.hom
      (𝟙 (FieldSpec K)) := IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have ht := h.paste_horiz he
  rw [Category.comp_id] at ht
  exact hc.geometrically_connectedSpace y _ _ ht

end linear

open Opposite
section transport
variable {H J : KGroup K}

lemma affine_rep (h : IsLinearConnected G) :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra K A),
      Nonempty (((hopfSpec (.of K)).obj (op (.of K A))) ≅ G) := by
  have := h.1
  obtain ⟨A,e⟩ := (essImage_hopfSpec (G := G)).mpr (isAffine_of_isAffineHom G.X.hom)
  exact ⟨A.unop,inferInstance,inferInstance,e⟩

lemma iso_left (e : G ≅ H) : IsIso e.hom.hom.hom.left := by
  change IsIso (((Grp.forget _) ⋙ Over.forget _).map e.hom)
  infer_instance

lemma onto_iso (e : G ≅ H) (T : KScheme K) : Function.Surjective (imageOnPoints e.hom T) := by
  intro x
  refine ⟨x ≫ e.inv.hom.hom,?_⟩
  change (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x
  rw [Category.assoc,show e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 H.X from
    (Grp.forget _).mapIso e |>.inv_hom_id,Category.comp_id]

lemma image_comp (f : G ⟶ H) (g : H ⟶ J) (T : KScheme K) :
    imageOnPoints (f ≫ g) T = (imageOnPoints g T).comp (imageOnPoints f T) := by
  apply MonoidHom.ext
  intro x
  exact (Category.assoc x f.hom.hom g.hom.hom).symm

lemma ss_iso (e : G ≅ H) (h : IsSemisimple H) : IsSemisimple G := by
  refine ⟨linear_iso e h.1, fun J f hJ hf hs hn => ?_⟩
  have := iso_left e
  apply h.2 J (f ≫ e.hom) hJ _ hs
  · rw [image_comp,MonoidHom.range_comp]
    exact hn.map _ (onto_iso e _)
  · change IsClosedImmersion (f.hom.hom.left ≫ e.hom.hom.hom.left)
    infer_instance

lemma sc_iso (e : G ≅ H) (h : IsSimplyConnected H) : IsSimplyConnected G := by
  intro J f hJ hf hs hc
  have := iso_left e
  have ht : HasCentralKernel (f ≫ e.hom) := by
    intro T x y hx
    apply hc T x y
    rw [image_comp,MonoidHom.comp_apply] at hx
    apply (Function.LeftInverse.injective
      (f := imageOnPoints e.hom T) (g := imageOnPoints e.inv T) (by
        intro z
        change (z ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = z
        rw [Category.assoc,show e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 G.X from
          (Grp.forget _).mapIso e |>.hom_inv_id,Category.comp_id]))
    rw [hx,map_one]
  have hi : IsIso (f.hom.hom.left ≫ e.hom.hom.hom.left) :=
    h J (f ≫ e.hom) hJ (show IsFinite (f.hom.hom.left ≫ e.hom.hom.hom.left) by infer_instance)
      (show Surjective (f.hom.hom.left ≫ e.hom.hom.hom.left) by infer_instance) ht
  exact IsIso.of_isIso_comp_right _ e.hom.hom.hom.left

lemma ss_from_spec (h : IsLinearConnected G)
    (j : ∀ (C : Type u) [CommRing C] [HopfAlgebra K C],
      let X := (hopfSpec (.of K)).obj (op (.of K C))
      ∀ f : X ⟶ G, IsLinearConnected X → IsClosedImmersion f.hom.hom.left →
        Group.IsSolvable (geometricPoint K ⟶ X.X) →
        (imageOnPoints f (geometricPoint K)).range.Normal → IsIso X.X.hom) :
    IsSemisimple G := by
  refine ⟨h,fun H i hH hi hs hn => ?_⟩
  obtain ⟨C,_,_,⟨e⟩⟩ := affine_rep hH
  have := iso_left e
  have ht := j C (e.hom ≫ i) (linear_iso e hH)
    (show IsClosedImmersion (e.hom.hom.hom.left ≫ i.hom.hom.left) by infer_instance)
    (Group.isSolvable_of_surjective (onto_iso e.symm _)) (by
      rw [image_comp, MonoidHom.range_comp,MonoidHom.range_eq_top.mpr (onto_iso e _),
        show (⊤ : Subgroup (geometricPoint K ⟶ H.X)).map (imageOnPoints i (geometricPoint K)) =
          (imageOnPoints i (geometricPoint K)).range by
            ext x
            simp only [Subgroup.mem_map,Subgroup.mem_top,true_and,MonoidHom.mem_range]]
      exact hn)
  have hw : IsIso (e.hom.hom.hom.left ≫ H.X.hom) := by rw [Over.w]; exact ht
  exact IsIso.of_isIso_comp_left e.hom.hom.hom.left _

lemma sc_from_spec
    (j : ∀ (C : Type u) [CommRing C] [HopfAlgebra K C],
      let X := (hopfSpec (.of K)).obj (op (.of K C))
      ∀ f : X ⟶ G, IsLinearConnected X → IsFinite f.hom.hom.left →
        Surjective f.hom.hom.left → HasCentralKernel f → IsIso f.hom.hom.left) :
    IsSimplyConnected G := by
  intro H i hH hi hs hc
  obtain ⟨C,_,_,⟨e⟩⟩ := affine_rep hH
  have := iso_left e
  have hk : HasCentralKernel (e.hom ≫ i) := by
    intro T x y hx
    rw [image_comp,MonoidHom.comp_apply] at hx
    have he := hc T _ (imageOnPoints e.hom T y) hx
    rw [← map_mul,← map_mul] at he
    change (x * y) ≫ e.hom.hom.hom = (y * x) ≫ e.hom.hom.hom at he
    have : IsIso e.hom.hom.hom := (Grp.forget _).map_isIso e.hom
    exact (cancel_mono _).mp he
  have hw : IsIso (e.hom.hom.hom.left ≫ i.hom.hom.left) :=
    j C (e.hom ≫ i) (linear_iso e hH)
      (show IsFinite (e.hom.hom.hom.left ≫ i.hom.hom.left) by infer_instance)
      (show Surjective (e.hom.hom.hom.left ≫ i.hom.hom.left) by infer_instance) hk
  exact IsIso.of_isIso_comp_left e.hom.hom.hom.left _

lemma affine_arrow {B C : Type u} [CommRing B] [CommRing C] [HopfAlgebra K B]
    [HopfAlgebra K C] (f : ((hopfSpec (.of K)).obj (op (.of K C))) ⟶
        ((hopfSpec (.of K)).obj (op (.of K B)))) :
    ∃ u : B →ₐc[K] C, (hopfSpec (.of K)).map (CommHopfAlgCat.ofHom u).op = f := by
  let _ := hopfSpec.instFull (R := CommRingCat.of K)
  obtain ⟨a,ha⟩ := (hopfSpec (.of K)).map_surjective f
  exact ⟨a.unop.hom,ha⟩

end transport

-- On points of an affine group, multiplication is evaluation of the coproduct.
-- These formulas also apply to test rings containing nilpotents.
open Opposite
open scoped TensorProduct
section affine

variable {A R : Type u} [CommRing A] [HopfAlgebra K A] [CommRing R] [Algebra K R]

lemma functor_map_mul {C D : Type*} [Category* C] [CartesianMonoidalCategory C]
    [Category* D] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {X : C} (M : Grp C) (x y : X ⟶ M.X) :
    let p : (X ⟶ M.X) → (F.obj X ⟶ (F.mapGrp.obj M).X) := fun x => F.map x
    p x * p y = F.map (x * y) := by
  change lift (F.map x) (F.map y) ≫ Functor.LaxMonoidal.μ F _ _ ≫ F.map (μ[M.X]) =
    F.map (lift x y ≫ μ[M.X])
  rw [← Category.assoc, Functor.Monoidal.lift_μ, Functor.map_comp]

lemma cogrp_mul (f g : A →ₐ[K] R) :
    let X := ((commHopfAlgCatEquivCogrpCommAlgCat K).functor.obj (.of K A)).unop
    ((CommAlgCat.ofHom f).op : _ ⟶ X.X) * (CommAlgCat.ofHom g).op =
      (CommAlgCat.ofHom ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom K A))).op := by
  rfl

lemma spec_mul (f g : A →ₐ[K] R) :
    let X := (hopfSpec (.of K)).obj (.op (.of K A))
    let P := (algSpec (.of K)).obj (.op (.of K R))
    let p : (A →ₐ[K] R) → (P ⟶ X.X) := fun f => (algSpec (.of K)).map (CommAlgCat.ofHom f).op
    p f * p g = p ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom K A)) := by
  let _ := braidedAlgSpec (R := CommRingCat.of K)
  exact (functor_map_mul (algSpec (.of K))
    ((commHopfAlgCatEquivCogrpCommAlgCat K).functor.obj (.of K A)).unop _ _).trans
    (congrArg (algSpec (.of K)).map (cogrp_mul f g))

lemma std_points (K A R : Type u) [Field K] [CommRing A] [HopfAlgebra K A]
    [CommRing R] [Algebra K R] :
    let X := (hopfSpec (.of K)).obj (op (.of K A))
    let P := (algSpec (.of K)).obj (op (.of K R))
    ∃ p : (A →ₐ[K] R) ≃ (P ⟶ X.X),
      (∀ f, (p f).left = Spec.map (CommRingCat.ofHom f.toRingHom)) ∧
      ∀ f g, p f * p g = p ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom K A)) := by
  let e : (A →ₐ[K] R) ≃ (CommAlgCat.of K A ⟶ CommAlgCat.of K R) :=
    ⟨CommAlgCat.ofHom,CommAlgCat.Hom.hom,fun _ => rfl,CommAlgCat.ofHom_hom⟩
  let g := (e.trans Quiver.Hom.opEquiv).trans
    (algSpec.fullyFaithful (R := .of K)).homEquiv
  exact ⟨g, fun _ => rfl,spec_mul⟩

end affine

section extpoint
variable {k : Type} [Field k] [Algebra k K]
  {B : Type} [CommRing B] [HopfAlgebra k B]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]
open Bialgebra CoalgebraStruct

lemma lift_product (f g : B →ₐ[k] R) :
    let E := AlgHom.liftEquiv k K B R
    (Algebra.TensorProduct.lift (E f) (E g) (fun _ _ => Commute.all _ _)).comp
      (comulAlgHom K (K ⊗[k] B)) =
    E ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
      (comulAlgHom k B)) := by
  let E := AlgHom.liftEquiv k K B R
  let H := Algebra.TensorProduct.lift (E f) (E g) (fun _ _ => Commute.all _ _)
  let h := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have he (a : B →ₐ[k] R) (x : B) : E a (1 ⊗ₜ[k] x) = a x := by simp [E]
  apply Algebra.TensorProduct.ext
  · ext
  · apply AlgHom.ext
    intro x
    change H (comul (R := K) ((1:K) ⊗ₜ[k] x)) = E (h.comp (comulAlgHom k B)) (1 ⊗ₜ[k] x)
    rw [he, AlgHom.comp_apply, comulAlgHom_apply, TensorProduct.comul_tmul,
      Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    generalize comul (R := k) x = v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [h,H,he]
    | add v w hv hw => simp only [map_add, TensorProduct.tmul_add, hv, hw]

lemma ext_points (k : Type) [Field k] (K : Type u) [Field K] [Algebra k K]
    (B : Type) [CommRing B] [HopfAlgebra k B] (R : Type u) [CommRing R]
    [Algebra K R] [Algebra k R] [IsScalarTower k K R] :
    let X := (hopfSpec (.of K)).obj (op (.of K (K ⊗[k] B)))
    let P := (algSpec (.of K)).obj (op (.of K R))
    ∃ p : (B →ₐ[k] R) ≃ (P ⟶ X.X),
      (∀ f, (p f).left = Spec.map (CommRingCat.ofHom ((AlgHom.liftEquiv k K B R) f).toRingHom)) ∧
      ∀ f g, p f * p g = p ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (comulAlgHom k B)) := by
  obtain ⟨q,hq,hm⟩ := std_points K (K ⊗[k] B) R
  let E := AlgHom.liftEquiv k K B R
  exact ⟨E.trans q,fun f => hq (E f), fun f g =>
    (hm (E f) (E g)).trans (congrArg q (lift_product (K := K) f g))⟩

end extpoint

section mapping
variable {k : Type} [Field k] {B : Type} [CommRing B] [HopfAlgebra k B]
  {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {X Z : Type*} [Group X] [Group Z]

lemma scalar_points (p : (B →ₐ[k] R) ≃ X) (q : (B →ₐ[k] S) ≃ Z)
    (hp : ∀ f g, p f * p g = p ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k B)))
    (hq : ∀ f g, q f * q g = q ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k B))) (j : R →ₐ[k] S) :
    ∃ F : X →* Z, ∀ f, F (p f) = q (j.comp f) := by
  let F (x : X) := q (j.comp (p.symm x))
  have hf (f) : F (p f) = q (j.comp f) := by simp [F]
  have hm (x y : X) : F (x * y) = F x * F y := by
    obtain ⟨f,rfl⟩ := p.surjective x
    obtain ⟨g,rfl⟩ := p.surjective y
    rw [hp,hf,hf,hf,hq]
    apply congrArg q
    rw [← AlgHom.comp_assoc]
    congr 1
    apply Algebra.TensorProduct.ext'
    intro a b
    simp
  have h1 : F 1 = 1 := by simpa using (hm 1 1).symm
  exact ⟨⟨⟨F,h1⟩,hm⟩,hf⟩

lemma scalar_injective (p : (B →ₐ[k] R) ≃ X) (q : (B →ₐ[k] S) ≃ Z)
    (j : R →ₐ[k] S) (hj : Function.Injective j)
    (F : X →* Z) (hF : ∀ f, F (p f) = q (j.comp f)) : Function.Injective F := by
  intro x y h
  obtain ⟨f,rfl⟩ := p.surjective x
  obtain ⟨g,rfl⟩ := p.surjective y
  rw [hF,hF,q.injective.eq_iff] at h
  exact congrArg p (AlgHom.ext (fun a => hj (DFunLike.congr_fun h a)))

end mapping

-- A finite family of points can be defined over one small finite type algebra.
-- For reduced algebras, evaluation at geometric points separates its elements.
section residual
variable {k : Type} [Field k]

lemma zariski_aux (k E : Type) [Field k] [Field E] [Algebra k E] [Algebra.FiniteType k E] :
    Module.Finite k E := by
  let f := CommRingCat.ofHom (algebraMap k E)
  have hf : LocallyOfFiniteType (Spec.map f) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : f.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  exact RingHom.finite_algebraMap.mp this

lemma separates (k : Type) [Field k] {S : Type} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] [IsReduced S] (x y : S)
    (h : ∀ f : S →ₐ[k] AlgebraicClosure k, f x = f y) : x = y := by
  have : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := k)
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.radical_bot_of_isReduced, Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  intro m hm
  have : m.IsMaximal := hm.2
  let _ : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := zariski_aux k _
  let e : S ⧸ m →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  exact Ideal.Quotient.eq.mp (e.injective (h (e.comp (Ideal.Quotient.mkₐ k m))))

lemma subring_small [Countable k] {R : Type u} [CommRing R] [Algebra k R]
    (S : Subalgebra k R) [Algebra.FiniteType k S] :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra k T) (_ : Algebra.FiniteType k T)
      (j : T →ₐ[k] R), Function.Injective j ∧ j.range = S := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType k S)
  have : Countable (MvPolynomial (↥n) k) :=
    (MvPolynomial.basisMonomials (↥n) k).repr.injective.countable
  have : Countable S := hf.countable
  let _ : Small.{0} S := Countable.toSmall _
  let T := Shrink.{0} S
  let e : T ≃ S := (equivShrink _).symm
  let _ : CommRing T := e.commRing
  let _ : Algebra k T := e.algebra k
  let φ : T ≃ₐ[k] S := e.algEquiv k
  have h := Algebra.FiniteType.of_surjective φ.symm.toAlgHom φ.symm.surjective
  refine ⟨T,inferInstance,inferInstance,h,S.val.comp φ.toAlgHom,
    Subtype.val_injective.comp φ.injective, ?_⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (φ y).property
  · intro hx
    exact ⟨φ.symm ⟨x,hx⟩,congrArg Subtype.val (φ.apply_symm_apply _)⟩

lemma factor_family [Countable k] {R : Type u} [CommRing R] [Algebra k R]
    {B : Type} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    {α : Type*} [Finite α] (f : α → (B →ₐ[k] R)) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra k T) (_ : Algebra.FiniteType k T)
      (j : T →ₐ[k] R), Function.Injective j ∧ ∀ a, ∃ g : B →ₐ[k] T, j.comp g = f a := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := B)
  let U := Set.range (fun t : α × (↥s) => f t.1 t.2.val)
  let S := Algebra.adjoin k U
  have : Algebra.FiniteType k S := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨T,_,_,h,j,hj,he⟩ := subring_small S
  refine ⟨T,inferInstance,inferInstance,h,j,hj, fun a => ?_⟩
  have hle : (⊤ : Subalgebra k B) ≤ j.range.comap (f a) := by
    rw [← hs,he]
    exact Algebra.adjoin_le (fun x hx => Algebra.subset_adjoin
      (show f a x ∈ U from ⟨(a,⟨x,hx⟩),rfl⟩))
  let g := (f a).codRestrict j.range (fun x => hle (show x ∈ (⊤ : Subalgebra k B) from trivial))
  let y := AlgEquiv.ofInjective j hj
  exact ⟨y.symm.toAlgHom.comp g, AlgHom.ext (fun x =>
    congrArg Subtype.val (y.apply_symm_apply (g x)))⟩

end residual

-- Membership of an element of a derived subgroup uses finitely many group elements.
-- This allows specialization even when the full group is not finitely generated.
section residual_group
variable {X : Type*} [Group X]
lemma finite_derived (n : ℕ) {x : X} (hx : x ∈ derivedSeries X n) :
    ∃ S : Finset X, ∀ (Z : Type) [Group Z] (f : Z →* X),
      (∀ y ∈ S, y ∈ f.range) → x ∈ (derivedSeries Z n).map f := by
  classical
  induction n generalizing x with
  | zero =>
    refine ⟨{x},fun Z _ f h => ?_⟩
    obtain ⟨z,hz⟩ := h x (by simp)
    exact ⟨z,by rw [derivedSeries_zero]; trivial,hz⟩
  | succ n ih =>
    let U : Subgroup X :=
      { carrier := {x | ∃ S : Finset X, ∀ (Z : Type) [Group Z] (f : Z →* X),
          (∀ y ∈ S, y ∈ f.range) → x ∈ (derivedSeries Z (n+1)).map f}
        one_mem' := ⟨∅,fun _ _ _ _ => Subgroup.one_mem _⟩
        inv_mem' := by
          rintro x ⟨S,hS⟩
          exact ⟨S,fun Z _ f h => Subgroup.inv_mem _ (hS Z f h)⟩
        mul_mem' := by
          rintro x y ⟨S,hS⟩ ⟨T,hT⟩
          exact ⟨S ∪ T,fun Z _ f h => Subgroup.mul_mem _
            (hS Z f (fun _ h' => h _ (Finset.mem_union_left _ h')))
            (hT Z f (fun _ h' => h _ (Finset.mem_union_right _ h')))⟩ }
    suffices h : derivedSeries X (n+1) ≤ U from h hx
    rw [derivedSeries_succ, Subgroup.commutator_le]
    intro u hu v hv
    obtain ⟨S,hS⟩ := ih hu
    obtain ⟨T,hT⟩ := ih hv
    refine ⟨S ∪ T,fun Z _ f h => ?_⟩
    rw [derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mem_commutator
      (hS Z f (fun _ h' => h _ (Finset.mem_union_left _ h')))
      (hT Z f (fun _ h' => h _ (Finset.mem_union_right _ h')))

end residual_group

section solvable
variable {k : Type} [Field k] [Countable k] {B : Type} [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] {R : Type u} [CommRing R] [Algebra k R] [IsReduced R]
  {X : Type u} [Group X] {Y : Type} [Group Y]

lemma big_solvable
    (p : (B →ₐ[k] R) ≃ X) (q : (B →ₐ[k] AlgebraicClosure k) ≃ Y)
    (hp : ∀ f g, p f * p g = p ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k B)))
    (hq : ∀ f g, q f * q g = q ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k B)))
    (h : Group.IsSolvable Y) : Group.IsSolvable X := by
  obtain ⟨n,hn⟩ := h.solvable
  refine ⟨n, eq_bot_iff.mpr ?_⟩
  intro x hx
  obtain ⟨S,hS⟩ := finite_derived n hx
  obtain ⟨T,_,_,_,j,hj,hf⟩ := factor_family (fun a : ↥S => p.symm a.val)
  have : IsReduced T := isReduced_of_injective j hj
  obtain ⟨r,_,hr⟩ := std_points k B T
  obtain ⟨F,hF⟩ := scalar_points r p hr hp j
  obtain ⟨z,hz,hx'⟩ := hS _ F (by
    intro y hy
    obtain ⟨f,he⟩ := hf ⟨y,hy⟩
    exact ⟨r f, (hF _).trans ((congrArg p he).trans (p.apply_symm_apply y))⟩)
  have hs : r.symm z = r.symm 1 := by
    apply AlgHom.ext
    intro b
    apply separates k
    intro f
    obtain ⟨g,hg⟩ := scalar_points r q hr hq f
    have he : g z ∈ derivedSeries Y n := map_derivedSeries_le_derivedSeries g n ⟨z,hz,rfl⟩
    rw [hn,Subgroup.mem_bot] at he
    have hi : q (f.comp (r.symm z)) = q (f.comp (r.symm 1)) := by
      rw [← hg,← hg,r.apply_symm_apply,r.apply_symm_apply,he,map_one]
    exact DFunLike.congr_fun (q.injective hi) b
  rw [← hx',r.symm.injective hs,map_one]
  exact Subgroup.one_mem _

end solvable

-- For a closed subgroup, a point factors through it exactly when it kills the
-- defining ideal. Test each equation after specialization.
section normal
variable {k : Type} [Field k] [Countable k]
  {B : Type} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  {C : Type} [CommRing C] [Algebra k C] [Algebra.FiniteType k C]
  {R : Type u} [CommRing R] [Algebra k R] [IsReduced R]
  {X : Type u} [Group X] {Y : Type} [Group Y]

omit [IsReduced R] in
lemma factor_pair (f : C →ₐ[k] R) (g : B →ₐ[k] R) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra k T) (_ : Algebra.FiniteType k T)
      (j : T →ₐ[k] R), Function.Injective j ∧ ∃ (f' : C →ₐ[k] T) (g' : B →ₐ[k] T),
        j.comp f' = f ∧ j.comp g' = g := by
  have : Algebra.FiniteType k (C ⊗[k] B) := Algebra.FiniteType.trans (S := C) inferInstance inferInstance
  let L := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  obtain ⟨T,_,_,h,j,hj,hf⟩ := factor_family (fun _ : Unit => L)
  obtain ⟨m,hm⟩ := hf ()
  refine ⟨T,inferInstance,inferInstance,h,j,hj,m.comp Algebra.TensorProduct.includeLeft,
    m.comp Algebra.TensorProduct.includeRight,?_,?_⟩
  · rw [← AlgHom.comp_assoc,hm]; ext; simp [L]
  · rw [← AlgHom.comp_assoc,hm]; ext; simp [L]

lemma big_normal (u : B →ₐ[k] C) (hu : Function.Surjective u)
    (p : (B →ₐ[k] R) ≃ X) (q : (B →ₐ[k] AlgebraicClosure k) ≃ Y)
    (hp : ∀ f g, p f * p g = p ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k B)))
    (hq : ∀ f g, q f * q g = q ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k B)))
    (h : ∀ (f : C →ₐ[k] AlgebraicClosure k) (g : B →ₐ[k] AlgebraicClosure k),
      ∃ d : C →ₐ[k] AlgebraicClosure k, q (d.comp u) = q g * q (f.comp u) * (q g)⁻¹)
    (f : C →ₐ[k] R) (g : B →ₐ[k] R) :
    ∃ d : C →ₐ[k] R, p (d.comp u) = p g * p (f.comp u) * (p g)⁻¹ := by
  obtain ⟨T,_,_,_,j,hj,f',g',rfl,rfl⟩ := factor_pair f g
  have : IsReduced T := isReduced_of_injective j hj
  obtain ⟨r,_,hr⟩ := std_points k B T
  let z := r g' * r (f'.comp u) * (r g')⁻¹
  let t := r.symm z
  have hker : RingHom.ker u.toRingHom ≤ RingHom.ker t.toRingHom := by
    intro b hb
    change u b = 0 at hb
    change t b = 0
    apply separates k
    intro e
    obtain ⟨F,hF⟩ := scalar_points r q hr hq e
    obtain ⟨d,hd⟩ := h (e.comp f') (e.comp g')
    have he : e.comp t = d.comp u := by
      apply q.injective
      rw [hd, ← hF, show r t = z from r.apply_symm_apply _]
      unfold z
      rw [map_mul,map_mul,map_inv,hF,hF]
      rfl
    change (e.comp t) b = _
    rw [he,AlgHom.comp_apply,hb,map_zero,map_zero]
  let a := AlgHom.liftOfSurjective u hu t hker
  have ha : a.comp u = t := AlgHom.ext (AlgHom.liftOfSurjective_apply u hu t hker)
  obtain ⟨F,hF⟩ := scalar_points r p hr hp j
  refine ⟨j.comp a,?_⟩
  rw [AlgHom.comp_assoc,ha,← hF, show r t = z from r.apply_symm_apply _]
  unfold z
  rw [map_mul,map_mul,map_inv,hF,hF]
  rfl

end normal

-- Centrality needs the actual test algebra. No reduction or passage to closed
-- points is used here.
section central
variable {k : Type} [Field k] [Countable k]
  {B : Type} [CommRing B] [HopfAlgebra k B]
  {C : Type} [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C]
  {R : Type u} [CommRing R] [Algebra k R]
  {X Y : Type u} [Group X] [Group Y]

lemma big_central (u : B →ₐ[k] C)
    (p : (B →ₐ[k] R) ≃ X) (q : (C →ₐ[k] R) ≃ Y)
    (hp : ∀ f g, p f * p g = p ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k B)))
    (hq : ∀ f g, q f * q g = q ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k C)))
    (θ : ((hopfSpec (.of k)).obj (op (.of k C))) ⟶ ((hopfSpec (.of k)).obj (op (.of k B))))
    (hθ : θ.hom.hom.left = Spec.map (CommRingCat.ofHom u.toRingHom))
    (h : HasCentralKernel θ)
    (x y : C →ₐ[k] R) (hx : p (x.comp u) = 1) : q x * q y = q y * q x := by
  obtain ⟨T,_,_,_,j,hj,f,g,rfl,rfl⟩ := factor_pair x y
  obtain ⟨b,hb',hb⟩ := std_points k B T
  obtain ⟨c,hc',hc⟩ := std_points k C T
  obtain ⟨F,hF⟩ := scalar_points b p hb hp j
  obtain ⟨G,hG⟩ := scalar_points c q hc hq j
  have he : b (f.comp u) = 1 := by
    apply scalar_injective b p j hj F hF
    rw [hF,map_one]
    exact hx
  have he' : imageOnPoints θ _ (c f) = b (f.comp u) := by
    apply Over.OverMorphism.ext
    change (c f).left ≫ θ.hom.hom.left = _
    rw [hc',hθ,hb']
    exact (Spec.map_comp (CommRingCat.ofHom u.toRingHom) (CommRingCat.ofHom f.toRingHom)).symm
  rw [← hG,← hG, ← map_mul G, ← map_mul G, h _ (c f) (c g) (he'.trans he)]

end central

-- Check on affine opens to recover the test on arbitrary schemes.
section cover
variable {H : KGroup K}

lemma central_affines (f : H ⟶ G)
    (h : ∀ (R : Type u) [CommRing R] [Algebra K R],
      let P := (algSpec (.of K)).obj (op (.of K R))
      ∀ (x y : P ⟶ H.X), imageOnPoints f P x = 1 → x * y = y * x) :
    HasCentralKernel f := by
  intro T x y he
  apply Over.OverMorphism.ext
  apply T.left.affineCover.hom_ext
  intro i
  let W := T.left.affineCover.X i
  let a := W.isoSpec.inv ≫ T.left.affineCover.f i
  obtain ⟨r,hr⟩ := Spec.map_surjective (a ≫ T.hom)
  let R := Γ(W, ⊤)
  let _ : Algebra K R := r.hom.toAlgebra
  let P := (algSpec (.of K)).obj (op (.of K R))
  let p : P ⟶ T := Over.homMk a hr.symm
  have hc : imageOnPoints f P (p ≫ x) = 1 := by
    change (p ≫ x) ≫ f.hom.hom = 1
    change x ≫ f.hom.hom = 1 at he
    rw [Category.assoc, he, MonObj.comp_one]
  have hd : p ≫ (x * y) = p ≫ (y * x) := by
    rw [MonObj.comp_mul, MonObj.comp_mul]
    exact h R (p ≫ x) (p ≫ y) hc
  rw [← cancel_epi W.isoSpec.inv, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun z : P ⟶ H.X => z.left) hd

end cover

section compare
variable {k : Type} [Field k] [Algebra k K]
  {B C : Type} [CommRing B] [CommRing C] [HopfAlgebra k B] [HopfAlgebra k C]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]

lemma std_image {T : Type} [CommRing T] [Algebra k T] (u : B →ₐc[k] C) :
    let F := hopfSpec (.of k)
    let P := (algSpec (.of k)).obj (op (.of k T))
    let θ := F.map (CommHopfAlgCat.ofHom u).op
    ∀ (p : (B →ₐ[k] T) ≃ (P ⟶ (F.obj (op (.of k B))).X))
      (q : (C →ₐ[k] T) ≃ (P ⟶ (F.obj (op (.of k C))).X)),
      (∀ f, (p f).left = Spec.map (CommRingCat.ofHom f.toRingHom)) →
      (∀ f, (q f).left = Spec.map (CommRingCat.ofHom f.toRingHom)) →
      ∀ f, imageOnPoints θ P (q f) = p (f.comp u.toAlgHom) := by
  intro F P θ p q hp hq f
  apply Over.OverMorphism.ext
  change (q f).left ≫ Spec.map (CommRingCat.ofHom u.toAlgHom.toRingHom) = _
  rw [hp,hq]
  exact (Spec.map_comp (CommRingCat.ofHom u.toAlgHom.toRingHom) (CommRingCat.ofHom f.toRingHom)).symm

lemma ext_image (u : B →ₐc[k] C) (f : C →ₐ[k] R) :
    let F := hopfSpec (.of K)
    let P := (algSpec (.of K)).obj (op (.of K R))
    let U := Bialgebra.TensorProduct.map (BialgHom.id K K) u
    let θ := F.map (CommHopfAlgCat.ofHom U).op
    ∀ (p : (B →ₐ[k] R) ≃ (P ⟶ (F.obj (op (.of K (K ⊗[k] B)))).X))
      (q : (C →ₐ[k] R) ≃ (P ⟶ (F.obj (op (.of K (K ⊗[k] C)))).X)),
      (∀ f, (p f).left = Spec.map (CommRingCat.ofHom ((AlgHom.liftEquiv k K B R) f).toRingHom)) →
      (∀ f, (q f).left = Spec.map (CommRingCat.ofHom ((AlgHom.liftEquiv k K C R) f).toRingHom)) →
      imageOnPoints θ P (q f) = p (f.comp u.toAlgHom) := by
  intro F P U θ p q hp hq
  let y := (AlgHom.liftEquiv k K C R) f
  have he : (AlgHom.liftEquiv k K B R) (f.comp u.toAlgHom) = y.comp U.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro x b
    change _ = y (U (x ⊗ₜ[k] b))
    simp [y,U]
  apply Over.OverMorphism.ext
  change (q f).left ≫ Spec.map (CommRingCat.ofHom U.toAlgHom.toRingHom) = _
  rw [hp,hq,he]
  exact (Spec.map_comp (CommRingCat.ofHom U.toAlgHom.toRingHom) (CommRingCat.ofHom y.toRingHom)).symm

end compare

section move
variable {k : Type} [Field k] [Countable k]
  {B C : Type} [CommRing B] [CommRing C] [HopfAlgebra k B] [HopfAlgebra k C]

lemma move_central (K : Type u) [Field K] [Algebra k K] [Algebra.FiniteType k C]
    (u : B →ₐc[k] C) :
    let θ := (hopfSpec (.of k)).map (CommHopfAlgCat.ofHom u).op
    let U := Bialgebra.TensorProduct.map (BialgHom.id K K) u
    let ψ := (hopfSpec (.of K)).map (CommHopfAlgCat.ofHom U).op
    HasCentralKernel θ → HasCentralKernel ψ := by
  intro θ U ψ h
  apply central_affines
  intro R _ _ P x y hx
  let _ : Algebra k R := Algebra.compHom R (algebraMap k K)
  let _ : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨p,hl,hp⟩ := ext_points k K B R
  obtain ⟨q,hr,hq⟩ := ext_points k K C R
  obtain ⟨f,rfl⟩ := q.surjective x
  obtain ⟨g,rfl⟩ := q.surjective y
  have he := ext_image (K := K) u f p q hl hr
  exact big_central u.toAlgHom p q hp hq θ rfl h f g (he.symm.trans hx)

lemma move_solvable (K : Type u) [Field K] [Algebra k K] [Algebra.FiniteType k C] :
    Group.IsSolvable (geometricPoint k ⟶ ((hopfSpec (.of k)).obj (op (.of k C))).X) →
    Group.IsSolvable (geometricPoint K ⟶
      ((hopfSpec (.of K)).obj (op (.of K (K ⊗[k] C)))).X) := by
  intro h
  obtain ⟨p,_,hp⟩ := ext_points k K C (AlgebraicClosure K)
  obtain ⟨q,_,hq⟩ := std_points k C (AlgebraicClosure k)
  exact big_solvable p q hp hq h

lemma move_normal (K : Type u) [Field K] [Algebra k K] [Algebra.FiniteType k B]
    [Algebra.FiniteType k C] (u : B →ₐc[k] C) (hu : Function.Surjective u) :
    let θ := (hopfSpec (.of k)).map (CommHopfAlgCat.ofHom u).op
    let U := Bialgebra.TensorProduct.map (BialgHom.id K K) u
    let ψ := (hopfSpec (.of K)).map (CommHopfAlgCat.ofHom U).op
    (imageOnPoints θ (geometricPoint k)).range.Normal →
      (imageOnPoints ψ (geometricPoint K)).range.Normal := by
  intro θ U ψ h
  obtain ⟨p,hl,hp⟩ := ext_points k K B (AlgebraicClosure K)
  obtain ⟨r,hr,_⟩ := ext_points k K C (AlgebraicClosure K)
  obtain ⟨q,hq',hq⟩ := std_points k B (AlgebraicClosure k)
  obtain ⟨s,hs,_⟩ := std_points k C (AlgebraicClosure k)
  have hsm := std_image u q s hq' hs
  have he (f) := ext_image (K := K) u f p r hl hr
  constructor
  rintro _ ⟨y,rfl⟩ x
  obtain ⟨f,rfl⟩ := r.surjective y
  obtain ⟨g,rfl⟩ := p.surjective x
  obtain ⟨d,hd⟩ := big_normal u.toAlgHom hu p q hp hq (fun a b => by
    obtain ⟨z,hz⟩ := h.conj_mem (q (a.comp u.toAlgHom)) ⟨s a,hsm a⟩ (q b)
    obtain ⟨c,rfl⟩ := s.surjective z
    exact ⟨c,(hsm c).symm.trans hz⟩) f g
  exact ⟨r d, (he d).trans (hd.trans (by rw [← he f]; rfl))⟩

end move

-- Transfer the hypotheses on closed embeddings and finite surjective maps.
-- Flatness controls the kernel, including the nilpotents relevant to surjectivity.
section ring_map

lemma spec_bijective {R S : CommRingCat.{u}} (f : R ⟶ S) :
    IsIso (Spec.map f) ↔ Function.Bijective f := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := Spec.map_surjective (inv (Spec.map f))
    have hr : f ≫ g = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp,hg,IsIso.inv_hom_id,Spec.map_id]
    have hl : g ≫ f = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp,hg,IsIso.hom_inv_id,Spec.map_id]
    exact Function.bijective_iff_has_inverse.mpr ⟨g,
      fun x => ConcreteCategory.congr_hom hr x,fun y => ConcreteCategory.congr_hom hl y⟩
  · intro h
    let e := RingEquiv.ofBijective f.hom h
    let g : S ⟶ R := CommRingCat.ofHom e.symm.toRingHom
    have hr : f ≫ g = 𝟙 _ := by ext x; exact e.symm_apply_apply _
    have hl : g ≫ f = 𝟙 _ := by ext x; exact e.apply_symm_apply _
    exact ⟨Spec.map g, by rw [← Spec.map_comp,hl,Spec.map_id],
      by rw [← Spec.map_comp,hr,Spec.map_id]⟩

lemma spec_closed {R S : CommRingCat.{u}} (f : R ⟶ S) :
    IsClosedImmersion (Spec.map f) ↔ Function.Surjective f := by
  refine ⟨fun h => ?_,IsClosedImmersion.spec_of_surjective f⟩
  obtain ⟨I,e,he⟩ := IsClosedImmersion.Spec_iff.mp h
  obtain ⟨g,hg⟩ := Spec.map_surjective e.hom
  have hi := (spec_bijective g).mp (by rw [hg]; infer_instance)
  rw [← hg, ← Spec.map_comp, Spec.map_injective.eq_iff] at he
  rw [he]
  exact hi.2.comp Ideal.Quotient.mk_surjective

variable {k : Type} [Field k] [Algebra k K]
  {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]

lemma scalar_nil (K : Type u) [Field K] [Algebra k K] (u : B →ₐ[k] C)
    (h : RingHom.ker u.toRingHom ≤ nilradical B) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K K) u).toRingHom ≤
      nilradical (K ⊗[k] B) := by
  intro x hx
  let l := TensorProduct.AlgebraTensorModule.lTensor K K
    (u.toLinearMap.ker.subtype)
  have hmem : x ∈ (TensorProduct.AlgebraTensorModule.lTensor K K u.toLinearMap).ker := hx
  rw [Module.Flat.ker_lTensor_eq] at hmem
  obtain ⟨y,rfl⟩ := hmem
  clear hx
  change l y ∈ _
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | tmul r z =>
    change r ⊗ₜ[k] z.val ∈ _
    have hz : IsNilpotent z.val := h z.property
    let j : B →ₐ[k] K ⊗[k] B := Algebra.TensorProduct.includeRight
    have hj : j z.val ∈ nilradical (K ⊗[k] B) := hz.map j
    have ha := (nilradical (K ⊗[k] B)).mul_mem_left (r ⊗ₜ[k] (1:B)) hj
    simpa [j,Algebra.TensorProduct.tmul_mul_tmul] using ha

lemma scalar_onto (K : Type u) [Field K] [Algebra k K] (u : B →ₐ[k] C)
    (hu : Surjective (Spec.map (CommRingCat.ofHom u.toRingHom)))
    (hf : IsFinite (Spec.map (CommRingCat.ofHom u.toRingHom))) :
    let U := Algebra.TensorProduct.map (AlgHom.id K K) u
    IsFinite (Spec.map (CommRingCat.ofHom U.toRingHom)) ∧
      Surjective (Spec.map (CommRingCat.ofHom U.toRingHom)) := by
  intro U
  let p := Spec.map (CommRingCat.ofHom U.toRingHom)
  have hfin : IsFinite p := by
    rw [IsFinite.SpecMap_iff] at hf ⊢
    exact RingHom.Finite.tensorProductMap (f := AlgHom.id k K) (g := u) (RingHom.Finite.id K) hf
  refine ⟨hfin,⟨?_⟩⟩
  have h : Function.Surjective (PrimeSpectrum.comap u.toRingHom) := hu.surj
  have hd : DenseRange p := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    (scalar_nil K u ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mp h.denseRange))
  intro y
  exact p.isClosedMap.isClosed_range.closure_subset (hd y)

end ring_map

section reflection

variable {k : Type} [Field k] {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]

lemma scalar_iso (K : Type u) [Field K] [Algebra k K] (u : B →ₐ[k] C)
    (h : IsIso (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id K K) u).toRingHom))) :
    IsIso (Spec.map (CommRingCat.ofHom u.toRingHom)) := by
  apply (spec_bijective _).mpr
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective k K u.toLinearMap).mp
    ((spec_bijective _).mp h)

lemma scalar_trivial (K : Type u) [Field K] [Algebra k K]
    (h : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] B))))) :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  have he : Function.Bijective (algebraMap K (K ⊗[k] B)) := (spec_bijective _).mp h
  have heq : LinearMap.lTensor K (Algebra.linearMap k B) =
      ((Algebra.linearMap K (K ⊗[k] B)).restrictScalars k).comp (TensorProduct.rid k K).toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    change x ⊗ₜ[k] algebraMap k B y = algebraMap K (K ⊗[k] B) (y • x)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  apply (spec_bijective _).mpr
  apply (Module.FaithfullyFlat.lTensor_bijective_iff_bijective k K (Algebra.linearMap k B)).mp
  rw [heq]
  exact he.comp (TensorProduct.rid k K).bijective

end reflection

-- A forbidden subgroup or cover over the smaller field would extend to one
-- over the original field. Faithful flatness reflects the isomorphism back.
section final_transfer

lemma ft_linear {A : Type u} [CommRing A] [HopfAlgebra K A]
    (h : IsLinearConnected ((hopfSpec (.of K)).obj (op (.of K A)))) : Algebra.FiniteType K A := by
  have := ((linear_spec _ _).mp h).1
  infer_instance

lemma ss_down {k : Type} [Field k] [Countable k] (K : Type u) [Field K] [Algebra k K]
    (B : Type) [CommRing B] [HopfAlgebra k B]
    (h : IsSemisimple ((hopfSpec (.of K)).obj (op (.of K (K ⊗[k] B))))) :
    IsSemisimple ((hopfSpec (.of k)).obj (op (.of k B))) := by
  have hB := (linear_change k K B).mp h.1
  have := ft_linear hB
  apply ss_from_spec hB
  intro C _ _ X f hX
  obtain ⟨u,rfl⟩ := affine_arrow f
  intro hi hS hN
  have := ft_linear hX
  have hu : Function.Surjective u := (spec_closed (CommRingCat.ofHom u.toAlgHom.toRingHom)).mp hi
  let U := Bialgebra.TensorProduct.map (BialgHom.id K K) u
  let ψ := (hopfSpec (.of K)).map (CommHopfAlgCat.ofHom U).op
  have hi' : IsClosedImmersion ψ.hom.hom.left :=
    (spec_closed (CommRingCat.ofHom U.toAlgHom.toRingHom)).mpr
      (LinearMap.lTensor_surjective K (g := u.toAlgHom.toLinearMap) hu)
  have ht := h.2 _ ψ ((linear_change k K C).mpr hX) hi'
    (move_solvable K hS) (move_normal K u hu hN)
  exact scalar_trivial (B := C) K ht

lemma sc_down {k : Type} [Field k] [Countable k] (K : Type u) [Field K] [Algebra k K]
    (B : Type) [CommRing B] [HopfAlgebra k B]
    (h : IsSimplyConnected ((hopfSpec (.of K)).obj (op (.of K (K ⊗[k] B))))) :
    IsSimplyConnected ((hopfSpec (.of k)).obj (op (.of k B))) := by
  apply sc_from_spec
  intro C _ _ X f hX
  obtain ⟨u,rfl⟩ := affine_arrow f
  intro hf hs hc
  have := ft_linear hX
  let U := Bialgebra.TensorProduct.map (BialgHom.id K K) u
  let ψ := (hopfSpec (.of K)).map (CommHopfAlgCat.ofHom U).op
  obtain ⟨hf',hs'⟩ := scalar_onto K u.toAlgHom hs hf
  have ht := h _ ψ ((linear_change k K C).mpr hX) hf' hs' (move_central K u hc)
  exact scalar_iso K u.toAlgHom ht

end final_transfer

-- Only the point cocycle needs to descend. Include its finite support and all
-- coordinates of its finitely many values in the chosen algebraic closure.
section move_cocycle

lemma image_twist {H : KGroup K} (f : G ⟶ H) (t : geometricPoint K ⟶ geometricPoint K) (x : geometricPoint K ⟶ G.X) :
    imageOnPoints f _ (t ≫ x) = t ≫ imageOnPoints f _ x :=
  Category.assoc (t) x f.hom.hom

lemma image_inv {H : KGroup K} (e : G ≅ H) (x : geometricPoint K ⟶ G.X) :
    imageOnPoints e.inv _ (imageOnPoints e.hom _ x) = x := by
  change (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = x
  rw [Category.assoc,show e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 G.X from
    (Grp.forget _).mapIso e |>.hom_inv_id,Category.comp_id]

lemma preimage_solution {H : KGroup K} (e : G ≅ H) (c : Galois K → (geometricPoint K ⟶ G.X))
    : let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
      (∃ b : geometricPoint K ⟶ H.X,
      ∀ σ : Galois K, imageOnPoints e.hom _ (c σ) * (twist σ ≫ b) = b) →
    ∃ b : geometricPoint K ⟶ G.X, ∀ σ, c σ * (twist σ ≫ b) = b := by
  intro twist h
  obtain ⟨b,hb⟩ := h
  refine ⟨imageOnPoints e.inv _ b, fun σ => ?_⟩
  have he := congrArg (imageOnPoints e.inv (geometricPoint K)) (hb σ)
  rwa [map_mul, image_inv, image_twist] at he

lemma finite_values [PerfectField K] {X : Type u} (c : Galois K → X)
    (s : Finset (AlgebraicClosure K)) (hs : ∀ σ τ : Galois K,
        (∀ t ∈ s, σ t = τ t) → c σ = c τ) : (Set.range c).Finite := by
  let E := FiniteGaloisIntermediateField.adjoin K (s : Set (AlgebraicClosure K))
  let q : Galois K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hq : Function.Surjective q := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
  obtain ⟨r,hr⟩ := hq.hasRightInverse
  apply (Set.finite_range (c ∘ r)).subset
  rintro _ ⟨σ,rfl⟩
  refine ⟨q σ, hs _ _ ?_⟩
  intro t ht
  let x : E := ⟨t, FiniteGaloisIntermediateField.subset_adjoin K _ ht⟩
  have he (τ : Galois K) : ((q τ) x : AlgebraicClosure K) = τ t :=
    AlgEquiv.restrictNormalHom_apply E.toIntermediateField τ x
  rw [← he, ← he σ,hr]

variable {k : Type} [Field k]

lemma lift_solution {H : KGroup k}
    (twist : Galois K → (geometricPoint K ⟶ geometricPoint K))
    (t : Galois k → (geometricPoint k ⟶ geometricPoint k))
    (π : Galois K →* Galois k) (hp : Function.Surjective π)
    (j : AlgebraicClosure k →+* AlgebraicClosure K)
    (hj : ∀ σ x, j (π σ x) = σ (j x))
    (φ : (geometricPoint k ⟶ H.X) →* (geometricPoint K ⟶ G.X))
    (hi : Function.Injective φ) (he : ∀ σ b, φ (t (π σ) ≫ b) = twist σ ≫ φ b)
    (c : Galois K → (geometricPoint K ⟶ G.X))
    (s : Finset (AlgebraicClosure K)) (hs : ∀ σ τ : Galois K,
        (∀ t ∈ s, σ t = τ t) → c σ = c τ)
    (hc : ∀ σ τ, c (σ * τ) = c σ * (twist σ ≫ c τ))
    (ht : ∀ t ∈ s, t ∈ Set.range j) (hm : ∀ σ, c σ ∈ φ.range)
    (kill : ∀ d : Galois k → (geometricPoint k ⟶ H.X),
      (∃ s : Finset (AlgebraicClosure k), ∀ σ τ : Galois k,
        (∀ t ∈ s, σ t = τ t) → d σ = d τ) →
      (∀ σ τ, d (σ * τ) = d σ * (t σ ≫ d τ)) →
      ∃ b : geometricPoint k ⟶ H.X, ∀ σ, d σ * (t σ ≫ b) = b) :
    ∃ b : geometricPoint K ⟶ G.X, ∀ σ, c σ * (twist σ ≫ b) = b := by
  classical
  obtain ⟨r,hr⟩ := hp.hasRightInverse
  choose u hu using fun t : ↥s => ht t t.property
  let T : Finset (AlgebraicClosure k) := Finset.univ.image u
  have hv (σ τ : Galois K) (h : ∀ x ∈ T, π σ x = π τ x) : c σ = c τ := by
    apply hs
    intro t ht'
    let w : ↥s := ⟨t,ht'⟩
    have hw : j (u w) = t := hu w
    rw [← hw, ← hj, ← hj, h _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))]
  choose d hd using fun τ => (show ∃ b, φ b = c (r τ) from hm (r τ))
  have hφ (σ : Galois K) : φ (d (π σ)) = c σ :=
    (hd _).trans (hv _ _ (fun _ _ => by rw [hr]))
  have hT (σ τ : Galois k) (h : ∀ x ∈ T, σ x = τ x) : d σ = d τ := by
    apply hi
    rw [hd,hd]
    apply hv
    rwa [hr,hr]
  have hmul (σ τ : Galois k) : d (σ * τ) = d σ * (t σ ≫ d τ) := by
    obtain ⟨σ,rfl⟩ := hp σ
    obtain ⟨τ,rfl⟩ := hp τ
    apply hi
    rw [← map_mul,hφ,map_mul, he, hφ, hφ, hc]
  obtain ⟨b,hb⟩ := kill d ⟨T,hT⟩ hmul
  refine ⟨φ b, fun σ => ?_⟩
  rw [← hφ, ← he, ← map_mul, hb]

end move_cocycle

section embed
variable {k : Type} [Field k] [Algebra k K] {B : Type} [CommRing B] [HopfAlgebra k B]
  {A : Type u} [CommRing A] [HopfAlgebra K A]

lemma point_twist (σ : Galois K)
    (p : (A →ₐ[K] AlgebraicClosure K) ≃
      (geometricPoint K ⟶ ((hopfSpec (.of K)).obj (op (.of K A))).X))
    (hp : ∀ f, (p f).left = Spec.map (CommRingCat.ofHom f.toRingHom)) (f : A →ₐ[K] AlgebraicClosure K) :
    let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
    twist σ ≫ p f = p (σ.toAlgHom.comp f) := by
  intro twist
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ (p f).left = _
  rw [hp,hp]
  exact (Spec.map_comp (CommRingCat.ofHom f.toRingHom)
    (CommRingCat.ofHom σ.toAlgHom.toRingHom)).symm

lemma ext_twist (σ : Galois K)
    (p : (B →ₐ[k] AlgebraicClosure K) ≃
      (geometricPoint K ⟶ ((hopfSpec (.of K)).obj (op (.of K (K ⊗[k] B)))).X))
    (hp : ∀ f, (p f).left =
      Spec.map (CommRingCat.ofHom ((AlgHom.liftEquiv k K B (AlgebraicClosure K)) f).toRingHom))
    (f : B →ₐ[k] AlgebraicClosure K) :
    let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
    twist σ ≫ p f = p ((σ.toAlgHom.restrictScalars k).comp f) := by
  intro twist
  let E := AlgHom.liftEquiv k K B (AlgebraicClosure K)
  have he : E ((σ.toAlgHom.restrictScalars k).comp f) = σ.toAlgHom.comp (E f) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [E]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ (p f).left = _
  rw [hp,hp,he]
  exact (Spec.map_comp (CommRingCat.ofHom (E f).toRingHom)
    (CommRingCat.ofHom σ.toAlgHom.toRingHom)).symm

lemma point_change (F : K ⊗[k] B ≃ₐc[K] A)
    (r : (A →ₐ[K] AlgebraicClosure K) ≃
      (geometricPoint K ⟶ ((hopfSpec (.of K)).obj (op (.of K A))).X))
    (hr : ∀ f, (r f).left = Spec.map (CommRingCat.ofHom f.toRingHom))
    (p : (B →ₐ[k] AlgebraicClosure K) ≃
      (geometricPoint K ⟶ ((hopfSpec (.of K)).obj (op (.of K (K ⊗[k] B)))).X))
    (hp : ∀ f, (p f).left =
      Spec.map (CommRingCat.ofHom ((AlgHom.liftEquiv k K B (AlgebraicClosure K)) f).toRingHom))
    (f : A →ₐ[K] AlgebraicClosure K) :
    let e := (hopfSpec (.of K)).mapIso (CommHopfAlgCat.isoMk F).op
    ∀ g : B →ₐ[k] AlgebraicClosure K, (∀ x, g x = f (F (1 ⊗ₜ[k] x))) →
      imageOnPoints e.hom (geometricPoint K) (r f) = p g := by
  intro e g hg
  have he : (AlgHom.liftEquiv k K B (AlgebraicClosure K)) g = f.comp F.toAlgEquiv.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · ext
    · apply AlgHom.ext
      intro x
      change (AlgHom.liftEquiv k K B (AlgebraicClosure K)) g ((1:K) ⊗ₜ[k] x) = f (F (1 ⊗ₜ[k] x))
      simp [hg]
  apply Over.OverMorphism.ext
  change (r f).left ≫ Spec.map (CommRingCat.ofHom F.toAlgEquiv.toAlgHom.toRingHom) = _
  rw [hp,hr,he]
  exact (Spec.map_comp (CommRingCat.ofHom F.toAlgEquiv.toAlgHom.toRingHom)
    (CommRingCat.ofHom f.toRingHom)).symm

lemma embed_points {I : Type}
    (F : K ⊗[k] B ≃ₐc[K] A) (w : Module.Basis I k B)
    (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure K) (π : Galois K →* Galois k)
    (hπ : ∀ σ x, j (π σ x) = σ (j x))
    (r : (A →ₐ[K] AlgebraicClosure K) ≃
      (geometricPoint K ⟶ ((hopfSpec (.of K)).obj (op (.of K A))).X))
    (hr : ∀ f, (r f).left = Spec.map (CommRingCat.ofHom f.toRingHom)) :
    let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
    let t : Galois k → (geometricPoint k ⟶ geometricPoint k) :=
      fun σ => (algSpec (.of k)).map (CommAlgCat.ofHom σ.toAlgHom).op
    let X := (hopfSpec (.of K)).obj (op (.of K A))
    let Y := (hopfSpec (.of k)).obj (op (.of k B))
    let Z := (hopfSpec (.of K)).obj (op (.of K (K ⊗[k] B)))
    let e := (hopfSpec (.of K)).mapIso (CommHopfAlgCat.isoMk F).op
    ∃ φ : (geometricPoint k ⟶ Y.X) →* (geometricPoint K ⟶ Z.X), Function.Injective φ ∧
      (∀ σ b, φ (t (π σ) ≫ b) = twist σ ≫ φ b) ∧
      ∀ x : geometricPoint K ⟶ X.X,
        (∀ i, r.symm x (F (1 ⊗ₜ[k] w i)) ∈ Set.range j) →
        imageOnPoints e.hom _ x ∈ φ.range := by
  intro twist t X Y Z e
  obtain ⟨p,hp,hpm⟩ := ext_points k K B (AlgebraicClosure K)
  obtain ⟨q,hq,hqm⟩ := std_points k B (AlgebraicClosure k)
  obtain ⟨φ,hφ⟩ := scalar_points q p hqm hpm j
  refine ⟨φ,scalar_injective q p j j.injective φ hφ,?_,?_⟩
  · intro σ x
    obtain ⟨g,rfl⟩ := q.surjective x
    have hqσ : t (π σ) ≫ q g = q ((π σ).toAlgHom.comp g) := point_twist (π σ) q hq g
    have hpσ : twist σ ≫ p (j.comp g) = p ((σ.toAlgHom.restrictScalars k).comp (j.comp g)) :=
      ext_twist σ p hp _
    erw [hqσ,hφ,hφ,hpσ]
    exact congrArg p (AlgHom.ext (fun x => hπ σ (g x)))
  · intro x hx
    obtain ⟨f,rfl⟩ := r.surjective x
    rw [r.symm_apply_apply] at hx
    let g := ((f.comp F.toAlgEquiv.toAlgHom).restrictScalars k).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := B))
    have hg (i) : g (w i) ∈ j.range := hx i
    have ha : Submodule.span k (Set.range w) ≤ j.range.toSubmodule.comap g.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hg i)
    rw [w.span_eq] at ha
    let d := g.codRestrict j.range (fun x => ha (show x ∈ (⊤ : Submodule k B) from trivial))
    let a := AlgEquiv.ofInjective j j.injective
    let b := a.symm.toAlgHom.comp d
    refine ⟨q b, (hφ _).trans (point_change F r hr p hp f _ ?_).symm⟩
    intro y
    exact congrArg Subtype.val (a.apply_symm_apply (d y))

end embed

-- Assemble the countable model of the group and its cocycle simultaneously.
section goal_transfer
open Module Bialgebra CoalgebraStruct

set_option maxHeartbeats 1600000 in
lemma kill_affine [PerfectField K] [Infinite K] (hK : CohomologicalDimensionAtMostTwo K)
    (A : Type u) [CommRing A] [HopfAlgebra K A]
    (kill : ∀ (k : Type) [Field k] [PerfectField k] [Countable k] [Infinite k],
      let twist : Galois k → (geometricPoint k ⟶ geometricPoint k) :=
        fun σ => (algSpec (.of k)).map (CommAlgCat.ofHom σ.toAlgHom).op
      CohomologicalDimensionAtMostTwo k →
      ∀ (H : KGroup k), IsSemisimple H → IsSimplyConnected H →
      ∀ d : Galois k → (geometricPoint k ⟶ H.X),
      (∃ s : Finset (AlgebraicClosure k), ∀ σ τ : Galois k,
        (∀ t ∈ s, σ t = τ t) → d σ = d τ) →
      (∀ σ τ, d (σ * τ) = d σ * (twist σ ≫ d τ)) →
      ∃ b : geometricPoint k ⟶ H.X, ∀ σ, d σ * (twist σ ≫ b) = b) :
    let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
    let X := (hopfSpec (.of K)).obj (op (.of K A))
    IsSemisimple X → IsSimplyConnected X →
    ∀ c : Galois K → (geometricPoint K ⟶ X.X),
      (∃ s : Finset (AlgebraicClosure K), ∀ σ τ : Galois K,
        (∀ t ∈ s, σ t = τ t) → c σ = c τ) →
      (∀ σ τ, c (σ * τ) = c σ * (twist σ ≫ c τ)) →
      ∃ b : geometricPoint K ⟶ X.X, ∀ σ, c σ * (twist σ ≫ b) = b := by
  intro twist X hX hsc c hdep hc
  obtain ⟨s,hs⟩ := hdep
  have := ft_linear hX.1
  obtain ⟨I,_,⟨b⟩⟩ := affine_basis K A
  obtain ⟨S,hS,h1,hm,hΔ,hν,hε⟩ := coeff_seed b (comulAlgHom K A)
    (HopfAlgebra.antipodeAlgHom K A) (counitAlgHom K A)
  obtain ⟨r,hr,_⟩ := std_points K A (AlgebraicClosure K)
  have : Finite (Set.range c) := (finite_values c s hs).to_subtype
  let a : ↥(Set.range c) × I → AlgebraicClosure K := fun t => r.symm t.1.val (b t.2)
  let n := Infinite.natEmbedding K
  obtain ⟨k,_,_,i,j,π,_,hk,hfield,hpoints,hj,hp,hπ⟩ := countable_field hK
    _ (hS.union (Set.countable_range n)) _ (s.countable_toSet.union (Set.countable_range a))
  have ki : Infinite k := by
    choose f hf using fun m => (show ∃ x, i x = n m from hfield (Or.inr ⟨m,rfl⟩))
    exact Infinite.of_injective f (fun x y h => n.injective <| by rw [← hf, ← hf, h])
  let _ : Algebra k K := i.toAlgebra
  let _ : Algebra k A := Algebra.compHom A i
  let _ : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsub : S ⊆ Set.range (algebraMap k K) := fun y hy => hfield (Or.inl hy)
  obtain ⟨B,_,_,F,w,hw⟩ := model_hopf b (fun x => hsub (h1 x))
    (fun x y z => hsub (hm x y z)) (fun x y => hsub (hΔ x y))
    (fun x y => hsub (hν x y)) (fun x => hsub (hε x))
  let J : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := { j with commutes' := hj }
  let e := (hopfSpec (.of K)).mapIso (CommHopfAlgCat.isoMk F).op
  have hY := ss_down K B (ss_iso e.symm hX)
  have hY' := sc_down K B (sc_iso e.symm hsc)
  obtain ⟨φ,hi,he,hrange⟩ := embed_points F w J π hπ r hr
  apply preimage_solution e c
  let t : Galois k → (geometricPoint k ⟶ geometricPoint k) :=
    fun σ => (algSpec (.of k)).map (CommAlgCat.ofHom σ.toAlgHom).op
  apply lift_solution twist t π hp j hπ φ hi he
    (fun σ => imageOnPoints e.hom _ (c σ)) s
    (fun σ τ h => congrArg _ (hs σ τ h)) _ (fun t ht => hpoints (Or.inl ht)) _ (kill k hk _ hY hY')
  · intro σ τ
    rw [hc,map_mul,image_twist]
  · intro σ
    apply hrange
    intro m
    rw [hw]
    exact hpoints (Or.inr ⟨(⟨c σ,⟨σ,rfl⟩⟩,m),rfl⟩)

lemma infinite_section [PerfectField K] [Infinite K] (hK : CohomologicalDimensionAtMostTwo K)
    (hG : IsSemisimple G) (hsc : IsSimplyConnected G) (ht : IsTorsor G Y a)
    (kill : ∀ (k : Type) [Field k] [PerfectField k] [Countable k] [Infinite k],
      let twist : Galois k → (geometricPoint k ⟶ geometricPoint k) :=
        fun σ => (algSpec (.of k)).map (CommAlgCat.ofHom σ.toAlgHom).op
      CohomologicalDimensionAtMostTwo k →
      ∀ (H : KGroup k), IsSemisimple H → IsSimplyConnected H →
      ∀ d : Galois k → (geometricPoint k ⟶ H.X),
      (∃ s : Finset (AlgebraicClosure k), ∀ σ τ : Galois k,
        (∀ t ∈ s, σ t = τ t) → d σ = d τ) →
      (∀ σ τ, d (σ * τ) = d σ * (twist σ ≫ d τ)) →
      ∃ b : geometricPoint k ⟶ H.X, ∀ σ, d σ * (twist σ ≫ b) = b) :
    Nonempty (Over.mk (𝟙 (FieldSpec K)) ⟶ Y) := by
  obtain ⟨A,_,_,⟨e⟩⟩ := affine_rep hG.1
  apply torsor_section ht
  intro c hf hc
  obtain ⟨s,hs⟩ := hf
  apply preimage_solution e.symm c
  apply kill_affine hK A kill (ss_iso e hG) (sc_iso e hsc)
    (fun σ => imageOnPoints e.inv _ (c σ))
    ⟨s,fun σ τ h => congrArg _ (hs σ τ h)⟩
  intro σ τ
  erw [hc,map_mul,image_twist]

end goal_transfer

-- Choose a minimal subgroup over which the cocycle still fails to split. Modulo
-- a maximal normal subgroup one obtains a simple quotient, with solutions on the
-- preimages of every proper subgroup.
section simple

lemma simple_factor (H : Type u) [Group H] [Finite H] [Nontrivial H] :
    ∃ N : Subgroup H, ∃ _ : N.Normal, IsSimpleGroup (H ⧸ N) := by
  let S : Set (Subgroup H) := {N | N.Normal ∧ N ≠ ⊤}
  have hS : S.Nonempty := ⟨⊥, inferInstance, bot_ne_top⟩
  obtain ⟨N, ⟨hn, ht⟩, hN⟩ := S.toFinite.exists_maximal hS
  let π := QuotientGroup.mk' N
  have hp : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hbot : (⊥ : Subgroup (H ⧸ N)).comap π = N := QuotientGroup.ker_mk' N
  have htop : (⊤ : Subgroup (H ⧸ N)).comap π = ⊤ := by ext; simp
  refine ⟨N, hn, (isSimpleGroup_iff _).mpr ⟨QuotientGroup.nontrivial_iff.mpr ht, ?_⟩⟩
  intro J hJ
  by_cases e : J = ⊤
  · exact Or.inr e
  left
  have hj : J.comap π ∈ S := ⟨inferInstance, fun he =>
    e (Subgroup.comap_injective hp (he.trans htop.symm))⟩
  apply le_bot_iff.mp
  apply (Subgroup.comap_le_comap_of_surjective hp).mp
  rw [hbot]
  apply hN hj
  exact hbot.ge.trans ((Subgroup.comap_le_comap_of_surjective hp).mpr bot_le)

lemma fixed_simple {Γ Q X : Type u} [Group Γ] [Group Q] [Finite Q]
    (q : Γ →* Q) (hq : Function.Surjective q) (P : Γ → X → Prop)
    (base : ∃ x, ∀ g, q g = 1 → P g x)
    (bad : ¬ ∃ x, ∀ g, P g x) :
    ∃ (H : Subgroup Q) (N : Subgroup H) (_ : N.Normal), IsSimpleGroup (H ⧸ N) ∧
      let π := (QuotientGroup.mk' N).comp (q.subgroupComap H)
      Function.Surjective π ∧
      (∀ J : Subgroup (H ⧸ N), J ≠ ⊤ → ∃ x, ∀ g : H.comap q, π g ∈ J → P g x) ∧
      ¬ ∃ x, ∀ g : H.comap q, P g x := by
  let S : Set (Subgroup Q) := {H | ¬ ∃ x, ∀ g : H.comap q, P g x}
  have hS : S.Nonempty := by
    refine ⟨⊤, ?_⟩
    rintro ⟨x,hx⟩
    exact bad ⟨x, fun g => hx ⟨g, trivial⟩⟩
  obtain ⟨H, hb, hH⟩ := S.toFinite.exists_minimal hS
  have hn : H ≠ ⊥ := by
    rintro rfl
    obtain ⟨x, hx⟩ := base
    exact hb ⟨x, fun g => hx g g.property⟩
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨N,hN,hs⟩ := simple_factor H
  let p := QuotientGroup.mk' N
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective N
  have hr : Function.Surjective (q.subgroupComap H) := by
    rintro ⟨v,hv⟩
    obtain ⟨g, rfl⟩ := hq v
    exact ⟨⟨g,hv⟩, rfl⟩
  refine ⟨H,N,hN,hs,hp.comp hr,?_,hb⟩
  intro J hJ
  let W := (J.comap p).map H.subtype
  have hW : W ∉ S := by
    intro hw
    have hle : H ≤ W := hH hw (Subgroup.map_subtype_le _)
    apply hJ
    apply top_unique
    intro t _
    obtain ⟨g, rfl⟩ := hp t
    obtain ⟨k,hk,he⟩ := hle g.property
    have : k = g := Subtype.ext he
    subst k
    exact hk
  obtain ⟨x,hx⟩ := not_not.mp hW
  exact ⟨x, fun g hg => hx ⟨g, ⟨q.subgroupComap H g, hg, rfl⟩⟩⟩

-- Translate a cocycle by a local solution to make the corresponding restriction
-- trivial. The stabilizer of a candidate solution is a subgroup.
lemma twist_one :
    let twist : Galois K → (geometricPoint K ⟶ geometricPoint K) :=
      fun σ => (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op
    twist (1 : Galois K) = 𝟙 _ := by
  intro twist
  apply Over.OverMorphism.ext
  change Spec.map _ = 𝟙 (Spec (.of (AlgebraicClosure K)))
  rw [← Spec.map_id]
  apply congrArg Spec.map
  ext
  rfl

variable {U : Subgroup (Galois K)} {Q : Type u} [Group Q] {π : U →* Q}

variable (twist : Galois K → (geometricPoint K ⟶ geometricPoint K))
    (hm : ∀ σ τ, twist (σ * τ) = twist σ ≫ twist τ)
    (h1 : twist 1 = 𝟙 _)

include hm in
lemma translate (c : U → (geometricPoint K ⟶ G.X))
    (hc : ∀ σ τ, c (σ * τ) = c σ * (twist σ.val ≫ c τ))
    (x : geometricPoint K ⟶ G.X) :
    ∃ d : U → (geometricPoint K ⟶ G.X),
      (∀ σ τ, d (σ * τ) = d σ * (twist σ.val ≫ d τ)) ∧
      (∀ σ b, d σ * (twist σ.val ≫ b) = b ↔
        c σ * (twist σ.val ≫ (x * b)) = x * b) ∧
      (∀ σ, d σ = 1 ↔ c σ * (twist σ.val ≫ x) = x) := by
  let d (σ : U) := x⁻¹ * (c σ * (twist σ.val ≫ x))
  refine ⟨d,?_,?_,?_⟩
  · intro σ τ
    simp only [d, hc, Subgroup.coe_mul, hm, Category.assoc, MonObj.comp_mul, GrpObj.comp_inv]
    group
  · intro σ b
    rw [MonObj.comp_mul]
    unfold d
    rw [mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul]
  · intro σ
    unfold d
    rw [inv_mul_eq_iff_eq_mul,mul_one]

include hm h1 in
lemma fixed_group (c : U → (geometricPoint K ⟶ G.X))
    (hc : ∀ σ τ, c (σ * τ) = c σ * (twist σ.val ≫ c τ))
    (x : geometricPoint K ⟶ G.X) :
    ∃ S : Subgroup U, ∀ σ : U, σ ∈ S ↔ c σ * (twist σ.val ≫ x) = x := by
  obtain ⟨d,hd,_,he⟩ := translate twist hm c hc x
  have h1 : d 1 = 1 := by
    have h := hd 1 1
    rw [one_mul, Subgroup.coe_one, h1, Category.id_comp] at h
    exact (mul_left_cancel ((mul_one (d 1)).trans h)).symm
  let S : Subgroup U :=
    { carrier := {σ | d σ = 1}
      one_mem' := h1
      mul_mem' := by
        intro σ τ hs ht
        change d (σ * τ) = 1
        rw [hd, show d σ = 1 from hs, show d τ = 1 from ht, MonObj.comp_one, one_mul]
      inv_mem' := by
        intro σ hs
        have h := hd σ⁻¹ σ
        rw [inv_mul_cancel, h1, show d σ = 1 from hs, MonObj.comp_one, mul_one] at h
        exact h.symm }
  exact ⟨S,he⟩

-- The powers of a generator produce the successive factors in the norm.
lemma fixed_all (S : Subgroup U) (hk : π.ker ≤ S) (ht : S.map π = ⊤) :
    ∀ σ : U, σ ∈ S := by
  intro σ
  obtain ⟨τ,hτ,he⟩ := (show π σ ∈ S.map π by rw [ht]; trivial)
  have h : τ⁻¹ * σ ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  simpa using S.mul_mem hτ (hk h)

include hm h1 in
lemma prime_case [Finite Q] [IsSimpleGroup Q]
    (hcy : IsCyclic Q) (hp : Function.Surjective π)
    (c : U → (geometricPoint K ⟶ G.X))
    (hc : ∀ σ τ, c (σ * τ) = c σ * (twist σ.val ≫ c τ))
    (hl : ∀ J : Subgroup Q, J ≠ ⊤ → ∃ x, ∀ σ : U, π σ ∈ J → c σ * (twist σ.val ≫ x) = x)
    (test : Nat.Prime (Nat.card Q) →
      ∀ σ : U, Subgroup.zpowers (π σ) = ⊤ →
      ∀ a : geometricPoint K ⟶ G.X, (∀ τ : U, π τ = 1 → twist τ.val ≫ a = a) →
        ((List.range (Nat.card Q)).map (fun i => twist (σ.val ^ i) ≫ a)).prod = 1 →
        ∃ b : geometricPoint K ⟶ G.X, (∀ τ : U, π τ = 1 → twist τ.val ≫ b = b) ∧
          a * (twist σ.val ≫ b) = b) :
    ∃ b, ∀ σ : U, c σ * (twist σ.val ≫ b) = b := by
  have hprime : Nat.Prime (Nat.card Q) := by
    let _ := IsCyclic.commGroup (α := Q)
    exact IsSimpleGroup.prime_card
  obtain ⟨s,hs⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcy
  obtain ⟨σ,rfl⟩ := hp s
  obtain ⟨x,hx⟩ := hl ⊥ bot_ne_top
  obtain ⟨d,hd,hb,he⟩ := translate twist hm c hc x
  have hk (τ : U) (ht : π τ = 1) : d τ = 1 := (he τ).mpr (hx _ ht)
  have hinv (τ : U) (ht : π τ = 1) : twist τ.val ≫ d σ = d σ := by
    have h := hd τ σ
    rw [hk _ ht,one_mul] at h
    have hv : π (σ⁻¹ * (τ * σ)) = 1 := by rw [map_mul,map_inv,map_mul,ht,one_mul,inv_mul_cancel]
    have hw := hd σ (σ⁻¹ * (τ * σ))
    rw [mul_inv_cancel_left,hk _ hv,MonObj.comp_one,mul_one] at hw
    exact h.symm.trans hw
  have hn (m : ℕ) : ((List.range m).map (fun i => twist (σ.val ^ i) ≫ d σ)).prod = d (σ ^ m) := by
    induction m with
    | zero => rw [pow_zero,hk 1 (map_one π)]; rfl
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.prod_append,List.map_singleton,
        List.prod_singleton, ih, pow_succ, hd, Subgroup.coe_pow]
  have hm₀ := hm
  obtain ⟨b,hb',hm⟩ := test hprime σ hs (d σ) hinv (by
    rw [hn]; apply hk; rw [map_pow]; exact pow_card_eq_one')
  obtain ⟨S,hS⟩ := fixed_group twist hm₀ h1 d hd b
  have h₀ : π.ker ≤ S := by
    intro τ hτ
    exact (hS τ).mpr (by rw [hk τ hτ, one_mul, hb' τ hτ])
  have htop : S.map π = ⊤ :=
    top_unique (hs.ge.trans (Subgroup.zpowers_le.mpr (Subgroup.mem_map_of_mem π ((hS _).mpr hm))))
  exact ⟨x*b,fun τ => (hb _ _).mp ((hS _).mp (fixed_all S h₀ htop τ))⟩

-- The maximal subgroup and an element outside it generate the simple quotient.
-- A factorization of the cyclic solution provides a point fixed by both.
include hm h1 in
lemma glue_case (hcy : ¬ IsCyclic Q) (hp : Function.Surjective π)
    (c : U → (geometricPoint K ⟶ G.X))
    (hc : ∀ σ τ, c (σ * τ) = c σ * (twist σ.val ≫ c τ))
    (hl : ∀ J : Subgroup Q, J ≠ ⊤ → ∃ x, ∀ σ : U, π σ ∈ J → c σ * (twist σ.val ≫ x) = x)
    (test : ∃ J : Subgroup Q, IsCoatom J ∧ ∃ s : Q, s ∉ J ∧
      ∀ d : U → (geometricPoint K ⟶ G.X),
        (∀ σ τ, d (σ * τ) = d σ * (twist σ.val ≫ d τ)) →
        (∀ σ, π σ ∈ J → d σ = 1) →
        (∀ T : Subgroup Q, T ≠ ⊤ → ∃ b, ∀ σ : U, π σ ∈ T → d σ * (twist σ.val ≫ b) = b) →
        ∀ z : geometricPoint K ⟶ G.X,
          (∀ σ : U, π σ ∈ Subgroup.zpowers s → d σ * (twist σ.val ≫ z) = z) →
          ∃ b e : geometricPoint K ⟶ G.X,
            (∀ σ : U, π σ ∈ J → twist σ.val ≫ b = b) ∧
            (∀ σ : U, π σ ∈ Subgroup.zpowers s → twist σ.val ≫ e = e) ∧ z = b * e) :
    ∃ b, ∀ σ : U, c σ * (twist σ.val ≫ b) = b := by
  obtain ⟨J,hJ,s,hs,ht⟩ := test
  obtain ⟨x,hx⟩ := hl J hJ.1
  obtain ⟨d,hd,hb,he⟩ := translate twist hm c hc x
  have ht1 := h1
  have h1 (σ : U) (hσ : π σ ∈ J) : d σ = 1 := (he σ).mpr (hx σ hσ)
  have hloc (T : Subgroup Q) (hT : T ≠ ⊤) : ∃ b, ∀ σ : U, π σ ∈ T →
      d σ * (twist σ.val ≫ b) = b := by
    obtain ⟨y,hy⟩ := hl T hT
    exact ⟨x⁻¹*y,fun σ hσ => (hb σ _).mpr (by rw [mul_inv_cancel_left,hy σ hσ])⟩
  have hz : Subgroup.zpowers s ≠ ⊤ :=
    fun h => hcy (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨s,h⟩)
  obtain ⟨z,hz'⟩ := hloc _ hz
  obtain ⟨b,e,hb',he',rfl⟩ := ht d hd h1 hloc z hz'
  obtain ⟨S,hS⟩ := fixed_group twist hm ht1 d hd b
  have hle (σ : U) (hh : π σ ∈ J) : σ ∈ S :=
    (hS _).mpr (by rw [h1 _ hh,one_mul,hb' _ hh])
  have hker : π.ker ≤ S := by
    intro τ hτ
    exact hle _ (by rw [show π τ = 1 from hτ]; exact J.one_mem)
  have htop : S.map π = ⊤ := by
    apply hJ.2
    apply lt_of_le_not_ge
    · intro t htJ
      obtain ⟨g,rfl⟩ := hp t
      exact ⟨g,hle g htJ,rfl⟩
    · intro hle'
      obtain ⟨g,rfl⟩ := hp s
      apply hs
      refine hle' ⟨g,(hS _).mpr ?_,rfl⟩
      have hg := Subgroup.mem_zpowers (π g)
      have hu := hz' g hg
      rw [MonObj.comp_mul, he' _ hg, ← mul_assoc] at hu
      exact mul_right_cancel hu
  exact ⟨x*b,fun τ => (hb _ _).mp ((hS _).mp (fixed_all S hker htop τ))⟩

end simple

lemma solve_small (pr : H1) (gl : H2) : ∀ (k : Type) [Field k] [PerfectField k] [Countable k] [Infinite k],
      let twist : Galois k → (geometricPoint k ⟶ geometricPoint k) :=
        fun σ => (algSpec (.of k)).map (CommAlgCat.ofHom σ.toAlgHom).op
      CohomologicalDimensionAtMostTwo k →
      ∀ (H : KGroup k), IsSemisimple H → IsSimplyConnected H →
      ∀ d : Galois k → (geometricPoint k ⟶ H.X),
      (∃ s : Finset (AlgebraicClosure k), ∀ σ τ : Galois k,
        (∀ t ∈ s, σ t = τ t) → d σ = d τ) →
      (∀ σ τ, d (σ * τ) = d σ * (twist σ ≫ d τ)) →
      ∃ b : geometricPoint k ⟶ H.X, ∀ σ, d σ * (twist σ ≫ b) = b := by
  intro k _ _ _ _ twist hK G hG hsc c hdep hc
  obtain ⟨s,hs⟩ := hdep
  let E := FiniteGaloisIntermediateField.adjoin k (s : Set (AlgebraicClosure k))
  let q : Galois k →* Gal(E/k) := AlgEquiv.restrictNormalHom E
  have hq : Function.Surjective q := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure k)
  have ht1 : twist 1 = 𝟙 _ := twist_one
  have htm (σ τ) : twist (σ * τ) = twist σ ≫ twist τ := twist_mul σ τ
  have h1 : c 1 = 1 := by
    have h := hc 1 1
    rw [one_mul, ht1, Category.id_comp] at h
    exact (mul_left_cancel ((mul_one (c 1)).trans h)).symm
  have hbase (g : Galois k) (hg : q g = 1) : c g * (twist g ≫ 1) = 1 := by
    rw [MonObj.comp_one, mul_one]
    refine (hs g 1 ?_).trans h1
    intro t ht
    let x : E := ⟨t, FiniteGaloisIntermediateField.subset_adjoin k _ ht⟩
    have hx : ((q g) x : AlgebraicClosure k) = g x := AlgEquiv.restrictNormalHom_apply E.toIntermediateField g x
    rw [hg] at hx
    exact hx.symm
  by_contra hbad
  obtain ⟨H,N,hn,hs',hp,hl,hb⟩ := fixed_simple q hq
    (fun σ b => c σ * (twist σ ≫ b) = b) ⟨1,hbase⟩ hbad
  let U := H.comap q
  let d (σ : U) := c σ.val
  have hd (σ τ : U) : d (σ * τ) = d σ * (twist σ.val ≫ d τ) := hc _ _
  apply hb
  by_cases hcy : IsCyclic (H ⧸ N)
  · exact prime_case twist htm ht1 hcy hp d hd hl (pr k hK G hG hsc E H N)
  · exact glue_case twist htm ht1 hcy hp d hd hl (gl k hK G hG hsc E H N hs' hcy)

theorem main : H1 → H2 → type_of% @OMA.S_wp_serre_s_conjecture_ii.main := by
  intro pr gl K _ _ hK G hG hsc Y a ht
  cases finite_or_infinite K with
  | inl h =>
    let _ := Fintype.ofFinite K
    exact finite_field hG.1 ht
  | inr h => exact infinite_section hK hG hsc ht (solve_small pr gl)

end

end OMA.R_wp_serre_s_conjecture_ii_R1
