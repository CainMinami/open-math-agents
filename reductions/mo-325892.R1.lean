import OMAStatements.S_mo_325892

-- Reduction mo-325892.R1 of Do the values of the global dimension constitute an interval?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_325892_R1

-- The arrow ordering and move to the end argument follow the public work of
-- @izislesar on this problem. The modules below are left modules, so arrow
-- ideals are grouped by the last arrow of a path.
-- The proof separates three tasks. The finite complement question is needed
-- only on cyclic quivers and only above all lengths of directed trails.

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open OMA.S_mo_325892

universe u

-- It suffices in all three questions to work over countable fields.
-- The last part of the proof descends finite relations and extends scalars.

-- The no-loop theorem is only needed for endpoints of dimension at least three.
def H1 : Prop :=
  ∀ (V : Type) [Quiver.{0} V] [Fintype V] [Finite (Arrow V)] (_ : Connected V)
    (k : Type) [Field k] [Countable k] (I : TwoSidedIdeal (PathAlgebra V k)),
    (∃ m : ℕ, 2 ≤ m ∧ arrowIdeal V k ^ m ≤ I.asIdeal) →
    I.asIdeal ≤ arrowIdeal V k ^ (2 : ℕ) →
    ∀ n : ℕ, projectiveDimension (ModuleCat.of I.ringCon.Quotient
      ((arrowIdeal V k).map I.ringCon.mk')) = ↑((n+2 : ℕ) : ℕ∞) →
    ∀ a : Arrow V, a.1 ≠ a.2.1

-- Local normal forms for the ideal killing all strictly increasing adjacent pairs.
-- Group surviving paths by their last arrow. The kernel at a consists of paths
-- whose final arrow b forms a forbidden pair with a.
def H2 : Prop :=
  ∀ (V : Type) [Quiver.{0} V] [Fintype V] [Finite (Arrow V)] (_ : Connected V)
    (k : Type) [Field k] [Countable k] (w : Arrow V → ℕ),
    (∀ x y : Arrow V, x.2.1 = y.1 → w x ≠ w y) →
    ∃ I : TwoSidedIdeal (PathAlgebra V k),
      (∃ m : ℕ, 2 ≤ m ∧ arrowIdeal V k ^ m ≤ I.asIdeal) ∧
      I.asIdeal ≤ arrowIdeal V k ^ (2 : ℕ) ∧
      let R := I.ringCon.Quotient
      let J := (arrowIdeal V k).map I.ringCon.mk'
      let rel := fun b a : Arrow V => b.2.1 = a.1 ∧ w b < w a
      ∃ X : Arrow V → Submodule R R,
        (∀ a, Nontrivial (X a)) ∧
        Nonempty (↥J ≃ₗ[R] (∀ a, X a)) ∧
        ∀ a, ∃ e : R, e * e = e ∧
          ∃ f : (LinearMap.mulRight R e).range →ₗ[R] X a,
            Function.Surjective f ∧ (∀ x ∈ f.ker, x.val ∈ J) ∧
            Nonempty (↥f.ker ≃ₗ[R] (∀ b : {b // rel b a}, X b.val))

-- Above every trail length, only a local question about complements remains.
-- K 0 is the first relation submodule of a finite free presentation of J.
-- Each new K presents the preceding one. Only K 0 through K (n+1) are used.
def H3 : Prop :=
  ∀ (V : Type) [Quiver.{0} V] [Fintype V] [Finite (Arrow V)] (_ : Connected V)
    (k : Type) [Field k] [Countable k] (j : ℕ),
    (∀ a : Arrow V, a.1 ≠ a.2.1) →
    (¬ ∃ g : V → ℕ, ∀ a : Arrow V, g a.1 < g a.2.1) →
    (∀ l : List (Arrow V), l.Nodup → l.IsChain (fun a b => a.2.1 = b.1) → l.length < j+2) →
    let test := fun n : ℕ =>
      ∃ I : TwoSidedIdeal (PathAlgebra V k),
        (∃ m : ℕ, 2 ≤ m ∧ arrowIdeal V k ^ m ≤ I.asIdeal) ∧
        I.asIdeal ≤ arrowIdeal V k ^ (2 : ℕ) ∧
        let S := I.ringCon.Quotient
        let J := (arrowIdeal V k).map I.ringCon.mk'
        ∃ (d : ℕ → ℕ) (K : ∀ i, Submodule S (Fin (d i) → S)),
          Nonempty (((Fin (d 0) → S) ⧸ K 0) ≃ₗ[S] J) ∧
          (∀ i ≤ n, Nonempty (((Fin (d (i+1)) → S) ⧸ K (i+1)) ≃ₗ[S] K i)) ∧
          (∃ C, IsCompl (K (n+1)) C) ∧ ¬ ∃ C, IsCompl (K n) C
    test (j+1) → test j

section
variable {R : Type u} [Ring R]
-- Lift maps from one generator of a semisimple layer. Shift Ext in its second
-- argument to transfer this result, then filter an arbitrary module by powers of J.
private lemma layer_lift (J : Ideal R) [J.IsTwoSided] [IsSemisimpleRing (R ⧸ J)]
    {G : ModuleCat.{u} R} {P : R} (π : G →ₗ[R] (R ⧸ J)) (z : G)
    (hz : π z = J.mkQ P) (hk : ∀ a ∈ J, a • z = 0)
    {M E Z : ModuleCat.{u} R} (hM : ∀ a ∈ J, ∀ x : M, a • x = 0)
    (hP : ∀ x : M, P • x = x)
    (p : E ⟶ Z) (hp : ∀ f : G ⟶ Z, ∃ g, g ≫ p = f)
    (f : M ⟶ Z) : ∃ g, g ≫ p = f := by
  let B : Submodule R E :=
    { carrier := {x | ∀ a ∈ J, a • x = 0}
      zero_mem' := fun _ _ => smul_zero _
      add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
      smul_mem' := fun c _ hx a ha => by
        rw [← mul_smul]
        exact hx _ (J.mul_mem_right c ha) }
  have ht : Module.IsTorsionBySet R B (J : Set R) := by
    intro x a
    exact Subtype.ext (x.property a.val a.property)
  have : IsSemisimpleModule R B :=
    ht.isSemisimpleModule_iff.mp (by let _ := ht.module; infer_instance)
  let q := p.hom.domRestrict B
  have hr (x : M) : f.hom x ∈ q.range := by
    let u := J.liftQ (LinearMap.toSpanSingleton R M x) (by
      intro a ha
      exact hM a ha x)
    obtain ⟨g, hg⟩ := hp (ModuleCat.ofHom (u.comp π) ≫ f)
    have he : g.hom z ∈ B := by
      intro a ha
      rw [← map_smul, hk a ha, map_zero]
    refine ⟨⟨g.hom z, he⟩, ?_⟩
    change (g ≫ p).hom z = _
    rw [hg]
    change f.hom (u (π z)) = _
    rw [hz]
    change f.hom (P • x) = _
    rw [hP]
  obtain ⟨C, hc⟩ := exists_isCompl q.ker
  let φ := q.ker.quotientEquivOfIsCompl C hc
  let ψ := q.quotKerEquivRange
  let h := f.hom.codRestrict q.range hr
  refine ⟨ModuleCat.ofHom (B.subtype.comp (C.subtype.comp
    (φ.toLinearMap.comp (ψ.symm.toLinearMap.comp h)))), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let c := φ (ψ.symm (h x))
  change q (c : B) = f.hom x
  have heq : φ.symm c = ψ.symm (h x) := φ.symm_apply_apply _
  have hψ : ψ (φ.symm c) = h x := by rw [heq, ψ.apply_symm_apply]
  exact congrArg Subtype.val hψ

private lemma layer_ext (J : Ideal R) [J.IsTwoSided] [IsSemisimpleRing (R ⧸ J)]
    {G : ModuleCat.{u} R} {P : R} (π : G →ₗ[R] (R ⧸ J)) (z : G)
    (hz : π z = J.mkQ P) (hk : ∀ a ∈ J, a • z = 0)
    {M : ModuleCat.{u} R} (hM : ∀ a ∈ J, ∀ x : M, a • x = 0)
    (hP : ∀ x : M, P • x = x)
    (n : ℕ) (Y : ModuleCat.{u} R)
    (h : ∀ e : Ext G Y (n+1), e = 0)
    (e : Ext M Y (n+1)) : e = 0 := by
  induction n generalizing Y with
  | zero =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hs : S.ShortExact := by
      exact ShortComplex.ShortExact.mk (S.exact_of_g_is_cokernel (cokernelIsCokernel _))
    have hi : Injective S.X₂ := by change Injective (Injective.under Y); infer_instance
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ M hs e
      (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective M S.X₃).surjective x
    have hp : ∀ u : G ⟶ S.X₃, ∃ g, g ≫ S.g = u := by
      intro u
      obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ _ hs (Ext.mk₀ u) rfl (h _)
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective a
      refine ⟨g, (Ext.mk₀_bijective _ _).injective ?_⟩
      rw [Ext.mk₀_comp_mk₀] at ha
      exact ha
    obtain ⟨g, rfl⟩ := layer_lift J π z hz hk hM hP S.g hp f
    rw [← hx, ← Ext.mk₀_comp_mk₀_assoc, hs.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hs : S.ShortExact := by
      exact ShortComplex.ShortExact.mk (S.exact_of_g_is_cokernel (cokernelIsCokernel _))
    have hi : Injective S.X₂ := by change Injective (Injective.under Y); infer_instance
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ M hs e
      (Ext.eq_zero_of_injective _) (n₀ := n+1) rfl
    have h' : ∀ a : Ext G S.X₃ (n+1), a = 0 := by
      intro a
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ _ hs a rfl (h _)
      rw [← hb, Ext.eq_zero_of_injective b, Ext.zero_comp]
    rw [← hx, ih _ h' x, Ext.zero_comp]

private lemma filtration_ext (J : Ideal R) [J.IsTwoSided] [IsSemisimpleRing (R ⧸ J)]
    {G : ModuleCat.{u} R} {P : R} (π : G →ₗ[R] (R ⧸ J)) (z : G)
    (hz : π z = J.mkQ P) (hk : ∀ a ∈ J, a • z = 0)
    (n : ℕ) (Y : ModuleCat.{u} R)
    (h : ∀ e : Ext G Y (n+1), e = 0)
    (m : ℕ) (M : ModuleCat.{u} R) (hP : ∀ x : M, P • x = x)
    (hm : ∀ a ∈ J ^ m, ∀ x : M, a • x = 0) (e : Ext M Y (n+1)) : e = 0 := by
  induction m generalizing M with
  | zero =>
    apply layer_ext J π z hz hk _ hP n Y h e
    intro a ha
    apply hm
    change a ∈ (1 : Ideal R)
    rw [Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ m ih =>
    let N : Submodule R M := J • (⊤ : Submodule R M)
    let S := ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ) (by
      ext x
      exact (Submodule.Quotient.mk_eq_zero N).mpr x.property)
    have hs : S.ShortExact := by
      have h₁ : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr N.subtype_injective
      have h₂ : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr N.mkQ_surjective
      refine ShortComplex.ShortExact.mk ((ShortComplex.moduleCat_exact_iff_range_eq_ker S).mpr ?_)
      exact N.range_subtype.trans N.ker_mkQ.symm
    have hu : ∀ a ∈ J ^ m, ∀ x : S.X₁, a • x = 0 := by
      intro a ha x
      apply Subtype.ext
      change a • (x.val : M) = 0
      refine Submodule.smul_induction_on (p := fun v : M => a • v = 0) x.property ?_ ?_
      · intro r hr v _
        rw [← mul_smul]
        exact hm _ (Ideal.mul_mem_mul ha hr) v
      · intro v w hv hw
        rw [smul_add, hv, hw, add_zero]
    have hv : ∀ a ∈ J, ∀ x : S.X₃, a • x = 0 := by
      intro a ha x
      obtain ⟨v, rfl⟩ := N.mkQ_surjective x
      change a • N.mkQ v = 0
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.smul_mem_smul ha Submodule.mem_top)
    have h₁ : ∀ x : S.X₁, P • x = x := fun x => Subtype.ext (hP x.val)
    have h₃ : ∀ x : S.X₃, P • x = x := by
      intro x
      obtain ⟨y, rfl⟩ := N.mkQ_surjective x
      change P • N.mkQ y = N.mkQ y
      rw [← map_smul, hP]
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₂ hs Y e (ih _ h₁ hu _)
    rw [← hb, layer_ext J π z hz hk hv h₃ n Y h b, Ext.comp_zero]

private lemma gen_bound (J : Ideal R) [J.IsTwoSided] [IsSemisimpleRing (R ⧸ J)]
    {G : ModuleCat.{u} R} {P : R} (π : G →ₗ[R] (R ⧸ J)) (z : G)
    (hz : π z = J.mkQ P) (hk : ∀ a ∈ J, a • z = 0)
    (hj : IsNilpotent J) (n : ℕ) (hp : projectiveDimension G ≤ ↑(n : ℕ∞))
    (M : ModuleCat.{u} R) (hP : ∀ x : M, P • x = x) :
    projectiveDimension M ≤ ↑(n : ℕ∞) := by
  have hd := (projectiveDimension_le_iff _ n).mp hp
  obtain ⟨m, hm⟩ := hj
  refine (projectiveDimension_le_iff _ n).mpr ?_
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  intro i hi Y e
  cases i with
  | zero => omega
  | succ i =>
    refine filtration_ext J π z hz hk i Y (fun a => a.eq_zero_of_hasProjectiveDimensionLT (n+1) hi) m M hP ?_ e
    intro a ha x
    rw [hm] at ha
    have ha0 : a = 0 := ha
    rw [ha0, zero_smul]

private lemma global_bound (J : Ideal R) [J.IsTwoSided] [IsSemisimpleRing (R ⧸ J)]
    (hj : IsNilpotent J) (n : ℕ) :
    (⨆ M : ModuleCat.{u} R, projectiveDimension M) ≤ ↑(n : ℕ∞) ↔
      projectiveDimension (ModuleCat.of R (R ⧸ J)) ≤ ↑(n : ℕ∞) := by
  constructor
  · exact fun h => le_trans (le_iSup _ (ModuleCat.of R (R ⧸ J))) h
  intro hp
  have hk : ∀ a ∈ J, a • J.mkQ 1 = 0 := by
    intro a ha
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero J).mpr ha
  exact iSup_le fun M => gen_bound J (G := ModuleCat.of R (R ⧸ J)) LinearMap.id
    (J.mkQ 1) rfl hk hj n hp M (fun x => one_smul _ x)

private lemma next_value (x : WithBot ℕ∞) (n : ℕ) :
    x = ↑((n+1 : ℕ) : ℕ∞) ↔ x ≤ ↑((n+1 : ℕ) : ℕ∞) ∧ ¬ x ≤ ↑(n : ℕ∞) := by
  cases x using WithBot.recBotCoe with
  | bot => simp [-Nat.cast_add]
  | coe x =>
    cases x using ENat.recTopCoe with
    | top => simp only [WithBot.coe_eq_coe, WithBot.coe_le_coe, top_le_iff,
        ENat.natCast_ne_top, Ne.symm (ENat.natCast_ne_top (n+1)), false_and]
    | coe a =>
      simp only [WithBot.coe_eq_coe, WithBot.coe_le_coe, ENat.natCast_le_natCast, ENat.natCast_inj]
      omega

private lemma global_succ (J : Ideal R) [J.IsTwoSided] [IsSemisimpleRing (R ⧸ J)]
    (hj : IsNilpotent J) (n : ℕ) :
    (⨆ M : ModuleCat.{u} R, projectiveDimension M) = ↑((n+1 : ℕ) : ℕ∞) ↔
      projectiveDimension (ModuleCat.of R (R ⧸ J)) = ↑((n+1 : ℕ) : ℕ∞) := by
  rw [next_value, next_value, global_bound J hj, global_bound J hj]

private lemma image_two (J : Ideal R) [J.IsTwoSided] (I : TwoSidedIdeal R) :
    (J.map I.ringCon.mk').IsTwoSided := by
  constructor
  intro a b ha
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ I.ringCon.mk'_surjective).mp ha
  obtain ⟨y, rfl⟩ := I.ringCon.mk'_surjective b
  rw [← map_mul]
  exact Ideal.mem_map_of_mem _ (J.mul_mem_right y hx)

private lemma image_nil (J : Ideal R) (I : TwoSidedIdeal R) (m : ℕ) (h : J ^ m ≤ I.asIdeal) :
    IsNilpotent (J.map I.ringCon.mk') := by
  let f := I.ringCon.mk'
  have hpow (n : ℕ) : (J.map f) ^ n ≤ (J^n).map f := by
    induction n with
    | zero =>
      intro y _
      obtain ⟨x, rfl⟩ := I.ringCon.mk'_surjective y
      apply Ideal.mem_map_of_mem
      change x ∈ (1 : Ideal R)
      rw [Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      change (J.map f) ^ n * J.map f ≤ (J^n * J).map f
      refine Ideal.mul_le.mpr ?_
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ I.ringCon.mk'_surjective).mp (ih ha)
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ I.ringCon.mk'_surjective).mp hb
      rw [← map_mul]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul hx hy)
  refine ⟨m, le_bot_iff.mp ((hpow m).trans ?_)⟩
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change f a = 0
  exact I.ringCon.eq.mpr ((I.mem_iff a).mp (TwoSidedIdeal.mem_asIdeal.mp (h ha)))

-- In dimension zero the nilpotent ideal vanishes. Admissibility then forces
-- all candidate ideals in the path algebra to be equal.
private lemma kill_nilpotent (J : Ideal R) [J.IsTwoSided] (hj : IsNilpotent J)
    (h0 : (⨆ M : ModuleCat.{u} R, projectiveDimension M) = ↑((0 : ℕ) : ℕ∞)) :
    ∀ a ∈ J, a = 0 := by
  let M := ModuleCat.of R (R ⧸ J)
  have hp : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr
    ((projectiveDimension_le_iff M 0).mp ((le_iSup _ M).trans h0.le))
  have hm := (IsProjective.iff_projective (R := R) (R ⧸ J)).mpr hp
  obtain ⟨i, hi⟩ := (Module.Projective.iff_split_of_projective J.mkQ J.mkQ_surjective).mp hm
  let x := i (J.mkQ 1)
  have hmem : x - 1 ∈ J := by
    apply (Submodule.Quotient.mk_eq_zero J).mp
    change J.mkQ (x-1) = 0
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hi (J.mkQ 1)
  obtain ⟨m, hm⟩ := hj
  have hn : IsNilpotent (x-1) := by
    have h := Ideal.pow_mem_pow hmem m
    rw [hm] at h
    exact ⟨m, h⟩
  have hu : IsUnit x := by simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hn.isUnit_one_add
  intro a ha
  apply hu.mul_right_cancel
  rw [zero_mul]
  change a • i (J.mkQ 1) = 0
  have hz : J.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero J).mpr ha
  rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, hz, map_zero]

private lemma unique_ideal (J : Ideal R) [J.IsTwoSided] (I K : TwoSidedIdeal R) (m n : ℕ)
    (hi : J ^ m ≤ I.asIdeal) (hi' : I.asIdeal ≤ J ^ 2)
    (hk : J ^ n ≤ K.asIdeal) (hk' : K.asIdeal ≤ J ^ 2)
    (hz : (⨆ M : ModuleCat.{u} I.ringCon.Quotient, projectiveDimension M) = ↑((0 : ℕ) : ℕ∞)) :
    I = K := by
  have ht := image_two J I
  have hji : J ≤ I.asIdeal := by
    intro a ha
    have h := kill_nilpotent _ (image_nil J I m hi) hz _ (Ideal.mem_map_of_mem _ ha)
    exact TwoSidedIdeal.mem_asIdeal.mpr ((I.mem_iff a).mpr (I.ringCon.eq.mp h))
  have hsq : J ≤ J^2 := hji.trans hi'
  have hpow (i : ℕ) : J ≤ J^i := by
    induction i with
    | zero =>
      change J ≤ (1 : Ideal R)
      rw [Ideal.one_eq_top]
      exact le_top
    | succ i ih =>
      exact hsq.trans (Ideal.mul_mono ((Ideal.pow_le_self (n := 1) (by decide)).trans ih) le_rfl)
  have hIK : I.asIdeal = K.asIdeal := le_antisymm
    (hi'.trans ((Ideal.pow_le_self (by decide)).trans ((hpow n).trans hk)))
    (hk'.trans ((Ideal.pow_le_self (by decide)).trans hji))
  apply TwoSidedIdeal.ext
  intro x
  rw [← TwoSidedIdeal.mem_asIdeal, ← TwoSidedIdeal.mem_asIdeal, hIK]

-- Shift the dimension bound across one projective presentation.
private lemma syzygy_bound {S : ShortComplex (ModuleCat.{u} R)}
    (hs : S.ShortExact) (hp : Projective S.X₂) (n : ℕ) :
    projectiveDimension S.X₃ ≤ ↑((n+1 : ℕ) : ℕ∞) ↔
    projectiveDimension S.X₁ ≤ ↑(n : ℕ∞) := by
  constructor
  · intro h
    have hd := (projectiveDimension_le_iff _ (n+1)).mp h
    apply (projectiveDimension_le_iff _ n).mpr
    rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
    intro i hi Y e
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₁ hs Y e (n₁ := i+2) (by omega)
        (Ext.eq_zero_of_hasProjectiveDimensionLT _ (n+2) (by omega))
      rw [← ha, Ext.eq_zero_of_projective a, Ext.comp_zero]
  · intro h
    have hd := (projectiveDimension_le_iff _ n).mp h
    apply (projectiveDimension_le_iff _ (n+1)).mpr
    rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
    intro i hi Y e
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hs Y e
        (Ext.eq_zero_of_projective _) (n₀ := i) (by omega)
      rw [← ha, a.eq_zero_of_hasProjectiveDimensionLT (n+1) (by omega), Ext.comp_zero]

private lemma syzygy_value {S : ShortComplex (ModuleCat.{u} R)}
    (hs : S.ShortExact) (hp : Projective S.X₂) (n : ℕ) :
    projectiveDimension S.X₃ = ↑((n+2 : ℕ) : ℕ∞) ↔
    projectiveDimension S.X₁ = ↑((n+1 : ℕ) : ℕ∞) := by
  rw [next_value _ (n+1), next_value _ n, syzygy_bound hs hp, syzygy_bound hs hp]

private lemma arrow_shift (J : Ideal R) [J.IsTwoSided] (n : ℕ) :
    projectiveDimension (ModuleCat.of R (R ⧸ J)) = ↑((n+2 : ℕ) : ℕ∞) ↔
    projectiveDimension (ModuleCat.of R J) = ↑((n+1 : ℕ) : ℕ∞) := by
  let S := ShortComplex.mk (ModuleCat.ofHom J.subtype) (ModuleCat.ofHom J.mkQ) (by
    ext x
    exact (Submodule.Quotient.mk_eq_zero J).mpr x.property)
  have hs : S.ShortExact := by
    have h₁ : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr J.subtype_injective
    have h₂ : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr J.mkQ_surjective
    refine ShortComplex.ShortExact.mk ((ShortComplex.moduleCat_exact_iff_range_eq_ker S).mpr ?_)
    exact J.range_subtype.trans J.ker_mkQ.symm
  have hp : Projective S.X₂ := (IsProjective.iff_projective R).mp inferInstance
  exact syzygy_value hs hp n

-- Finite free presentations turn dimension bounds into existence of complements.
private lemma present_finite (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ a : Σ r : ℕ, Submodule R (Fin r → R), Nonempty (((Fin a.1 → R) ⧸ a.2) ≃ₗ[R] M) := by
  obtain ⟨r, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let f := Fintype.linearCombination R v
  have hs : Function.Surjective f := LinearMap.range_eq_top.mp
    ((Fintype.range_linearCombination R v).trans hv)
  exact ⟨⟨r, f.ker⟩, ⟨f.quotKerEquivOfSurjective hs⟩⟩

private lemma finite_chain [IsNoetherianRing R] (J : Ideal R) :
    ∃ (d : ℕ → ℕ) (K : ∀ i, Submodule R (Fin (d i) → R)),
      Nonempty (((Fin (d 0) → R) ⧸ K 0) ≃ₗ[R] J) ∧
      ∀ i, Nonempty (((Fin (d (i+1)) → R) ⧸ K (i+1)) ≃ₗ[R] K i) := by
  classical
  let A := Σ r : ℕ, Submodule R (Fin r → R)
  have step (a : A) : ∃ b : A, Nonempty (((Fin b.1 → R) ⧸ b.2) ≃ₗ[R] a.2) :=
    present_finite a.2
  obtain ⟨z, hz⟩ := present_finite (R := R) J
  let data : ℕ → A := Nat.rec z (fun _ a => (step a).choose)
  exact ⟨fun i => (data i).1, fun i => (data i).2, hz, fun i => (step (data i)).choose_spec⟩

private lemma complement_test {r : ℕ} (K : Submodule R (Fin r → R)) :
    projectiveDimension (ModuleCat.of R ((Fin r → R) ⧸ K)) ≤ ↑((0 : ℕ) : ℕ∞) ↔
      ∃ C, IsCompl K C := by
  rw [WithBot.coe_natCast, projectiveDimension_le_iff _ 0, ← projective_iff_hasProjectiveDimensionLE_zero,
    ← IsProjective.iff_projective, Module.Projective.iff_split_of_projective K.mkQ K.mkQ_surjective]
  constructor
  · rintro ⟨g, hg⟩
    let p : (Fin r → R) →ₗ[R] (Fin r → R) := LinearMap.id - g.comp K.mkQ
    have hmem (x) : p x ∈ K := by
      apply (Submodule.Quotient.mk_eq_zero K).mp
      change K.mkQ (x - g (K.mkQ x)) = 0
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hg (K.mkQ x)).symm
    let q := p.codRestrict K hmem
    refine ⟨q.ker, LinearMap.isCompl_of_proj (f := q) ?_⟩
    intro x
    apply Subtype.ext
    change x.val - g (K.mkQ x.val) = x.val
    have h : K.mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero K).mpr x.property
    rw [h, map_zero, sub_zero]
  · rintro ⟨C, hc⟩
    let φ := K.quotientEquivOfIsCompl C hc
    refine ⟨C.subtype.comp φ.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro x
    exact φ.symm_apply_apply x

private lemma presentation_step {r : ℕ} (K : Submodule R (Fin r → R)) (n : ℕ) :
    projectiveDimension (ModuleCat.of R ((Fin r → R) ⧸ K)) ≤ ↑((n+1 : ℕ) : ℕ∞) ↔
    projectiveDimension (ModuleCat.of R K) ≤ ↑(n : ℕ∞) := by
  have e := LinearMap.shortExact_shortComplexKer K.mkQ_surjective
  have hp : Projective K.mkQ.shortComplexKer.X₂ := (IsProjective.iff_projective _).mp inferInstance
  have h := syzygy_bound e hp n
  change projectiveDimension (ModuleCat.of R ((Fin r → R) ⧸ K)) ≤ ↑((n+1 : ℕ) : ℕ∞) ↔
    projectiveDimension (ModuleCat.of R K.mkQ.ker) ≤ ↑(n : ℕ∞) at h
  rw [K.ker_mkQ] at h
  exact h

private lemma chain_bound (d : ℕ → ℕ) (K : ∀ i, Submodule R (Fin (d i) → R))
    (m : ℕ) (h : ∀ i < m, Nonempty (((Fin (d (i+1)) → R) ⧸ K (i+1)) ≃ₗ[R] K i)) :
    projectiveDimension (ModuleCat.of R ((Fin (d 0) → R) ⧸ K 0)) ≤ ↑(m : ℕ∞) ↔
    ∃ C, IsCompl (K m) C := by
  have aux (n j : ℕ) (hb : j+n ≤ m) :
      projectiveDimension (ModuleCat.of R ((Fin (d j) → R) ⧸ K j)) ≤ ↑(n : ℕ∞) ↔
      ∃ C, IsCompl (K (j+n)) C := by
    induction n generalizing j with
    | zero => exact complement_test (K j)
    | succ n ih =>
      obtain ⟨f⟩ := h j (by omega)
      rw [presentation_step, ← ModuleCat.projectiveDimension_eq_of_linearEquiv
        (M := ModuleCat.of R ((Fin (d (j+1)) → R) ⧸ K (j+1))) (N := ModuleCat.of R (K j)) f,
        ih (j+1) (by omega), show j+1+n = j+n.succ by omega]
  have hf := aux m 0 (by omega)
  rw [zero_add] at hf
  exact hf

private lemma test_value [IsNoetherianRing R] (J : Ideal R) (n : ℕ) :
    projectiveDimension (ModuleCat.of R J) = ↑((n+1 : ℕ) : ℕ∞) ↔
      ∃ (d : ℕ → ℕ) (K : ∀ i, Submodule R (Fin (d i) → R)),
        Nonempty (((Fin (d 0) → R) ⧸ K 0) ≃ₗ[R] J) ∧
        (∀ i ≤ n, Nonempty (((Fin (d (i+1)) → R) ⧸ K (i+1)) ≃ₗ[R] K i)) ∧
        (∃ C, IsCompl (K (n+1)) C) ∧ ¬ ∃ C, IsCompl (K n) C := by
  have test (d : ℕ → ℕ) (K : ∀ i, Submodule R (Fin (d i) → R))
      (e : ((Fin (d 0) → R) ⧸ K 0) ≃ₗ[R] J)
      (h : ∀ i ≤ n, Nonempty (((Fin (d (i+1)) → R) ⧸ K (i+1)) ≃ₗ[R] K i)) :
      projectiveDimension (ModuleCat.of R J) = ↑((n+1 : ℕ) : ℕ∞) ↔
      (∃ C, IsCompl (K (n+1)) C) ∧ ¬ ∃ C, IsCompl (K n) C := by
    rw [← ModuleCat.projectiveDimension_eq_of_linearEquiv
      (M := ModuleCat.of R ((Fin (d 0) → R) ⧸ K 0)) (N := ModuleCat.of R J) e,
      next_value, chain_bound d K (n+1) (fun i hi => h i (by omega)),
      chain_bound d K n (fun i hi => h i hi.le)]
  constructor
  · intro hp
    obtain ⟨d, K, ⟨e⟩, h⟩ := finite_chain J
    exact ⟨d, K, ⟨e⟩, fun i _ => h i, (test d K e (fun i _ => h i)).mp hp⟩
  · rintro ⟨d, K, ⟨e⟩, h, ht⟩
    exact (test d K e h).mpr ht

-- A sequence of idempotents cuts out successively larger sets of vertices.
-- The kernel of the presentation of each layer is supported on the previous cut.
private lemma supported_pd (J : Ideal R) [J.IsTwoSided] [IsSemisimpleRing (R ⧸ J)]
    (hj : IsNilpotent J) (p : ℕ → R) (h0 : p 0 = 0) (hi : ∀ n, p n * p n = p n)
    (hdown : ∀ n x, x ∈ J → x * p (n+1) = x → p n * x = x)
    (n : ℕ) (M : ModuleCat.{u} R) (hM : ∀ x : M, p n • x = x) :
    projectiveDimension M ≤ ↑(n : ℕ∞) := by
  induction n generalizing M with
  | zero =>
    have hzero : Limits.IsZero M := ModuleCat.isZero_iff_subsingleton.mpr (by
      have he (x : M) : x = 0 := by simpa [h0] using (hM x).symm
      exact ⟨fun a b => (he a).trans (he b).symm⟩)
    exact (projectiveDimension_eq_bot_iff M).mpr hzero ▸ bot_le
  | succ n ih =>
    let e := p (n+1)
    let L := (LinearMap.mulRight R e).range
    have he : e ∈ L := ⟨1, one_mul e⟩
    have hfix (x : L) : x.val * e = x.val := by
      obtain ⟨y, hy⟩ := x.property
      change y * e = x.val at hy
      rw [← hy, mul_assoc, hi]
    have hproj : Projective (ModuleCat.of R L) := by
      apply (IsProjective.iff_projective _).mp
      apply Module.Projective.of_split L.subtype (LinearMap.mulRight R e).rangeRestrict
      exact LinearMap.ext (fun x => Subtype.ext (hfix x))
    let f := J.mkQ.domRestrict L
    let u := f.rangeRestrict
    have hs := LinearMap.shortExact_shortComplexKer (LinearMap.range_eq_top.mp f.range_rangeRestrict)
    have hker : ∀ x : u.ker, p n • x = x := by
      intro x
      have ha : f x.val = 0 := congrArg Subtype.val (show u x.val = 0 from x.property)
      exact Subtype.ext (Subtype.ext (hdown n x.val.val ((Submodule.Quotient.mk_eq_zero J).mp ha)
        (hfix x.val)))
    have hd : projectiveDimension (ModuleCat.of R f.range) ≤ ↑((n+1 : ℕ) : ℕ∞) :=
      (syzygy_bound hs hproj n).mpr (ih (ModuleCat.of R u.ker) hker)
    let z := u ⟨e, he⟩
    have hk : ∀ a ∈ J, a • z = 0 := by
      intro a ha
      apply Subtype.ext
      change a • J.mkQ e = 0
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero J).mpr (J.mul_mem_right e ha)
    exact gen_bound J (G := ModuleCat.of R f.range) f.range.subtype z rfl hk hj (n+1) hd M hM

private lemma block_mul (p q r x y : R)
    (hx : p * (x * q) = x * q) (hy : q * (y * r) = y * r) :
    p * (x * y * r) = x * y * r := by
  calc
    _ = (p * (x * q)) * (y * r) := by simp only [mul_assoc, hy]
    _ = _ := by rw [hx, mul_assoc x q, hy, mul_assoc]

private lemma cut_system {V A : Type} [Fintype V] (s t : A → V) (e : V → R)
    (a : A → R) (g : V → ℕ) (b : ℕ)
    (he : ∑ v, e v = 1) (hi : ∀ v, e v * e v = e v)
    (ho : ∀ v w, v ≠ w → e v * e w = 0)
    (hs : ∀ i, e (s i) * a i = a i) (ht : ∀ i, a i * e (t i) = a i)
    (hg : ∀ i, g (s i) < g (t i)) (hb : ∀ v, g v < b) :
    ∃ p : ℕ → R, p 0 = 0 ∧ p b = 1 ∧ (∀ n, p n * p n = p n) ∧
      (∀ n v, p n * (e v * p n) = e v * p n) ∧
      (∀ n i, p n * (a i * p n) = a i * p n) ∧
      (∀ n i, p n * (a i * p (n+1)) = a i * p (n+1)) := by
  classical
  let p := fun n => ∑ v, if g v < n then e v else 0
  have left (n v) : p n * e v = if g v < n then e v else 0 := by
    unfold p
    rw [Finset.sum_mul, Finset.sum_eq_single v]
    · simp [ite_mul, hi]
    · intro w _ hw
      simp [ite_mul, ho w v hw]
    · simp
  have right (n v) : e v * p n = if g v < n then e v else 0 := by
    unfold p
    rw [Finset.mul_sum, Finset.sum_eq_single v]
    · simp [mul_ite, hi]
    · intro w _ hw
      simp [mul_ite, ho v w (Ne.symm hw)]
    · simp
  have edge (m n : ℕ) (h : m ≤ n+1) (i) : p n * (a i * p m) = a i * p m := by
    have h₁ : a i * p m = if g (t i) < m then a i else 0 := by
      calc
        _ = a i * (e (t i) * p m) := by rw [← mul_assoc, ht]
        _ = _ := by rw [right, mul_ite, ht, mul_zero]
    rw [h₁]
    split
    · have h₂ := hg i
      have h₃ : g (s i) < n := by omega
      calc
        _ = p n * e (s i) * a i := by rw [mul_assoc, hs]
        _ = _ := by rw [left, if_pos h₃, hs]
    · exact mul_zero _
  refine ⟨p, by simp [p], by simpa [p, hb] using he, ?_, ?_,
    fun n => edge n n (by omega), fun n => edge (n+1) n le_rfl⟩
  · intro n
    change p n * (∑ v, if g v < n then e v else 0) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [mul_ite, left, mul_zero]
    split <;> rfl
  · intro n v
    rw [right, mul_ite, left, mul_zero]
    split <;> rfl

-- The dimension bound for a finite product is checked one summand at a time.
private lemma product_bound {ι : Type} [Finite ι] (X : ι → Submodule R R) (n : ℕ) :
    projectiveDimension (ModuleCat.of R (∀ i, X i)) ≤ ↑(n : ℕ∞) ↔
    ∀ i, projectiveDimension (ModuleCat.of R (X i)) ≤ ↑(n : ℕ∞) := by
  classical
  let _ := Fintype.ofFinite ι
  let M := ModuleCat.of R (∀ i, X i)
  let u := fun i => ModuleCat.ofHom (LinearMap.single R (fun j => ↥(X j)) i)
  let p := fun i => ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun j => ↥(X j)) i)
  constructor
  · intro h i
    have hr : Retract (ModuleCat.of R (X i)) M :=
      ⟨u i, p i, by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change Pi.single (M := fun j => ↥(X j)) i x i = x
        simp⟩
    exact hr.projectiveDimension_le.trans h
  intro h
  have hid : (∑ i, p i ≫ u i) = 𝟙 M := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_sum]
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change (∑ i, Pi.single (M := fun j => ↥(X j)) i (x i)) = x
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hn
      simp [Pi.single_eq_of_ne (Ne.symm hn)]
    · simp
  apply (projectiveDimension_le_iff _ n).mpr
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  intro j hj Y e
  change Ext M Y j at e
  rw [← Ext.mk₀_id_comp e, ← hid, Ext.mk₀_sum, Ext.sum_comp]
  apply Finset.sum_eq_zero
  intro i _
  have hp := (projectiveDimension_le_iff _ n).mp (h i)
  have hu : (Ext.mk₀ (u i)).comp e (zero_add j) = 0 :=
    Ext.eq_zero_of_hasProjectiveDimensionLT _ (n+1) hj
  rw [← Ext.mk₀_comp_mk₀_assoc, hu, Ext.comp_zero]

-- A nonzero kernel inside the nilpotent ideal cannot split off a principal
-- idempotent summand. Its projection would give a nonzero nilpotent idempotent.
private lemma nonsplit_kernel (J : Ideal R) (hj : IsNilpotent J)
    {Y : Type u} [AddCommGroup Y] [Module R Y] (e : R) (he : e * e = e)
    (f : (LinearMap.mulRight R e).range →ₗ[R] Y) (hf : Function.Surjective f)
    (hker : ∀ x ∈ f.ker, x.val ∈ J) :
    projectiveDimension (ModuleCat.of R Y) ≤ ↑((0 : ℕ) : ℕ∞) ↔ Subsingleton f.ker := by
  let D := (LinearMap.mulRight R e).range
  let v : D := ⟨e, 1, one_mul _⟩
  have hfix (x : D) : x.val • v = x := by
    apply Subtype.ext
    change x.val * e = x.val
    obtain ⟨a, ha⟩ := x.property
    change a * e = x.val at ha
    rw [← ha, mul_assoc, he]
  have hproj : Module.Projective R D :=
    Module.Projective.of_split D.subtype (LinearMap.mulRight R e).rangeRestrict
      (LinearMap.ext (fun x => hfix x))
  rw [WithBot.coe_natCast, projectiveDimension_le_iff _ 0,
    ← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
  constructor
  · intro hy
    obtain ⟨g, hg⟩ := (Module.Projective.iff_split_of_projective f hf).mp hy
    let p : D →ₗ[R] D := LinearMap.id - g.comp f
    have hp (x : D) : p x ∈ f.ker := by
      change f (x - g (f x)) = 0
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hg (f x)).symm
    have hk (x : D) (hx : x ∈ f.ker) : p x = x := by
      change x - g (f x) = x
      rw [show f x = 0 from hx, map_zero, sub_zero]
    have hv : p v = 0 := by
      obtain ⟨m, hm⟩ := hj
      have hnil : IsNilpotent (p v).val := by
        have h := Ideal.pow_mem_pow (hker _ (hp v)) m
        rw [hm] at h
        exact ⟨m, h⟩
      have hid : (p v).val * (p v).val = (p v).val := by
        have h := congrArg p (hfix (p v))
        rw [map_smul, hk _ (hp v)] at h
        exact congrArg Subtype.val h
      apply Subtype.ext
      change (p v).val = 0
      apply hnil.isUnit_one_sub.mul_left_cancel
      rw [sub_mul, one_mul, hid, sub_self, mul_zero]
    have hall (x : f.ker) : x = 0 := by
      apply Subtype.ext
      have h := congrArg p (hfix x.val)
      rw [map_smul, hv, smul_zero, hk _ x.property] at h
      exact h.symm
    exact ⟨fun a b => (hall a).trans (hall b).symm⟩
  · intro h
    have hz : f.ker = ⊥ := by
      apply bot_unique
      intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : f.ker) 0)
    exact Module.Projective.of_equiv
      (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hz, hf⟩)

-- Use the kernel description recursively, reading a chain from its final arrow.
private lemma ending_bound {A : Type} [Finite A] (rel : A → A → Prop) (J : Ideal R)
    (hj : IsNilpotent J) (X : A → Submodule R R)
    (hnt : ∀ a, Nontrivial (X a))
    (cov : ∀ a, ∃ e : R, e * e = e ∧
      ∃ f : (LinearMap.mulRight R e).range →ₗ[R] X a,
        Function.Surjective f ∧ (∀ x ∈ f.ker, x.val ∈ J) ∧
        Nonempty (↥f.ker ≃ₗ[R] (∀ b : {b // rel b a}, X b.val))) (n : ℕ) (a : A) :
    projectiveDimension (ModuleCat.of R (X a)) ≤ ↑(n : ℕ∞) ↔
    ∀ l : List A, (l ++ [a]).IsChain rel → l.length ≤ n := by
  induction n generalizing a with
  | zero =>
    obtain ⟨e, he, f, hf, hk, ⟨w⟩⟩ := cov a
    rw [nonsplit_kernel J hj e he f hf hk]
    constructor
    · intro h l hl
      cases l using List.reverseRecOn with
      | nil => simp
      | append_singleton l b =>
        have hb : rel b a :=
          (List.isChain_append.mp hl).2.2 b (by simp) a (by simp)
        have hsub := w.toEquiv.surjective.subsingleton
        let i : {b // rel b a} := ⟨b, hb⟩
        classical
        obtain ⟨x, y, hxy⟩ := (hnt b).exists_pair_ne
        let u := fun z : X b => Pi.single (M := fun j : {b // rel b a} => ↥(X j.val)) i z
        have hu := congrFun (Subsingleton.elim (u x) (u y)) i
        exact (hxy (by simpa [u] using hu)).elim
    · intro h
      have hn : IsEmpty {b // rel b a} := by
        refine ⟨fun b => ?_⟩
        have hb := h [b.val] (by simpa using b.property)
        simp at hb
      exact w.toEquiv.injective.subsingleton
  | succ n ih =>
    obtain ⟨e, he, f, hf, hk, ⟨w⟩⟩ := cov a
    have hp : Projective f.shortComplexKer.X₂ := by
      apply (IsProjective.iff_projective _).mp
      apply Module.Projective.of_split (LinearMap.mulRight R e).range.subtype
        (LinearMap.mulRight R e).rangeRestrict
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change x.val * e = x.val
      obtain ⟨y, hy⟩ := x.property
      change y * e = x.val at hy
      rw [← hy, mul_assoc, he]
    have hs := syzygy_bound (LinearMap.shortExact_shortComplexKer hf) hp n
    change projectiveDimension (ModuleCat.of R (X a)) ≤ ↑((n+1 : ℕ) : ℕ∞) ↔
      projectiveDimension (ModuleCat.of R f.ker) ≤ ↑(n : ℕ∞) at hs
    rw [hs, ModuleCat.projectiveDimension_eq_of_linearEquiv
      (M := ModuleCat.of R f.ker) (N := ModuleCat.of R (∀ b : {b // rel b a}, X b.val)) w,
      product_bound (fun b : {b // rel b a} => X b.val)]
    constructor
    · intro h l hl
      cases l using List.reverseRecOn with
      | nil => simp
      | append_singleton l b =>
        have hb : rel b a :=
          (List.isChain_append.mp hl).2.2 b (by simp) a (by simp)
        have hx := (ih b).mp (h ⟨b, hb⟩) l (List.isChain_append.mp hl).1
        simpa using hx
    · intro h b
      apply (ih b.val).mpr
      intro l hl
      have hc : ((l ++ [b.val]) ++ [a]).IsChain rel := by
        apply hl.append (by simp)
        intro x hx y hy
        have h₁ : b.val = x := by simpa using hx
        have h₂ : a = y := by simpa using hy
        rw [← h₁, ← h₂]
        exact b.property
      simpa using h (l ++ [b.val]) hc

private lemma radical_height {A : Type} [Finite A] (rel : A → A → Prop)
    (J : Ideal R) (hj : IsNilpotent J) (X : A → Submodule R R)
    (hd : (∀ a, Nontrivial (X a)) ∧
    Nonempty (↥J ≃ₗ[R] (∀ a, X a)) ∧
    ∀ a, ∃ e : R, e * e = e ∧
      ∃ f : (LinearMap.mulRight R e).range →ₗ[R] X a,
        Function.Surjective f ∧ (∀ x ∈ f.ker, x.val ∈ J) ∧
        Nonempty (↥f.ker ≃ₗ[R] (∀ b : {b // rel b a}, X b.val))) (n : ℕ) :
    projectiveDimension (ModuleCat.of R J) ≤ ↑(n : ℕ∞) ↔
      ∀ l : List A, l.IsChain rel → l.length ≤ n+1 := by
  obtain ⟨hnt, ⟨w⟩, hcov⟩ := hd
  rw [ModuleCat.projectiveDimension_eq_of_linearEquiv
    (M := ModuleCat.of R J) (N := ModuleCat.of R (∀ a, X a)) w, product_bound]
  constructor
  · intro h l hl
    cases l using List.reverseRecOn with
    | nil => simp
    | append_singleton l a =>
      simpa using (ending_bound rel J hj X hnt hcov n a).mp (h a) l hl
  · intro h a
    apply (ending_bound rel J hj X hnt hcov n a).mpr
    intro l hl
    simpa using h (l ++ [a]) hl

private lemma radical_value {A : Type} [Finite A] (rel : A → A → Prop)
    (J : Ideal R) (hj : IsNilpotent J) (X : A → Submodule R R)
    (hd : (∀ a, Nontrivial (X a)) ∧
    Nonempty (↥J ≃ₗ[R] (∀ a, X a)) ∧
    ∀ a, ∃ e : R, e * e = e ∧
      ∃ f : (LinearMap.mulRight R e).range →ₗ[R] X a,
        Function.Surjective f ∧ (∀ x ∈ f.ker, x.val ∈ J) ∧
        Nonempty (↥f.ker ≃ₗ[R] (∀ b : {b // rel b a}, X b.val))) (n : ℕ)
    (hmax : ∀ p : List A, p.IsChain rel → p.length ≤ n+2)
    (hatt : ∃ p : List A, p.IsChain rel ∧ p.length = n+2) :
    projectiveDimension (ModuleCat.of R J) = ↑((n+1 : ℕ) : ℕ∞) := by
  rw [next_value, radical_height rel J hj X hd, radical_height rel J hj X hd]
  refine ⟨hmax, ?_⟩
  obtain ⟨p, hp, hl⟩ := hatt
  intro h
  have := h p hp
  omega

-- An induction modulo powers of J bounds the span of paths in the quotient.
private lemma bounded_span {k : Type u} [Field k] [Algebra k R] {V A : Type}
    [Finite V] [Finite A] (e : V → R) (a : A → R)
    (gen : ∀ N : Submodule k R, (∀ v, e v ∈ N) →
      (∀ x i, x * a i ∈ N) → ∀ x, x ∈ N)
    (J : Ideal R) (he : ∀ i, a i ∈ J) (hj : IsNilpotent J) :
    Module.Finite k R := by
  have aux (n : ℕ) : ∃ N : Submodule k R, N.FG ∧
      ∀ x, x ∈ N ⊔ (J ^ n).restrictScalars k := by
    induction n with
    | zero =>
      refine ⟨⊥, Submodule.fg_bot, ?_⟩
      intro x
      apply Submodule.mem_sup_right
      change x ∈ (1 : Ideal R)
      rw [Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      obtain ⟨P, hp, hl⟩ := ih
      let U := Submodule.span k (Set.range e)
      let L := fun i => P.map (LinearMap.mulRight k (a i))
      refine ⟨U ⊔ ⨆ i, L i, (Submodule.fg_span (Set.finite_range e)).sup
        (Submodule.fg_iSup L (fun i => hp.map _)), ?_⟩
      apply gen
      · intro v
        exact Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.subset_span (Set.mem_range_self v)))
      · intro x i
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hl x)
        rw [add_mul]
        refine Submodule.add_mem_sup ?_ ?_
        · exact Submodule.mem_sup_right ((le_iSup L i) (show y * a i ∈ L i from ⟨y, hy, rfl⟩))
        · exact Ideal.mul_mem_mul (show z ∈ J ^ n from hz) (he i)
  obtain ⟨m, hm⟩ := hj
  obtain ⟨N, hN, hall⟩ := aux m
  have htop : N = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hall x)
    change z ∈ J^m at hz
    rw [hm] at hz
    have h0 : z = 0 := hz
    rwa [h0, add_zero]
  exact ⟨htop ▸ hN⟩

private lemma diagonal_map (V : Type) [Fintype V] (k : Type u) [Field k]
    (B : Type u) [Ring B] [Algebra k B] (e : V → B)
    (hu : ∑ v, e v = 1) (hi : ∀ v, e v * e v = e v)
    (ho : ∀ v w, v ≠ w → e v * e w = 0) :
    ∃ F : (V → k) →+* B, (∀ r, F (fun _ => r) = algebraMap k B r) ∧
      ∀ v, ∃ f, F f = e v := by
  classical
  let F : (V → k) →+* B :=
    { toFun := fun f => ∑ v, algebraMap k B (f v) * e v
      map_zero' := by simp
      map_one' := by simpa using hu
      map_add' := by intro f g; simp [add_mul, Finset.sum_add_distrib]
      map_mul' := by
        intro f g
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro v _
        rw [Finset.mul_sum, Finset.sum_eq_single v]
        · rw [Pi.mul_apply, map_mul, mul_assoc, mul_assoc, Algebra.left_comm (e v), hi]
        · intro w _ hw
          rw [mul_assoc, Algebra.left_comm, ho v w (Ne.symm hw), mul_zero, mul_zero]
        · simp }
  refine ⟨F, ?_, ?_⟩
  · intro r
    change (∑ v, algebraMap k B r * e v) = _
    rw [← Finset.mul_sum, hu, mul_one]
  · intro v
    refine ⟨fun w => if w = v then 1 else 0, ?_⟩
    change (∑ w, algebraMap k B (if w = v then 1 else 0) * e w) = _
    simp [ite_mul]

variable (W : Type) [Quiver.{0} W] [Fintype W] (k : Type u) [Field k]

set_option maxHeartbeats 800000 in
private lemma kill_arrows (T : Type u) [Ring T] (φ : PathAlgebra W k →+* T)
    (hs : Function.Surjective φ)
    (hz : ∀ a : Arrow W, φ (RingQuot.mkAlgHom k (PathRelation W k) (edge W k a)) = 0) :
    IsSemisimpleRing T := by
  let π := RingQuot.mkAlgHom k (PathRelation W k)
  let e := fun v => π (vertex W k v)
  have hu : ∑ v, e v = 1 := by
    rw [show (∑ v, e v) = π (∑ v, vertex W k v) from (map_sum π _ _).symm]
    exact (RingQuot.mkAlgHom_rel k (PathRelation.unit (V := W) (k := k))).trans (map_one π)
  have hi (v) : e v * e v = e v := by
    exact (map_mul π _ _).symm.trans (RingQuot.mkAlgHom_rel k (PathRelation.idempotent v))
  have ho (v w) (h : v ≠ w) : e v * e w = 0 := by
    exact (map_mul π _ _).symm.trans ((RingQuot.mkAlgHom_rel k
      (PathRelation.orthogonal v w h)).trans (map_zero π))
  obtain ⟨F, hf, hv⟩ := diagonal_map W k _ e hu hi ho
  apply RingHom.isSemisimpleRing_of_surjective (φ.comp F)
  intro y
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (PathRelation W k) x
  change ∃ f, φ (F f) = φ (π z)
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    exact ⟨fun _ => r, congrArg φ ((hf r).trans (π.commutes r).symm)⟩
  | grade1 x =>
    cases x with
    | inl v =>
      obtain ⟨f, h⟩ := hv v
      exact ⟨f, congrArg φ h⟩
    | inr a =>
      refine ⟨0, ?_⟩
      rw [map_zero, map_zero]
      exact (hz a).symm
  | mul a b ha hb =>
    obtain ⟨f, ha⟩ := ha
    obtain ⟨g, hb⟩ := hb
    exact ⟨f * g, by rw [map_mul, map_mul, map_mul, map_mul, ha, hb]⟩
  | add a b ha hb =>
    obtain ⟨f, ha⟩ := ha
    obtain ⟨g, hb⟩ := hb
    exact ⟨f + g, by rw [map_add, map_add, map_add, map_add, ha, hb]⟩

private lemma quotient_bound (I : TwoSidedIdeal (PathAlgebra W k)) (m : ℕ)
    (hm : arrowIdeal W k ^ m ≤ I.asIdeal) (n : ℕ) :
    (⨆ M : ModuleCat.{u} I.ringCon.Quotient, projectiveDimension M) = ↑((n+1 : ℕ) : ℕ∞) ↔
      projectiveDimension (ModuleCat.of I.ringCon.Quotient
        (I.ringCon.Quotient ⧸ (arrowIdeal W k).map I.ringCon.mk')) = ↑((n+1 : ℕ) : ℕ∞) := by
  let J := (arrowIdeal W k).map I.ringCon.mk'
  have ha : (arrowIdeal W k).IsTwoSided := by
    unfold arrowIdeal
    infer_instance
  have htwo : J.IsTwoSided := image_two (arrowIdeal W k) I
  have hsemi : IsSemisimpleRing (I.ringCon.Quotient ⧸ J) := by
    apply kill_arrows W k _ ((Ideal.Quotient.mk J).comp I.ringCon.mk')
      (Ideal.Quotient.mk_surjective.comp I.ringCon.mk'_surjective)
    intro a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_map_of_mem
    apply TwoSidedIdeal.mem_asIdeal.mpr
    exact TwoSidedIdeal.subset_span (Set.mem_range_self a)
  exact global_succ J (image_nil _ _ m hm) n

set_option maxHeartbeats 800000 in
private lemma quotient_noeth [Finite (Arrow W)] (I : TwoSidedIdeal (PathAlgebra W k))
    (m : ℕ) (hm : arrowIdeal W k ^ m ≤ I.asIdeal) : IsNoetherianRing I.ringCon.Quotient := by
  classical
  let R := I.ringCon.Quotient
  let π := RingQuot.mkAlgHom k (PathRelation W k)
  let q := I.ringCon.mk'
  let φ := q.comp π.toRingHom
  let κ := q.comp (algebraMap k (PathAlgebra W k))
  have hc (c : k) (x : R) : κ c * x = x * κ c := by
    obtain ⟨r, rfl⟩ := I.ringCon.mk'_surjective x
    exact (map_mul q _ _).symm.trans ((congrArg q (Algebra.commutes c r)).trans (map_mul q _ _))
  let _ : Algebra k R := κ.toAlgebra' hc
  let e := fun v => φ (vertex W k v)
  let a := fun i => φ (edge W k i)
  have unit_rel : ∑ v, e v = 1 := by
    rw [show (∑ v, e v) = φ (∑ v, vertex W k v) from (map_sum φ _ _).symm]
    exact (congrArg q (RingQuot.mkAlgHom_rel k (PathRelation.unit (V := W) (k := k)))).trans
      (map_one φ)
  have hgen (N : Submodule k R) (hv : ∀ v, e v ∈ N) (ha : ∀ x i, x * a i ∈ N)
      (y : R) : y ∈ N := by
    have aux (z : FreeAlgebra k (W ⊕ Arrow W)) (x : R) (hx : ∀ v, x * e v ∈ N) :
        ∀ v, x * φ z * e v ∈ N := by
      induction z using FreeAlgebra.induction generalizing x with
      | grade0 r =>
        intro v
        have hr : φ (algebraMap k _ r) = κ r := congrArg q (π.commutes r)
        rw [hr, ← hc, mul_assoc]
        exact N.smul_mem r (hx v)
      | grade1 j =>
        intro v
        cases j with
        | inl w =>
          change x * e w * e v ∈ N
          rw [mul_assoc]
          by_cases h : w = v
          · subst w
            have hid : e v * e v = e v := (map_mul φ _ _).symm.trans
              (congrArg q (RingQuot.mkAlgHom_rel k (PathRelation.idempotent v)))
            rw [hid]
            exact hx v
          · have ho : e w * e v = 0 := (map_mul φ _ _).symm.trans
              ((congrArg q (RingQuot.mkAlgHom_rel k (PathRelation.orthogonal w v h))).trans
                (map_zero φ))
            rw [ho, mul_zero]
            exact N.zero_mem
        | inr i =>
          have ht : a i * e i.2.1 = a i := (map_mul φ _ _).symm.trans
            (congrArg q (RingQuot.mkAlgHom_rel k (PathRelation.target i)))
          change x * a i * e v ∈ N
          rw [mul_assoc]
          by_cases h : i.2.1 = v
          · subst v
            rw [ht]
            exact ha x i
          · have ho : e i.2.1 * e v = 0 := (map_mul φ _ _).symm.trans
              ((congrArg q (RingQuot.mkAlgHom_rel k (PathRelation.orthogonal _ _ h))).trans
                (map_zero φ))
            rw [← ht, mul_assoc (a i), ho, mul_zero, mul_zero]
            exact N.zero_mem
      | mul u v hu hv' =>
        rw [map_mul, ← mul_assoc]
        exact hv' _ (hu x hx)
      | add u v hu hv' =>
        intro t
        rw [map_add, mul_add, add_mul]
        exact N.add_mem (hu x hx t) (hv' x hx t)
    obtain ⟨r, rfl⟩ := I.ringCon.mk'_surjective y
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (PathRelation W k) r
    have hz : ∀ v, φ z * e v ∈ N := by
      simpa only [one_mul] using aux z 1 (by simpa only [one_mul] using hv)
    have hsum := N.sum_mem (t := Finset.univ) (fun v _ => hz v)
    rw [← Finset.mul_sum, unit_rel, mul_one] at hsum
    exact hsum
  have hmem : ∀ i, a i ∈ (arrowIdeal W k).map q := by
    intro i
    apply Ideal.mem_map_of_mem
    apply TwoSidedIdeal.mem_asIdeal.mpr
    exact TwoSidedIdeal.subset_span (Set.mem_range_self i)
  have hfin := bounded_span e a hgen _ hmem (image_nil _ I m hm)
  exact IsNoetherianRing.of_finite k R

set_option maxHeartbeats 800000 in
private lemma graded_bound (I : TwoSidedIdeal (PathAlgebra W k))
    (m : ℕ) (hm : arrowIdeal W k ^ m ≤ I.asIdeal) (b : ℕ) (g : W → ℕ)
    (hg : ∀ i : Arrow W, g i.1 < g i.2.1) (hb : ∀ v, g v < b) :
    (⨆ M : ModuleCat.{u} I.ringCon.Quotient, projectiveDimension M) ≤ ↑(b : ℕ∞) := by
  let R := I.ringCon.Quotient
  let π := RingQuot.mkAlgHom k (PathRelation W k)
  let q := I.ringCon.mk'
  let φ := q.comp π.toRingHom
  let e := fun v => φ (vertex W k v)
  let a := fun i => φ (edge W k i)
  have unit_rel : ∑ v, e v = 1 := by
    rw [show (∑ v, e v) = φ (∑ v, vertex W k v) from (map_sum φ _ _).symm]
    exact (congrArg q (RingQuot.mkAlgHom_rel k (PathRelation.unit (V := W) (k := k)))).trans
      (map_one φ)
  have hid (v) : e v * e v = e v := (map_mul φ _ _).symm.trans
    (congrArg q (RingQuot.mkAlgHom_rel k (PathRelation.idempotent v)))
  have ho (v w) (h : v ≠ w) : e v * e w = 0 := (map_mul φ _ _).symm.trans
    ((congrArg q (RingQuot.mkAlgHom_rel k (PathRelation.orthogonal v w h))).trans (map_zero φ))
  have hs (i : Arrow W) : e i.1 * a i = a i := (map_mul φ _ _).symm.trans
    (congrArg q (RingQuot.mkAlgHom_rel k (PathRelation.source i)))
  have ht (i : Arrow W) : a i * e i.2.1 = a i := (map_mul φ _ _).symm.trans
    (congrArg q (RingQuot.mkAlgHom_rel k (PathRelation.target i)))
  obtain ⟨p, h0, h1, hi, hv, ha, hd⟩ :=
    cut_system (fun i : Arrow W => i.1) (fun i => i.2.1) e a g b unit_rel hid ho hs ht hg hb
  have stable (n : ℕ) (x : R) : p n * (x * p n) = x * p n := by
    obtain ⟨r, rfl⟩ := I.ringCon.mk'_surjective x
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (PathRelation W k) r
    change p n * (φ z * p n) = φ z * p n
    induction z using FreeAlgebra.induction with
    | grade0 c =>
      have hcomm : φ (algebraMap k _ c) * p n = p n * φ (algebraMap k _ c) := by
        obtain ⟨x, hx⟩ := I.ringCon.mk'_surjective (p n)
        rw [← hx]
        change q (π _) * q x = q x * q (π _)
        rw [π.commutes, ← map_mul, ← map_mul, Algebra.commutes]
      rw [hcomm, ← mul_assoc, hi]
    | grade1 i =>
      cases i with
      | inl v => exact hv n v
      | inr j => exact ha n j
    | mul x y hx hy =>
      rw [map_mul]
      exact block_mul _ _ _ _ _ hx hy
    | add x y hx hy =>
      rw [map_add, add_mul, mul_add, hx, hy]
  let J := (arrowIdeal W k).map q
  have down (n : ℕ) (x : R) (hx : x ∈ J) (he : x * p (n+1) = x) : p n * x = x := by
    suffices p n * (x * p (n+1)) = x * p (n+1) by rwa [he] at this
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ I.ringCon.mk'_surjective).mp hx
    have hy' := TwoSidedIdeal.mem_asIdeal.mp hy
    refine TwoSidedIdeal.span_induction (p := fun y _ =>
      p n * (q y * p (n+1)) = q y * p (n+1)) ?_ ?_ ?_ ?_ ?_ ?_ hy'
    · rintro _ ⟨i, rfl⟩
      exact hd n i
    · simp
    · intro x y _ _ hx hy
      rw [map_add, add_mul, mul_add, hx, hy]
    · intro x _ hx
      rw [map_neg, neg_mul, mul_neg, hx]
    · intro z x _ hx
      rw [map_mul]
      exact block_mul _ _ _ _ _ (stable n (q z)) hx
    · intro z x _ hx
      rw [map_mul]
      exact block_mul _ _ _ _ _ hx (stable (n+1) (q z))
  have ht₂ : (arrowIdeal W k).IsTwoSided := by unfold arrowIdeal; infer_instance
  have htwo : J.IsTwoSided := image_two (arrowIdeal W k) I
  have hsemi : IsSemisimpleRing (I.ringCon.Quotient ⧸ J) := by
    apply kill_arrows W k _ ((Ideal.Quotient.mk J).comp I.ringCon.mk')
      (Ideal.Quotient.mk_surjective.comp I.ringCon.mk'_surjective)
    intro i
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_map_of_mem
    apply TwoSidedIdeal.mem_asIdeal.mpr
    exact TwoSidedIdeal.subset_span (Set.mem_range_self i)
  exact iSup_le fun M => supported_pd J (image_nil _ I m hm) p h0 hi down b M
    (fun x => by rw [h1, one_smul])

-- The general test for a positive dimension at least two. No monomial condition
-- on the relations is used.
private lemma spectrum_test [Finite (Arrow W)] (n : ℕ) :
    (n+2) ∈ finiteGlobalDimensions W k ↔
    ∃ I : TwoSidedIdeal (PathAlgebra W k),
      (∃ m : ℕ, 2 ≤ m ∧ arrowIdeal W k ^ m ≤ I.asIdeal) ∧
      I.asIdeal ≤ arrowIdeal W k ^ (2 : ℕ) ∧
      let S := I.ringCon.Quotient
      let J := (arrowIdeal W k).map I.ringCon.mk'
      ∃ (d : ℕ → ℕ) (K : ∀ i, Submodule S (Fin (d i) → S)),
        Nonempty (((Fin (d 0) → S) ⧸ K 0) ≃ₗ[S] J) ∧
        (∀ i ≤ n, Nonempty (((Fin (d (i+1)) → S) ⧸ K (i+1)) ≃ₗ[S] K i)) ∧
        (∃ C, IsCompl (K (n+1)) C) ∧ ¬ ∃ C, IsCompl (K n) C := by
  unfold finiteGlobalDimensions
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro I
  apply and_congr_right
  rintro ⟨m, _, hm⟩
  apply and_congr_right
  intro _
  have ha : (arrowIdeal W k).IsTwoSided := by unfold arrowIdeal; infer_instance
  have ht := image_two (arrowIdeal W k) I
  have hno := quotient_noeth W k I m hm
  exact (quotient_bound W k I m hm (n+1)).trans
    ((arrow_shift _ n).trans (test_value _ n))

private lemma no_gap_at_zero {W : Type} [Quiver.{0} W] [Fintype W] {k : Type u} [Field k]
    (hz : 0 ∈ finiteGlobalDimensions W k) {c : ℕ} (hc : c ∈ finiteGlobalDimensions W k) :
    c = 0 := by
  obtain ⟨I, ⟨m, _, hi⟩, hi', h0⟩ := hz
  obtain ⟨K, ⟨n, _, hk⟩, hk', hc'⟩ := hc
  have ha : (arrowIdeal W k).IsTwoSided := by unfold arrowIdeal; infer_instance
  have e := unique_ideal _ I K m n hi hi' hk hk' h0
  subst K
  exact ENat.natCast_inj.mp (WithBot.coe_eq_coe.mp (hc'.symm.trans h0))

variable {A V : Type} {s t : A → V} {f : A → ℕ} {l : List A}
private lemma step_bound (h : l.IsChain (fun a b => t a = s b ∧ f a < f b)) :
    l.Nodup := by
  have h' : l.IsChain (fun a b => f a < f b) := h.imp (fun _ _ hab => hab.2)
  have hp : l.Pairwise (fun a b => f a < f b) := h'.pairwise
  exact hp.imp (fun hab he => (ne_of_lt hab) (congrArg f he))

-- Use opposite source orders on the upward and downward blocks.
private lemma low_height (g : V → ℕ) (n : ℕ) (hb : ∀ v, g v < n)
    (hg : Function.Injective g) (hloop : ∀ a, s a ≠ t a) :
    ∃ w : A → ℕ, (∀ a b, t a = s b → w a ≠ w b) ∧
      ∀ p : List A, p.IsChain (fun a b => t a = s b ∧ w a < w b) → p.length ≤ 2 := by
  let w := fun a => if g (s a) < g (t a) then n - g (s a) else n+1+g (s a)
  have hc : ∀ a b, t a = s b →
      w a ≠ w b ∧ (w a < w b → g (s a) < g (t a) ∧ g (s b) ≥ g (t b)) := by
    intro a b e
    have hn := hg.ne (hloop a)
    have hm := hg.ne (hloop b)
    have ha := hb (s a)
    have ht := hb (t a)
    dsimp [w]
    rw [e] at *
    split_ifs <;> omega
  refine ⟨w, fun a b h => (hc a b h).1, ?_⟩
  rintro (_|⟨a,_|⟨b,_|⟨c,p⟩⟩⟩) h <;> try simp
  rw [List.isChain_cons_cons, List.isChain_cons_cons] at h
  have h1 := (hc a b h.1.1).2 h.1.2
  have h2 := (hc b c h.2.1.1).2 h.2.1.2
  omega

-- After moving a to the end, deleting the last arrow of an increasing path
-- leaves a path that was already increasing before the move.
private lemma raise_height [Finite A] {b : ℕ}
    (hc : ∀ x y, t x = s y → f x ≠ f y)
    (hbound : ∀ p : List A, p.IsChain (fun x y => t x = s y ∧ f x < f y) → p.length < b)
    (hl : l.IsChain (fun x y => t x = s y ∧ f x < f y))
    (a : A) (ha : a ∉ l) (hpath : (l ++ [a]).IsChain (fun x y => t x = s y)) :
    ∃ g : A → ℕ, (∀ x y, t x = s y → g x ≠ g y) ∧
      (∀ p : List A, p.IsChain (fun x y => t x = s y ∧ g x < g y) → p.length ≤ b) ∧
      (l ++ [a]).IsChain (fun x y => t x = s y ∧ g x < g y) := by
  classical
  let _ := Fintype.ofFinite A
  let N := (∑ x, f x) + 1
  have hN (x : A) : f x < N :=
    Nat.lt_succ_of_le (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
  let g := fun x => if x = a then N else f x
  have hg (x : A) : g x ≤ N := by
    dsimp [g]
    split
    · exact le_rfl
    · exact (hN x).le
  have hne (x y : A) (hxy : g x < g y) : x ≠ a := by
    rintro rfl
    have : g x = N := if_pos rfl
    exact (not_lt_of_ge ((hg y).trans this.ge)) hxy
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x y h
    have h₀ := hc x y h
    have hx := hN x
    have hy := hN y
    dsimp [g]
    split_ifs <;> grind
  · intro p hp
    have hshort : p.dropLast.IsChain (fun x y => t x = s y ∧ f x < f y) := by
      rw [List.isChain_iff_getElem] at hp ⊢
      intro i hi
      simp only [List.length_dropLast] at hi
      have h₁ := hp i (by omega)
      have h₂ := hp (i+1) (by omega)
      have hx := hne _ _ h₁.2
      have hy := hne _ _ h₂.2
      simp only [g, if_neg hx, if_neg hy] at h₁
      simpa using h₁
    have h := hbound _ hshort
    rw [List.length_dropLast] at h
    omega
  · apply List.IsChain.append _ (by simp)
    · intro x hx y hy
      have hxy := (List.isChain_append.mp hpath).2.2 x hx y hy
      have hya : a = y := by simpa using hy
      subst y
      have hx' : x ∈ l := List.mem_of_getLast? hx
      have hxa : x ≠ a := fun e => ha (e ▸ hx')
      exact ⟨hxy, by simpa [g, hxa] using hN x⟩
    · rw [List.isChain_iff_getElem] at hl ⊢
      intro i hi
      have hx : l[i] ≠ a := by
        intro e
        exact ha (e ▸ List.getElem_mem (l := l) (n := i) (by omega))
      have hy : l[i+1] ≠ a := by
        intro e
        exact ha (e ▸ List.getElem_mem (l := l) (n := i+1) hi)
      simpa only [g, if_neg hx, if_neg hy] using hl i hi

-- Interpolate along the prefixes of any directed trail.
private lemma interpolate [Finite A] [Fintype V] {b : ℕ}
    (hloop : ∀ a, s a ≠ t a)
    (h₂ : 2 ≤ b) (hlen : b ≤ l.length) (hd : l.Nodup)
    (hpath : l.IsChain (fun x y => t x = s y)) :
    ∃ f : A → ℕ, (∀ x y, t x = s y → f x ≠ f y) ∧
      (∀ p : List A, p.IsChain (fun x y => t x = s y ∧ f x < f y) → p.length ≤ b) ∧
      ∃ p : List A, p.IsChain (fun x y => t x = s y ∧ f x < f y) ∧ p.length = b := by
  classical
  by_contra hn
  have strict (w : A → ℕ) (hc : ∀ x y, t x = s y → w x ≠ w y)
      (hw : ∀ p : List A, p.IsChain (fun x y => t x = s y ∧ w x < w y) → p.length ≤ b)
      (p : List A) (hp : p.IsChain (fun x y => t x = s y ∧ w x < w y)) : p.length < b :=
    lt_of_le_of_ne (hw p hp) (fun he => hn ⟨w, hc, hw, p, hp, he⟩)
  have build (q : List A) (hq : q.Nodup) (hp : q.IsChain (fun x y => t x = s y)) :
      ∃ w : A → ℕ, (∀ x y, t x = s y → w x ≠ w y) ∧
        (∀ p : List A, p.IsChain (fun x y => t x = s y ∧ w x < w y) → p.length < b) ∧
        q.IsChain (fun x y => t x = s y ∧ w x < w y) := by
    induction q using List.reverseRecOn with
    | nil =>
      let e := Fintype.equivFin V
      obtain ⟨w, hc, hw⟩ := low_height (fun v => (e v).val) (Fintype.card V)
        (fun v => (e v).isLt) (fun _ _ h => e.injective (Fin.ext h)) hloop
      exact ⟨w, hc, strict w hc (fun p h => (hw p h).trans h₂), by simp⟩
    | append_singleton q a ih =>
      have hdq := List.nodup_append.mp hq
      obtain ⟨f, hc, hw, hf⟩ := ih hdq.1 (List.isChain_append.mp hp).1
      have ha : a ∉ q := fun h => hdq.2.2 a h a (by simp) rfl
      obtain ⟨g, hc', hw', hg⟩ := raise_height hc hw hf a ha hp
      exact ⟨g, hc', strict g hc' hw', hg⟩
  obtain ⟨_, _, h, h'⟩ := build l hd hpath
  exact (not_lt_of_ge hlen) (h l h')

-- When the vertices have a strictly increasing grade, use the longest path
-- ending at each vertex to bound the grade by the lengths of trails.
private lemma compress_grade (b : ℕ) (g : V → ℕ) (hg : ∀ i, g (s i) < g (t i))
    (hshort : ∀ p : List A, p.Nodup → p.IsChain (fun a c => t a = s c) → p.length < b) :
    ∃ r : V → ℕ, (∀ i, r (s i) < r (t i)) ∧ ∀ v, r v < b := by
  classical
  let P := fun v n => ∃ p : List A, p.IsChain (fun a c => t a = s c) ∧
    (∀ x ∈ p.getLast?, t x = v) ∧ p.length = n
  have hlen (p : List A) (hp : p.IsChain (fun a c => t a = s c)) : p.length < b := by
    have hc : p.IsChain (fun a c => t a = s c ∧ g (s a) < g (s c)) :=
      hp.imp (fun a _ h => ⟨h, by rw [← h]; exact hg a⟩)
    exact hshort p (step_bound (f := fun a => g (s a)) hc) hp
  let r := fun v => Nat.findGreatest (P v) b
  have hr (v) : P v (r v) :=
    Nat.findGreatest_spec (Nat.zero_le _) (show P v 0 from ⟨[], by simp⟩)
  refine ⟨r, ?_, ?_⟩
  · intro i
    obtain ⟨p, hp, hl, h⟩ := hr (s i)
    have hc : (p ++ [i]).IsChain (fun a c => t a = s c) := by
      refine hp.append (by simp) ?_
      intro x hx y hy
      have he : i = y := by simpa using hy
      exact he ▸ hl x hx
    have hpi : P (t i) (r (s i) + 1) := by
      refine ⟨p ++ [i], hc, ?_, by simp [h]⟩
      intro x hx
      have he : i = x := by simpa using hx
      exact congrArg t he.symm
    have hb := hlen (p ++ [i]) hc
    simp only [List.length_append, List.length_singleton, h] at hb
    exact Nat.le_findGreatest hb.le hpi
  · intro v
    obtain ⟨p, hp, _, h⟩ := hr v
    exact h ▸ hlen p hp

end

section
variable {A : Type} [Ring A] {B : Type u} [Ring B]
  {ι : Type u} (φ : A →+* B) (c : ι → B) (p : ι → B →+ A)
  {E : Type} [AddCommGroup E] [Module A E] {F : Type u} [AddCommGroup F] [Module B F]

-- For a finite free cover one can test projectivity by an endomorphism
-- lifting the identity that kills the kernel.
private lemma proj_witness {A : Type*} [Ring A] {E : Type*} [AddCommGroup E] [Module A E]
    {d : ℕ} (f : (Fin d → A) →ₗ[A] E)
    (hs : Function.Surjective f) :
    Module.Projective A E ↔ ∃ T : (Fin d → A) →ₗ[A] (Fin d → A),
      (∀ x, f (T x) = f x) ∧ (∀ x, f x = 0 → T x = 0) := by
  rw [Module.Projective.iff_split_of_projective f hs]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.comp f, fun x => LinearMap.congr_fun hi (f x), fun x hx => by
      rw [LinearMap.comp_apply, hx, map_zero]⟩
  · rintro ⟨T, hT, hz⟩
    let g := f.quotKerEquivOfSurjective hs
    let t := f.ker.liftQ T (by intro x hx; exact hz x hx)
    refine ⟨t.comp g.symm.toLinearMap, LinearMap.ext ?_⟩
    intro x
    obtain ⟨a, rfl⟩ := hs x
    have h : g.symm (f a) = Submodule.Quotient.mk a := g.symm_apply_apply (f.ker.mkQ a)
    change f (t (g.symm (f a))) = f a
    rw [h]
    exact hT a

private lemma coords_reconstruct {d : ℕ}
    (h : ∀ b : B, ∃ s : Finset ι, (∀ i ∉ s, p i b = 0) ∧ b = ∑ i ∈ s, c i * φ (p i b))
    (x : Fin d → B) :
    ∃ s : Finset ι, x = ∑ i ∈ s, c i • (fun a => φ (p i (x a))) := by
  classical
  choose S hz hr using h
  let T := Finset.univ.biUnion (fun j => S (x j))
  refine ⟨T, ?_⟩
  funext j
  rw [Finset.sum_apply]
  change x j = ∑ i ∈ T, c i * φ (p i (x j))
  apply (hr (x j)).trans
  refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun j => S (x j))
    (Finset.mem_univ j)) ?_
  intro i _ hi
  rw [hz _ _ hi, map_zero, mul_zero]

private lemma change_matrix {d : ℕ} (T : (Fin d → A) →ₗ[A] (Fin d → A)) :
    ∃ U : (Fin d → B) →ₗ[B] (Fin d → B), ∀ x,
      U (fun j => φ (x j)) = fun j => φ (T x j) := by
  let v := fun j : Fin d => Pi.single (M := fun _ => A) j (1 : A)
  let w := fun j (k : Fin d) => φ (T (v j) k)
  refine ⟨Fintype.linearCombination B w, ?_⟩
  intro x
  have hx : (∑ j, x j • v j) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [v]
    · intro i _ h
      simp [v, Ne.symm h]
    · simp
  have ht : T x = ∑ j, x j • T (v j) := by
    conv => lhs; rw [← hx, map_sum]
    simp only [map_smul]
  funext j
  rw [Fintype.linearCombination_apply, ht, Finset.sum_apply, Finset.sum_apply, map_sum]
  simp [w]

set_option maxHeartbeats 600000 in
private lemma proj_transfer [Nonempty ι] {d : ℕ}
    (hc : ∀ i r, c i * φ r = φ r * c i)
    (hl : ∀ i r b, p i (φ r * b) = r * p i b)
    (hr : ∀ i b r, p i (b * φ r) = p i b * r)
    (ho : ∀ i, p i (c i) = 1)
    (hb : ∀ b : B, ∃ s : Finset ι, (∀ i ∉ s, p i b = 0) ∧ b = ∑ i ∈ s, c i * φ (p i b))
    (f : (Fin d → A) →ₗ[A] E) (g : (Fin d → B) →ₗ[B] F)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (e : E →+ F) (q : ι → F →+ E)
    (he : ∀ x, g (fun a => φ (x a)) = e (f x))
    (hq : ∀ i y, f (fun a => p i (y a)) = q i (g y)) :
    Module.Projective A E ↔ Module.Projective B F := by
  classical
  rw [proj_witness f hf, proj_witness g hg]
  constructor
  · rintro ⟨T, hT, h0⟩
    obtain ⟨U, hU⟩ := change_matrix φ T
    refine ⟨U, ?_, ?_⟩
    · intro x
      obtain ⟨s, hs⟩ := coords_reconstruct φ c p hb x
      conv => lhs; rw [hs, map_sum, map_sum]
      conv => rhs; rw [hs, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hU, map_smul, he, hT, map_smul, he]
    · intro x hx
      obtain ⟨s, hs⟩ := coords_reconstruct φ c p hb x
      rw [hs, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      have h := hq i x
      rw [hx, map_zero] at h
      rw [map_smul, hU, h0 _ h]
      funext a
      simp
  · rintro ⟨U, hU, h0⟩
    let i := Classical.arbitrary ι
    let T : (Fin d → A) →ₗ[A] (Fin d → A) :=
      { toFun := fun x a => p i (U (c i • (fun j => φ (x j))) a)
        map_add' := by
          intro x y
          have h : (fun j => φ ((x+y) j)) = (fun j => φ (x j)) + (fun j => φ (y j)) :=
            funext fun j => map_add φ _ _
          rw [h, smul_add, map_add]
          funext a
          exact map_add (p i) _ _
        map_smul' := by
          intro r x
          have h : c i • (fun j => φ ((r • x) j)) =
              φ r • (c i • (fun j => φ (x j))) := by
            funext j
            change c i * φ (r * x j) = φ r * (c i * φ (x j))
            rw [map_mul, ← mul_assoc, hc, mul_assoc]
          rw [h, map_smul]
          exact funext fun j => hl _ _ _ }
    refine ⟨T, ?_, ?_⟩
    · intro x
      let y := c i • (fun j => φ (x j))
      have h := (hq i (U y)).trans ((congrArg (q i) (hU y)).trans (hq i y).symm)
      have heq : (fun a => p i (y a)) = x := by
        funext a
        change p i (c i * φ (x a)) = x a
        rw [hr, ho, one_mul]
      rw [heq] at h
      exact h
    · intro x hx
      have h : g (c i • (fun j => φ (x j))) = 0 := by
        rw [map_smul, he, hx, map_zero, smul_zero]
      funext a
      change p i (U _ a) = 0
      rw [h0 _ h, Pi.zero_apply, map_zero]

-- Transport a resolution one cover at a time. Coordinates of a relation
-- upstairs are relations downstairs, and all have finite joint support.
set_option maxHeartbeats 900000 in
private lemma change_pd [Nonempty ι] [IsNoetherianRing A]
    (hc : ∀ i r, c i * φ r = φ r * c i)
    (hl : ∀ i r b, p i (φ r * b) = r * p i b)
    (hr : ∀ i b r, p i (b * φ r) = p i b * r)
    (ho : ∀ i, p i (c i) = 1)
    (hb : ∀ b : B, ∃ s : Finset ι, (∀ i ∉ s, p i b = 0) ∧ b = ∑ i ∈ s, c i * φ (p i b))
    (n : ℕ) [Module.Finite A E] (e : E →+ F) (q : ι → F →+ E)
    (he : ∀ r x, e (r • x) = φ r • e x)
    (hq : ∀ i b x, q i (b • e x) = p i b • x)
    (hs : ∀ y, ∃ s : Finset ι, y = ∑ i ∈ s, c i • e (q i y)) :
    projectiveDimension (ModuleCat.of A E) ≤ ↑(n : ℕ∞) ↔
    projectiveDimension (ModuleCat.of B F) ≤ ↑(n : ℕ∞) := by
  classical
  induction n generalizing E F
  all_goals
    obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := E)
    let f := Fintype.linearCombination A v
    let g := Fintype.linearCombination B (fun j => e (v j))
    have hf : Function.Surjective f := LinearMap.range_eq_top.mp
      ((Fintype.range_linearCombination A v).trans hv)
    have hem (x : Fin d → A) : g (fun j => φ (x j)) = e (f x) := by
      simp only [g, f, Fintype.linearCombination_apply, map_sum, he]
    have hqm (i) (y : Fin d → B) : f (fun j => p i (y j)) = q i (g y) := by
      simp only [g, f, Fintype.linearCombination_apply, map_sum, hq]
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨s, hy⟩ := hs y
      choose x hx using fun i => hf (q i y)
      refine ⟨∑ i ∈ s, c i • (fun j => φ (x i j)), ?_⟩
      rw [map_sum]
      exact (Finset.sum_congr rfl fun i _ => by rw [map_smul, hem, hx]).trans hy.symm
  case zero =>
    rw [WithBot.coe_natCast, projectiveDimension_le_iff _ 0, projectiveDimension_le_iff _ 0,
      ← projective_iff_hasProjectiveDimensionLE_zero, ← projective_iff_hasProjectiveDimensionLE_zero,
      ← IsProjective.iff_projective, ← IsProjective.iff_projective]
    exact proj_transfer φ c p hc hl hr ho hb f g hf hg e q hem hqm
  case succ =>
    rename_i n ih _ _ _ _ _
    have hp : Projective f.shortComplexKer.X₂ := (IsProjective.iff_projective _).mp inferInstance
    have hp' : Projective g.shortComplexKer.X₂ := (IsProjective.iff_projective _).mp inferInstance
    refine (syzygy_bound (LinearMap.shortExact_shortComplexKer hf) hp n).trans
      (Iff.trans ?_ (syzygy_bound (LinearMap.shortExact_shortComplexKer hg) hp' n).symm)
    let e' : f.ker →+ g.ker := AddMonoidHom.mk'
      (fun x => ⟨fun a => φ (x.val a), by
        rw [LinearMap.mem_ker, hem, show f x.val = 0 from x.property, map_zero]⟩)
      (fun x y => Subtype.ext (funext fun j => map_add φ _ _))
    let q' : ι → g.ker →+ f.ker := fun i => AddMonoidHom.mk'
      (fun x => ⟨fun a => p i (x.val a), by
        rw [LinearMap.mem_ker, hqm, show g x.val = 0 from x.property, map_zero]⟩)
      (fun x y => Subtype.ext (funext fun j => map_add (p i) _ _))
    refine ih e' q' ?_ ?_ ?_
    · exact fun r x => Subtype.ext (funext fun j => map_mul φ _ _)
    · exact fun i b x => Subtype.ext (funext fun j => hr i b _)
    · intro y
      obtain ⟨s, hy⟩ := coords_reconstruct φ c p hb y.val
      refine ⟨s, Subtype.ext ?_⟩
      rw [Submodule.coe_sum]
      exact hy

private lemma change_ideal_pd [Nonempty ι] [IsNoetherianRing A]
    (hc : ∀ i r, c i * φ r = φ r * c i)
    (hl : ∀ i r b, p i (φ r * b) = r * p i b)
    (hr : ∀ i b r, p i (b * φ r) = p i b * r)
    (ho : ∀ i, p i (c i) = 1)
    (hb : ∀ b : B, ∃ s : Finset ι, (∀ i ∉ s, p i b = 0) ∧ b = ∑ i ∈ s, c i * φ (p i b))
    (I : Ideal A) (J : Ideal B)
    (he : ∀ a ∈ I, φ a ∈ J) (hp : ∀ i b, b ∈ J → p i b ∈ I) (n : ℕ) :
    projectiveDimension (ModuleCat.of A I) ≤ ↑(n : ℕ∞) ↔
      projectiveDimension (ModuleCat.of B J) ≤ ↑(n : ℕ∞) := by
  let e : I →+ J := AddMonoidHom.mk' (fun x => ⟨φ x.val, he _ x.property⟩)
    (fun x y => Subtype.ext (map_add φ _ _))
  let q : ι → J →+ I := fun i => AddMonoidHom.mk' (fun x => ⟨p i x.val, hp _ _ x.property⟩)
    (fun x y => Subtype.ext (map_add (p i) _ _))
  refine change_pd φ c p hc hl hr ho hb n e q ?_ ?_ ?_
  · exact fun r x => Subtype.ext (map_mul φ _ _)
  · exact fun i b x => Subtype.ext (hr _ _ _)
  · intro y
    obtain ⟨s, _, hy⟩ := hb y.val
    refine ⟨s, Subtype.ext ?_⟩
    rw [Submodule.coe_sum]
    exact hy

end
section
open scoped TensorProduct
universe v
variable {V : Type} [Quiver.{0} V] [Fintype V]
  {k : Type} [Field k] {L : Type u} [Field L] [Algebra k L]

section
variable {A : Type} [Ring A] [Algebra k A] {ι : Type u}

-- Use a vector space basis of the extension field. Its pure tensors are
-- central over the small algebra, and coefficient maps respect both actions.
private lemma tensor_coords (b : Module.Basis ι k L) :
    let φ : A →+* L ⊗[k] A := Algebra.TensorProduct.includeRight.toRingHom
    let c := fun i => (b i) ⊗ₜ[k] (1 : A)
    ∃ p : ι → (L ⊗[k] A) →+ A, (∀ i (s : L) a, p i (s ⊗ₜ[k] a) = b.coord i s • a) ∧
      (∀ i r, c i * φ r = φ r * c i) ∧
      (∀ i r x, p i (φ r * x) = r * p i x) ∧
      (∀ i x r, p i (x * φ r) = p i x * r) ∧
      (∀ i, p i (c i) = 1) ∧
      ∀ x, ∃ s : Finset ι, (∀ i ∉ s, p i x = 0) ∧ x = ∑ i ∈ s, c i * φ (p i x) := by
  classical
  intro φ c
  let p := fun i => ((TensorProduct.lid k A).toLinearMap.comp ((b.coord i).rTensor A)).toAddMonoidHom
  have ht (i : ι) (s : L) (a : A) : p i (s ⊗ₜ[k] a) = b.coord i s • a := by
    simp [p]
  have hi (r : A) : φ r = (1 : L) ⊗ₜ[k] r := rfl
  have hm (i) (a : A) : c i * φ a = b i ⊗ₜ[k] a := by
    rw [hi]
    simp [c, Algebra.TensorProduct.tmul_mul_tmul]
  refine ⟨p, ht, ?_, ?_, ?_, ?_, ?_⟩
  · intro i r
    rw [hm, hi]
    simp [c, Algebra.TensorProduct.tmul_mul_tmul]
  · intro i r x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      rw [hi, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ht, ht, mul_smul_comm]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  · intro i x r
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      rw [hi, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ht, ht, smul_mul_assoc]
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  · intro i
    change p i (b i ⊗ₜ[k] (1 : A)) = 1
    rw [ht]
    simp [Module.Basis.coord_apply]
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨∅, by simp⟩
    | tmul s a =>
      refine ⟨(b.repr s).support, ?_, ?_⟩
      · intro i h
        rw [ht, Module.Basis.coord_apply, Finsupp.notMem_support_iff.mp h, zero_smul]
      · calc
          _ = (∑ i ∈ (b.repr s).support, (b.repr s i) • b i) ⊗ₜ[k] a := by
            have he := b.linearCombination_repr s
            rw [Finsupp.linearCombination_apply] at he
            exact congrArg (fun r => r ⊗ₜ[k] a) he.symm
          _ = _ := by
            rw [TensorProduct.sum_tmul]
            exact Finset.sum_congr rfl fun i _ => by
              rw [hm, ht, Module.Basis.coord_apply, TensorProduct.smul_tmul]
    | add x y hx hy =>
      obtain ⟨s, hs, ex⟩ := hx
      obtain ⟨t, ht, ey⟩ := hy
      refine ⟨s ∪ t, ?_, ?_⟩
      · intro i h
        simp only [Finset.mem_union, not_or] at h
        rw [map_add, hs _ h.1, ht _ h.2, add_zero]
      · have h1 : x = ∑ i ∈ s ∪ t, c i * φ (p i x) := by
          refine ex.trans (Finset.sum_subset Finset.subset_union_left ?_)
          intro i _ h
          rw [hs _ h, map_zero, mul_zero]
        have h2 : y = ∑ i ∈ s ∪ t, c i * φ (p i y) := by
          refine ey.trans (Finset.sum_subset Finset.subset_union_right ?_)
          intro i _ h
          rw [ht _ h, map_zero, mul_zero]
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) h1 h2

end

-- The generator relations give the universal property over any field.
private lemma realize_path {F : Type v} [Field F] {D : Type u} [Ring D] [Algebra F D]
    (e : V → D) (a : Arrow V → D)
    (hu : ∑ v, e v = 1) (hi : ∀ v, e v * e v = e v)
    (ho : ∀ v w, v ≠ w → e v * e w = 0)
    (hs : ∀ i, e i.1 * a i = a i) (ht : ∀ i, a i * e i.2.1 = a i) :
    ∃ f : PathAlgebra V F →ₐ[F] D,
      ∀ x, f (RingQuot.mkAlgHom F (PathRelation V F) (FreeAlgebra.ι F x)) = Sum.elim e a x := by
  let t := FreeAlgebra.lift F (Sum.elim e a)
  have h : ∀ ⦃x y⦄, PathRelation V F x y → t x = t y := by
    intro x y hxy
    cases hxy with
    | unit => simpa [t, vertex] using hu
    | idempotent v => simpa [t, vertex] using hi v
    | orthogonal v w hn => simpa [t, vertex] using ho v w hn
    | source i => simpa [t, vertex, edge] using hs i
    | target i => simpa [t, vertex, edge] using ht i
  refine ⟨RingQuot.liftAlgHom F ⟨t, h⟩, fun x => ?_⟩
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

private lemma path_induce {F : Type v} [Field F] {D : Type u} [Ring D] [Algebra F D]
    {C : Type*} [Field C] (q : PathAlgebra V C →+* D) :
    ∃ f : PathAlgebra V F →ₐ[F] D,
      ∀ x, f (RingQuot.mkAlgHom F (PathRelation V F) (FreeAlgebra.ι F x)) =
        q (RingQuot.mkAlgHom C (PathRelation V C) (FreeAlgebra.ι C x)) := by
  let π := RingQuot.mkAlgHom C (PathRelation V C)
  let φ := q.comp π.toRingHom
  let e := fun v => φ (vertex V C v)
  let a := fun i => φ (edge V C i)
  have unit_rel : ∑ v, e v = 1 := by
    rw [show (∑ v, e v) = φ (∑ v, vertex V C v) from (map_sum φ _ _).symm]
    exact (congrArg q (RingQuot.mkAlgHom_rel C (PathRelation.unit (V := V) (k := C)))).trans
      (map_one φ)
  have hid (v) : e v * e v = e v := (map_mul φ _ _).symm.trans
    (congrArg q (RingQuot.mkAlgHom_rel C (PathRelation.idempotent v)))
  have ho (v w) (h : v ≠ w) : e v * e w = 0 := (map_mul φ _ _).symm.trans
    ((congrArg q (RingQuot.mkAlgHom_rel C (PathRelation.orthogonal v w h))).trans (map_zero φ))
  have hs (i : Arrow V) : e i.1 * a i = a i := (map_mul φ _ _).symm.trans
    (congrArg q (RingQuot.mkAlgHom_rel C (PathRelation.source i)))
  have ht (i : Arrow V) : a i * e i.2.1 = a i := (map_mul φ _ _).symm.trans
    (congrArg q (RingQuot.mkAlgHom_rel C (PathRelation.target i)))
  obtain ⟨f, hf⟩ := realize_path (F := F) e a unit_rel hid ho hs ht
  exact ⟨f, fun x => by cases x <;> exact hf _⟩

private lemma small_inclusion (V : Type) [Quiver.{0} V] [Fintype V]
    (k : Type) [Field k] (L : Type u) [Field L] [Algebra k L] :
    ∃ f : PathAlgebra V k →+* PathAlgebra V L,
      (∀ c, f (algebraMap k _ c) = algebraMap L _ (algebraMap k L c)) ∧
      ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
        RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x) := by
  let _ : Algebra k (PathAlgebra V L) :=
    ((algebraMap L (PathAlgebra V L)).comp (algebraMap k L)).toAlgebra'
      (fun r x => Algebra.commutes _ x)
  obtain ⟨f, hf⟩ := path_induce (F := k) (RingHom.id (PathAlgebra V L))
  exact ⟨f.toRingHom, f.commutes, hf⟩

private lemma span_product {A : Type} [Ring A] {B : Type u} [Ring B] [Algebra L B]
    (g : A →+* B) {X Y Z : Set A} (h : ∀ x ∈ X, ∀ y ∈ Y, x * y ∈ Z)
    {x y : B} (hx : x ∈ Submodule.span L (g '' X)) (hy : y ∈ Submodule.span L (g '' Y)) :
    x * y ∈ Submodule.span L (g '' Z) := by
  let N := Submodule.span L (g '' Z)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      rw [← map_mul]
      exact Submodule.subset_span ⟨_, h _ hr _ ht, rfl⟩
    | zero => rw [mul_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact N.add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact N.smul_mem _ hx
  | zero => rw [zero_mul]; exact N.zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact N.add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact N.smul_mem _ hx

variable (f : PathAlgebra V k →+* PathAlgebra V L)

private lemma path_span
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) (y : PathAlgebra V L) :
    y ∈ Submodule.span L (f '' Set.univ) := by
  let π := RingQuot.mkAlgHom L (PathRelation V L)
  let M := Submodule.span L (f '' Set.univ)
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective L (PathRelation V L) y
  change π z ∈ M
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    rw [π.commutes]
    have h : f 1 ∈ M := Submodule.subset_span ⟨1, Set.mem_univ _, rfl⟩
    simpa [Algebra.smul_def] using M.smul_mem r h
  | grade1 x => exact Submodule.subset_span ⟨_, Set.mem_univ _, hfgen x⟩
  | mul x y hx hy =>
    rw [map_mul]
    exact span_product f (fun _ _ _ _ => Set.mem_univ _) hx hy
  | add x y hx hy =>
    rw [map_add]
    exact M.add_mem hx hy

private lemma arrow_spans
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) (x : PathAlgebra V L) (hx : x ∈ arrowIdeal V L) :
    x ∈ Submodule.span L (f '' (arrowIdeal V k : Set (PathAlgebra V k))) := by
  let N := Submodule.span L (f '' (arrowIdeal V k : Set (PathAlgebra V k)))
  have ht : (arrowIdeal V k).IsTwoSided := by unfold arrowIdeal; infer_instance
  have h := TwoSidedIdeal.mem_asIdeal.mp hx
  refine TwoSidedIdeal.span_induction (p := fun y _ => y ∈ N) ?_ N.zero_mem
    (fun _ _ _ _ => N.add_mem) (fun _ _ => N.neg_mem) ?_ ?_ h
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, TwoSidedIdeal.mem_asIdeal.mpr
      (TwoSidedIdeal.subset_span (Set.mem_range_self i)), hfgen (Sum.inr i)⟩
  · intro a x _ hx'
    exact span_product f (fun u _ _ hv => (arrowIdeal V k).mul_mem_left u hv)
      (path_span f hfgen a) hx'
  · intro a x _ hx'
    exact span_product f (fun _ hu v _ => (arrowIdeal V k).mul_mem_right v hu)
      hx' (path_span f hfgen a)

private lemma arrow_forward
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) (x : PathAlgebra V k) (hx : x ∈ arrowIdeal V k) :
    f x ∈ arrowIdeal V L := by
  let N := arrowIdeal V L
  have ht : (arrowIdeal V L).IsTwoSided := by unfold arrowIdeal; infer_instance
  have h := TwoSidedIdeal.mem_asIdeal.mp hx
  refine TwoSidedIdeal.span_induction (p := fun y _ => f y ∈ N) ?_ ?_ ?_ ?_ ?_ ?_ h
  · rintro _ ⟨i, rfl⟩
    change f (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (Sum.inr i))) ∈ N
    rw [hfgen]
    exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_range_self i))
  · rw [map_zero]; exact N.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]; exact N.add_mem ha hb
  · intro x _ hx'
    rw [map_neg]; exact N.neg_mem hx'
  · intro a x _ hx'
    rw [map_mul]; exact N.mul_mem_left _ hx'
  · intro a x _ hx'
    rw [map_mul]; exact N.mul_mem_right _ hx'

private lemma ideals_span {A : Type} [Ring A] {B : Type u} [Ring B] [Algebra L B]
    (g : A →+* B) (I : Ideal A) (J : Ideal B)
    (hu : ∀ x, x ∈ Submodule.span L (g '' Set.univ))
    (hv : ∀ x ∈ J, x ∈ Submodule.span L (g '' (I : Set A))) (n : ℕ) (x : B) (hx : x ∈ J ^ n) :
    x ∈ Submodule.span L (g '' (↑(I ^ n) : Set A)) := by
  induction n generalizing x with
  | zero =>
    have h0 : I^0 = ⊤ := @Ideal.one_eq_top A _
    rw [h0]
    exact hu _
  | succ n ih =>
    refine Submodule.mul_induction_on (M := J ^ n) (N := J)
      (C := fun y => y ∈ Submodule.span L (g '' (↑(I ^ (n+1)) : Set A))) hx ?_ ?_
    · intro a ha b hb
      exact span_product g (fun _ hm _ hn => Ideal.mul_mem_mul hm hn) (ih _ ha) (hv _ hb)
    · exact fun _ _ => Submodule.add_mem _

private lemma ideals_push {A : Type} [Ring A] {B : Type u} [Ring B]
    (g : A →+* B) (I : Ideal A) (J : Ideal B)
    (hu : ∀ x ∈ I, g x ∈ J) (n : ℕ) (x : A) (hx : x ∈ I ^ n) :
    g x ∈ J ^ n := by
  induction n generalizing x with
  | zero =>
    have h0 : J^0 = ⊤ := @Ideal.one_eq_top B _
    rw [h0]; exact Submodule.mem_top
  | succ n ih =>
    refine Submodule.mul_induction_on (M := I ^ n) (N := I)
      (C := fun y => g y ∈ J ^ (n+1)) hx ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih _ ha) (hu _ hb)
    · intro a b ha hb
      rw [map_add]; exact Submodule.add_mem _ ha hb

private lemma expand_path
  (hf : ∀ r, f (algebraMap k _ r) = algebraMap L _ (algebraMap k L r))
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) {ι : Type u} (b : Module.Basis ι k L) (x : PathAlgebra V L) :
    ∃ (S : Finset ι) (z : ι → PathAlgebra V k), x = ∑ i ∈ S, b i • f (z i) := by
  classical
  obtain ⟨c, t, h, _, rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.mp (path_span f hfgen x)
  choose g _ hg using fun a : ↥t => h a.property
  let S := t.biUnion fun a => (b.repr (c a)).support
  refine ⟨S, fun i => ∑ a : ↥t, b.coord i (c a) • g a, ?_⟩
  rw [← Finset.sum_attach]
  simp only [map_sum, Finset.smul_sum]
  rw [Finset.sum_comm (s := S)]
  change ∑ a : ↥t, c a • a.val = _
  apply Finset.sum_congr rfl
  intro a _
  have hsum : ∑ i ∈ S, b.coord i (c a) • b i = c a := by
    have he := b.linearCombination_repr (c a)
    rw [Finsupp.linearCombination_apply] at he
    refine Eq.trans ?_ he
    exact (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun a => (b.repr (c a)).support) a.property) (fun i r => r • b i)
      (by intros; exact zero_smul _ _)).symm
  calc
    _ = (∑ i ∈ S, b.coord i (c a) • b i) • a.val := by rw [hsum]
    _ = _ := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def (b.coord i (c a)) (g a), map_mul, hf, hg]
      simp only [Algebra.smul_def, map_mul, mul_assoc, mul_comm (algebraMap k L _)]

private lemma lift_path
  (hf : ∀ r, f (algebraMap k _ r) = algebraMap L _ (algebraMap k L r))
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) {A : Type} [Ring A] [Algebra k A] (q : PathAlgebra V k →+* A)
    (hq : ∀ c, q (algebraMap k _ c) = algebraMap k A c)
    (hs : Function.Surjective q) :
    ∃ χ : PathAlgebra V L →ₐ[L] (L ⊗[k] A), Function.Surjective χ ∧
      ∀ x, χ (f x) = (1 : L) ⊗ₜ[k] q x := by
  let inc : A →ₐ[k] L ⊗[k] A := Algebra.TensorProduct.includeRight
  obtain ⟨χ, hχ⟩ := path_induce (F := L) (inc.toRingHom.comp q)
  have base (x) : χ (f x) = inc (q x) := by
    let π := RingQuot.mkAlgHom k (PathRelation V k)
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (PathRelation V k) x
    change χ (f (π z)) = inc (q (π z))
    induction z using FreeAlgebra.induction with
    | grade0 r =>
      rw [π.commutes, hf, χ.commutes, hq, inc.commutes]
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
      change algebraMap k L r ⊗ₜ[k] (1 : A) = (1 : L) ⊗ₜ[k] algebraMap k A r
      simpa [Algebra.smul_def] using TensorProduct.smul_tmul (R := k) r (1 : L) (1 : A)
    | grade1 i =>
      rw [show f (π (FreeAlgebra.ι k i)) = _ from hfgen i]
      exact hχ i
    | mul x y hx hy => simp only [map_mul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨χ, ?_, base⟩
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a+b, map_add _ _ _⟩
  | tmul r a =>
    obtain ⟨x, rfl⟩ := hs a
    refine ⟨r • f x, ?_⟩
    rw [map_smul, base]
    change r • ((1 : L) ⊗ₜ[k] q x) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

-- After expansion in basis coordinates the kernel equations decouple.
private lemma lift_ker
  (hf : ∀ r, f (algebraMap k _ r) = algebraMap L _ (algebraMap k L r))
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) {A : Type} [Ring A] [Algebra k A] (q : PathAlgebra V k →+* A)
    (χ : PathAlgebra V L →ₐ[L] (L ⊗[k] A))
    (hχ : ∀ x, χ (f x) = (1 : L) ⊗ₜ[k] q x) (x : PathAlgebra V L) :
    χ x = 0 ↔ x ∈ Submodule.span L (f '' {z | q z = 0}) := by
  classical
  constructor
  · intro hx
    let b := Module.Free.chooseBasis k L
    obtain ⟨S, z, hxz⟩ := expand_path f hf hfgen b x
    obtain ⟨p, ht, _⟩ := tensor_coords (A := A) b
    rw [hxz, map_sum] at hx
    rw [hxz]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    refine Submodule.subset_span ⟨z i, ?_, rfl⟩
    have h := congrArg (p i) hx
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h
    · rw [map_smul, hχ, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ht] at h
      simpa [Module.Basis.coord_apply] using h
    · intro j _ hj
      rw [map_smul, hχ, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ht]
      simp [Module.Basis.coord_apply, Ne.symm hj]
    · exact fun h => (h hi).elim
  · intro h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      rw [hχ, show q z = 0 from hz, TensorProduct.tmul_zero]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]

private lemma equiv_pd {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (I : Ideal R) (J : Ideal S) (h : ∀ x, x ∈ I ↔ e x ∈ J) :
    projectiveDimension (ModuleCat.of R I) = projectiveDimension (ModuleCat.of S J) := by
  have h₁ : RingHomInvPair (e : R →+* S) (e.symm : S →+* R) :=
    ⟨RingHom.ext fun x => e.symm_apply_apply x, RingHom.ext fun y => e.apply_symm_apply y⟩
  have h₂ : RingHomInvPair (e.symm : S →+* R) (e : R →+* S) := ⟨h₁.comp_eq₂, h₁.comp_eq⟩
  apply ModuleCat.projectiveDimension_eq_of_semiLinearEquiv e
  exact {
    toFun := fun x => ⟨e x.val, (h _).mp x.property⟩
    invFun := fun y => ⟨e.symm y.val, (h _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
    map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
    map_smul' := fun r x => Subtype.ext (map_mul e r x.val) }

private lemma quotient_map_pd {P B : Type u} [Ring P] [Ring B]
    (J : Ideal P) (χ : P →+* B) (hχ : Function.Surjective χ) :
    let U := TwoSidedIdeal.ker χ
    projectiveDimension (ModuleCat.of U.ringCon.Quotient (J.map U.ringCon.mk')) =
      projectiveDimension (ModuleCat.of B (J.map χ)) := by
  intro U
  let e : U.ringCon.Quotient ≃+* B := RingCon.quotientKerEquivOfSurjective χ hχ
  have he (x) : e (U.ringCon.mk' x) = χ x := rfl
  apply equiv_pd e
  intro y
  rw [Ideal.mem_map_iff_of_surjective _ U.ringCon.mk'_surjective,
    Ideal.mem_map_iff_of_surjective _ hχ]
  simp only [← he, e.injective.eq_iff]

set_option maxHeartbeats 900000 in
private lemma tensor_pd
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) {A : Type} [Ring A] [Algebra k A] [IsNoetherianRing A]
    (q : PathAlgebra V k →+* A) (hq : Function.Surjective q)
    (χ : PathAlgebra V L →ₐ[L] (L ⊗[k] A)) (hs : Function.Surjective χ)
    (hχ : ∀ x, χ (f x) = (1 : L) ⊗ₜ[k] q x) (n : ℕ) :
    projectiveDimension (ModuleCat.of A ((arrowIdeal V k).map q)) ≤ ↑(n : ℕ∞) ↔
      projectiveDimension (ModuleCat.of (L ⊗[k] A) ((arrowIdeal V L).map χ.toRingHom)) ≤
        ↑(n : ℕ∞) := by
  classical
  let b := Module.Free.chooseBasis k L
  obtain ⟨p, ht, hc, hl, hr, ho, hb⟩ := tensor_coords (A := A) b
  refine change_ideal_pd _ _ p hc hl hr ho hb _ _ ?_ ?_ n
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hq).mp ha
    exact (Ideal.mem_map_iff_of_surjective χ.toRingHom hs).mpr
      ⟨f x, arrow_forward f hfgen x hx, hχ x⟩
  · intro i y hy
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective χ.toRingHom hs).mp hy
    let J := (arrowIdeal V k).map q
    have aux (z : PathAlgebra V L) (hz : z ∈ Submodule.span L (f '' ↑(arrowIdeal V k))) :
        ∀ l : L, p i (χ (l • z)) ∈ J := by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨w, hw, rfl⟩ := hz
        intro l
        rw [map_smul, hχ, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ht, Algebra.smul_def]
        exact J.mul_mem_left _ (Ideal.mem_map_of_mem _ hw)
      | zero => intro l; simp
      | add z w _ _ hz hw =>
        intro l
        rw [smul_add, map_add, map_add]
        exact J.add_mem (hz _) (hw _)
      | smul r z _ hz => intro l; rw [← mul_smul]; exact hz _
    have h := aux x (arrow_spans f hfgen x hx) 1
    rw [one_smul] at h
    exact h

-- The quotient upstairs is the tensor product of the quotient downstairs.
-- This proves both contraction and invariance of the projective bounds.
set_option maxHeartbeats 900000 in
private lemma extend_ideal
  (hf : ∀ r, f (algebraMap k _ r) = algebraMap L _ (algebraMap k L r))
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) (I : TwoSidedIdeal (PathAlgebra V k)) :
    ∃ U : TwoSidedIdeal (PathAlgebra V L),
      (∀ y, y ∈ U ↔ y ∈ Submodule.span L (f '' (I : Set (PathAlgebra V k)))) ∧
      (∀ x, f x ∈ U ↔ x ∈ I) ∧
      (IsNoetherianRing I.ringCon.Quotient → ∀ n : ℕ,
        projectiveDimension (ModuleCat.of I.ringCon.Quotient
            ((arrowIdeal V k).map I.ringCon.mk')) ≤ ↑(n : ℕ∞) ↔
          projectiveDimension (ModuleCat.of U.ringCon.Quotient
            ((arrowIdeal V L).map U.ringCon.mk')) ≤ ↑(n : ℕ∞)) := by
  classical
  let A := I.ringCon.Quotient
  let q := I.ringCon.mk'
  let κ := q.comp (algebraMap k (PathAlgebra V k))
  have hc (c : k) (x : A) : κ c * x = x * κ c := by
    obtain ⟨r, rfl⟩ := I.ringCon.mk'_surjective x
    exact (map_mul q _ _).symm.trans ((congrArg q (Algebra.commutes c r)).trans (map_mul q _ _))
  let _ : Algebra k A := κ.toAlgebra' hc
  have hI (x) : x ∈ I ↔ q x = 0 := (I.mem_iff x).trans I.ringCon.eq.symm
  obtain ⟨χ, hs, hχ⟩ := lift_path f hf hfgen q (fun _ => rfl) I.ringCon.mk'_surjective
  let U := TwoSidedIdeal.ker χ.toRingHom
  have hU (x) : x ∈ U ↔ χ x = 0 := TwoSidedIdeal.mem_ker χ.toRingHom
  refine ⟨U, ?_, ?_, ?_⟩
  · intro y
    rw [hU, lift_ker f hf hfgen q χ hχ,
      show (I : Set (PathAlgebra V k)) = {z | q z = 0} from Set.ext hI]
  · intro x
    rw [hU, hχ, hI]
    refine ⟨fun h => ?_, fun h => by rw [h, TensorProduct.tmul_zero]⟩
    let b := Module.Free.chooseBasis k L
    let i := Classical.arbitrary (Module.Free.ChooseBasisIndex k L)
    obtain ⟨p, ht, _⟩ := tensor_coords (A := A) b
    have h' := congrArg (fun y : L ⊗[k] A => p i (b i • y)) h
    change p i (b i • ((1 : L) ⊗ₜ[k] q x)) = p i (b i • 0) at h'
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ht, smul_zero, map_zero] at h'
    simpa [Module.Basis.coord_apply] using h'
  · intro hno n
    have h := quotient_map_pd (arrowIdeal V L) χ.toRingHom hs
    change projectiveDimension (ModuleCat.of U.ringCon.Quotient
        ((arrowIdeal V L).map U.ringCon.mk')) = _ at h
    rw [h]
    exact tensor_pd f hfgen q I.ringCon.mk'_surjective χ hs hχ n

-- Modulo a power of the arrow ideal we need only finitely many relations.
private lemma finite_relations {P : Type u} [Ring P] (B : TwoSidedIdeal P)
    [IsNoetherianRing B.ringCon.Quotient] (U : TwoSidedIdeal P) :
    ∃ t : Set P, t.Finite ∧ t ⊆ U ∧
      ∀ C : TwoSidedIdeal P, B.asIdeal ≤ C.asIdeal → t ⊆ C → U.asIdeal ≤ C.asIdeal := by
  classical
  let q := B.ringCon.mk'
  have hq : Function.Surjective q := B.ringCon.mk'_surjective
  obtain ⟨s, hs, h⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (U.asIdeal.map q))
  have hpre (y : s) : ∃ x, x ∈ U.asIdeal ∧ q x = y.val := by
    refine (Ideal.mem_map_iff_of_surjective q hq).mp ?_
    rw [← h]
    exact Submodule.subset_span y.property
  choose a ha he using hpre
  let _ := hs.fintype
  refine ⟨Set.range a, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact TwoSidedIdeal.mem_asIdeal.mp (ha y)
  · intro C hBC ht x hx
    have hle : U.asIdeal.map q ≤ C.asIdeal.map q := by
      rw [← h]
      apply Submodule.span_le.mpr
      intro y hy
      exact (Ideal.mem_map_iff_of_surjective q hq).mpr
        ⟨a ⟨y, hy⟩, TwoSidedIdeal.mem_asIdeal.mpr (ht (Set.mem_range_self _)), he _⟩
    obtain ⟨z, hz, heq⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp
      (hle (Ideal.mem_map_of_mem q hx))
    have hd : x - z ∈ B.asIdeal := by
      apply TwoSidedIdeal.mem_asIdeal.mpr
      apply (B.mem_iff _).mpr
      apply B.ringCon.eq.mp
      change q (x - z) = q 0
      rw [map_sub, heq, sub_self, map_zero]
    exact (C.asIdeal.sub_mem_iff_left hz).mp (hBC hd)

private lemma finite_scalars (y : PathAlgebra V L) :
    ∃ s : Set L, s.Finite ∧
    ∀ (k : Type) [Field k] [Algebra k L] (f : PathAlgebra V k →+* PathAlgebra V L),
      (∀ r, f (algebraMap k _ r) = algebraMap L _ (algebraMap k L r)) →
      (∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
        RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) →
      s ⊆ Set.range (algebraMap k L) → y ∈ Set.range f := by
  let π := RingQuot.mkAlgHom L (PathRelation V L)
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective L (PathRelation V L) y
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨{r}, Set.finite_singleton _, ?_⟩
    intro k _ _ f hf _ hs
    obtain ⟨c, rfl⟩ := hs (Set.mem_singleton r)
    exact ⟨algebraMap k _ c, (hf c).trans (π.commutes _).symm⟩
  | grade1 x =>
    exact ⟨∅, Set.finite_empty, fun k _ _ f _ hg _ => ⟨_, hg x⟩⟩
  | mul x y hx hy =>
    obtain ⟨s, hsf, hs⟩ := hx
    obtain ⟨t, htf, ht⟩ := hy
    refine ⟨s ∪ t, hsf.union htf, ?_⟩
    intro k _ _ f hf hg hst
    obtain ⟨a, ha⟩ := hs k f hf hg (Set.Subset.trans Set.subset_union_left hst)
    obtain ⟨b, hb⟩ := ht k f hf hg (Set.Subset.trans Set.subset_union_right hst)
    exact ⟨a*b, by rw [map_mul, ha, hb, map_mul]⟩
  | add x y hx hy =>
    obtain ⟨s, hsf, hs⟩ := hx
    obtain ⟨t, htf, ht⟩ := hy
    refine ⟨s ∪ t, hsf.union htf, ?_⟩
    intro k _ _ f hf hg hst
    obtain ⟨a, ha⟩ := hs k f hf hg (Set.Subset.trans Set.subset_union_left hst)
    obtain ⟨b, hb⟩ := ht k f hf hg (Set.Subset.trans Set.subset_union_right hst)
    exact ⟨a+b, by rw [map_add, ha, hb, map_add]⟩

-- The field generated by the finitely many coefficients is countable.
private lemma small_scalars (s : Set L) (hs : s.Finite) :
    ∃ (k : Type) (_ : Field k) (_ : Countable k) (_ : Algebra k L),
      s ⊆ Set.range (algebraMap k L) := by
  classical
  let S := Subfield.closure s
  have hS : Countable S := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max s).trans
      (max_le (Cardinal.mk_le_aleph0_iff.mpr hs.countable) le_rfl))
  let K := Shrink.{0} S
  let e := Shrink.ringEquiv.{0} S
  let _ : Algebra K L := (S.subtype.comp e.toRingHom).toAlgebra
  refine ⟨K, inferInstance, e.injective.countable, inferInstance, ?_⟩
  intro r hr
  let c : S := ⟨r, Subfield.subset_closure hr⟩
  exact ⟨e.symm c, congrArg Subtype.val (e.apply_symm_apply c)⟩

private lemma small_path_range (t : Set (PathAlgebra V L)) (ht : t.Finite) :
    ∃ (k : Type) (_ : Field k) (_ : Countable k) (_ : Algebra k L)
        (f : PathAlgebra V k →+* PathAlgebra V L),
      (∀ c, f (algebraMap k _ c) = algebraMap L _ (algebraMap k L c)) ∧
      (∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
        RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) ∧
      t ⊆ Set.range f := by
  classical
  choose s hs hr using (finite_scalars (V := V) (L := L))
  obtain ⟨k, hk, hn, ha, h⟩ := small_scalars _ (ht.biUnion (t := s) fun y _ => hs y)
  obtain ⟨f, hf, hg⟩ := small_inclusion V k L
  refine ⟨k, hk, hn, ha, f, hf, hg, ?_⟩
  intro y hy
  exact hr y k f hf hg (fun a ha' => h (Set.mem_iUnion.mpr
    ⟨y, Set.mem_iUnion.mpr ⟨hy, ha'⟩⟩))

private lemma span_inside {P : Type u} [Ring P] [Algebra L P] (D : Ideal P)
    {t : Set P} (ht : t ⊆ D) {y : P} (hy : y ∈ Submodule.span L t) : y ∈ D :=
  show y ∈ D.restrictScalars L from (Submodule.span_le.mpr
    (show t ⊆ (D.restrictScalars L : Set P) from ht)) hy

set_option maxHeartbeats 800000 in
private lemma extend_power
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) (I : TwoSidedIdeal (PathAlgebra V k))
    (U : TwoSidedIdeal (PathAlgebra V L))
    (hu : ∀ y, y ∈ U ↔ y ∈ Submodule.span L (f '' (I : Set (PathAlgebra V k))))
    (m : ℕ) (hi : arrowIdeal V k ^ m ≤ I.asIdeal) :
    arrowIdeal V L ^ m ≤ U.asIdeal := by
  intro x hx
  have h : (↑(arrowIdeal V k ^ m) : Set (PathAlgebra V k)) ⊆ I :=
    fun _ h => TwoSidedIdeal.mem_asIdeal.mp (hi h)
  have hs : Submodule.span L (f '' (↑(arrowIdeal V k ^ m) : Set (PathAlgebra V k))) ≤
      Submodule.span L (f '' (I : Set (PathAlgebra V k))) :=
    Submodule.span_mono (Set.image_mono h)
  have hz := ideals_span f (arrowIdeal V k) (arrowIdeal V L) (path_span f hfgen)
    (arrow_spans f hfgen) m x hx
  exact TwoSidedIdeal.mem_asIdeal.mpr ((hu x).mpr (hs hz))

private lemma extend_square
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) (I : TwoSidedIdeal (PathAlgebra V k))
    (U : TwoSidedIdeal (PathAlgebra V L))
    (hu : ∀ y, y ∈ U ↔ y ∈ Submodule.span L (f '' (I : Set (PathAlgebra V k))))
    (hi : I.asIdeal ≤ arrowIdeal V k ^ 2) :
    U.asIdeal ≤ arrowIdeal V L ^ 2 := by
  intro x hx
  refine span_inside _ ?_ ((hu x).mp (TwoSidedIdeal.mem_asIdeal.mp hx))
  rintro _ ⟨a, ha, rfl⟩
  exact ideals_push f (arrowIdeal V k) (arrowIdeal V L) (arrow_forward f hfgen) 2 a
    (hi (TwoSidedIdeal.mem_asIdeal.mpr ha))

private lemma reflect_square
  (hf : ∀ r, f (algebraMap k _ r) = algebraMap L _ (algebraMap k L r))
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) (x : PathAlgebra V k) (hx : f x ∈ arrowIdeal V L ^ 2) :
    x ∈ arrowIdeal V k ^ 2 := by
  have ha : (arrowIdeal V k).IsTwoSided := by unfold arrowIdeal; infer_instance
  let D := (arrowIdeal V k ^ (2 : ℕ)).toTwoSided
  have hd : D.asIdeal = arrowIdeal V k ^ 2 := Ideal.asIdeal_toTwoSided _
  obtain ⟨U, hu, he, _⟩ := extend_ideal f hf hfgen D
  have hi := extend_power f hfgen D U hu 2 hd.ge
  rw [← hd]
  exact TwoSidedIdeal.mem_asIdeal.mpr ((he x).mp (TwoSidedIdeal.mem_asIdeal.mp (hi hx)))

set_option maxHeartbeats 950000 in
private lemma extend_good
  (hf : ∀ r, f (algebraMap k _ r) = algebraMap L _ (algebraMap k L r))
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) [Finite (Arrow V)] (I : TwoSidedIdeal (PathAlgebra V k)) (m : ℕ)
    (hi : arrowIdeal V k ^ m ≤ I.asIdeal) (hi' : I.asIdeal ≤ arrowIdeal V k ^ 2) :
    ∃ U : TwoSidedIdeal (PathAlgebra V L),
      (∀ y, y ∈ U ↔ y ∈ Submodule.span L (f '' (I : Set (PathAlgebra V k)))) ∧
      (∀ x, f x ∈ U ↔ x ∈ I) ∧
      arrowIdeal V L ^ m ≤ U.asIdeal ∧ U.asIdeal ≤ arrowIdeal V L ^ 2 ∧
      ∀ n : ℕ, (⨆ M : ModuleCat.{0} I.ringCon.Quotient, projectiveDimension M) =
        ↑((n+2 : ℕ) : ℕ∞) ↔
        (⨆ M : ModuleCat.{u} U.ringCon.Quotient, projectiveDimension M) = ↑((n+2 : ℕ) : ℕ∞) := by
  obtain ⟨U, hu, he, hp⟩ := extend_ideal f hf hfgen I
  have hm := extend_power f hfgen I U hu m hi
  refine ⟨U, hu, he, hm, extend_square f hfgen I U hu hi', ?_⟩
  intro n
  have hk : (arrowIdeal V k).IsTwoSided := by unfold arrowIdeal; infer_instance
  have hL : (arrowIdeal V L).IsTwoSided := by unfold arrowIdeal; infer_instance
  have hk' := image_two (arrowIdeal V k) I
  have hL' := image_two (arrowIdeal V L) U
  have hp' := hp (quotient_noeth V k I m hi)
  rw [quotient_bound V k I m hi (n+1), quotient_bound V L U m hm (n+1),
    arrow_shift _ n, arrow_shift _ n, next_value _ n, next_value _ n, hp', hp']

private lemma descend_ideal
  (hf : ∀ r, f (algebraMap k _ r) = algebraMap L _ (algebraMap k L r))
  (hfgen : ∀ x, f (RingQuot.mkAlgHom k (PathRelation V k) (FreeAlgebra.ι k x)) =
    RingQuot.mkAlgHom L (PathRelation V L) (FreeAlgebra.ι L x)) (U : TwoSidedIdeal (PathAlgebra V L)) (m : ℕ)
    (hu : arrowIdeal V L ^ m ≤ U.asIdeal) (hu' : U.asIdeal ≤ arrowIdeal V L ^ 2) :
    ∃ I : TwoSidedIdeal (PathAlgebra V k),
      (∀ x, x ∈ I ↔ f x ∈ U) ∧
      arrowIdeal V k ^ m ≤ I.asIdeal ∧ I.asIdeal ≤ arrowIdeal V k ^ 2 := by
  let q := U.ringCon.mk'
  let I := TwoSidedIdeal.ker (q.comp f)
  have hi (x) : x ∈ I ↔ f x ∈ U := by
    have h : f x ∈ U ↔ q (f x) = 0 := (U.mem_iff _).trans U.ringCon.eq.symm
    exact (TwoSidedIdeal.mem_ker (q.comp f)).trans h.symm
  refine ⟨I, hi, ?_, ?_⟩
  · intro x hx
    have hz := ideals_push f (arrowIdeal V k) (arrowIdeal V L) (arrow_forward f hfgen) m x hx
    exact TwoSidedIdeal.mem_asIdeal.mpr ((hi x).mpr (TwoSidedIdeal.mem_asIdeal.mp (hu hz)))
  · intro x hx
    apply reflect_square f hf hfgen x
    exact hu' (TwoSidedIdeal.mem_asIdeal.mpr ((hi x).mp (TwoSidedIdeal.mem_asIdeal.mp hx)))

-- Contract to a field of definition for the generators. Extending back
-- gives the same ideal by the two inclusions and preserves the dimension.
private lemma descend_value [Finite (Arrow V)] (n : ℕ)
    (hn : n+2 ∈ finiteGlobalDimensions V L) :
    ∃ (k : Type) (_ : Field k) (_ : Countable k) (_ : Algebra k L),
      n+2 ∈ finiteGlobalDimensions V k := by
  classical
  obtain ⟨U, ⟨m, hm, hu⟩, hu', hdim⟩ := hn
  have ha : (arrowIdeal V L).IsTwoSided := by unfold arrowIdeal; infer_instance
  let D := (arrowIdeal V L ^ m).toTwoSided
  have hd : D.asIdeal = arrowIdeal V L ^ m := Ideal.asIdeal_toTwoSided _
  have hno := quotient_noeth V L D m hd.ge
  obtain ⟨t, ht, htu, htgen⟩ := finite_relations D U
  obtain ⟨k, hk, hcount, hkl, f, hf, hg, htf⟩ := small_path_range t ht
  obtain ⟨I, hi, hmi, hi'⟩ := descend_ideal f hf hg U m hu hu'
  obtain ⟨C, hC, he, hmc, _, heq⟩ := extend_good f hf hg I m hmi hi'
  have e : C = U := by
    ext y
    constructor
    · intro hy
      refine TwoSidedIdeal.mem_asIdeal.mp (span_inside _ ?_ ((hC y).mp hy))
      rintro _ ⟨x, hx, rfl⟩
      exact TwoSidedIdeal.mem_asIdeal.mpr ((hi x).mp hx)
    · have htC : t ⊆ C := by
        intro a hat
        obtain ⟨x, rfl⟩ := htf hat
        exact (he x).mpr ((hi x).mpr (htu hat))
      exact fun hy => TwoSidedIdeal.mem_asIdeal.mp
        ((htgen C (hd.le.trans hmc) htC) (TwoSidedIdeal.mem_asIdeal.mpr hy))
  subst C
  exact ⟨k, hk, hcount, hkl, I, ⟨m, hm, hmi⟩, hi', (heq n).mpr hdim⟩

private lemma ascend_value [Finite (Arrow V)] (L : Type u) [Field L] [Algebra k L] (n : ℕ)
    (hn : n+2 ∈ finiteGlobalDimensions V k) : n+2 ∈ finiteGlobalDimensions V L := by
  obtain ⟨I, ⟨m, hm, hi⟩, hi', hdim⟩ := hn
  obtain ⟨f, hf, hg⟩ := small_inclusion V k L
  obtain ⟨U, _, _, hu, hu', heq⟩ := extend_good f hf hg I m hi hi'
  exact ⟨U, ⟨m, hm, hu⟩, hu', (heq n).mp hdim⟩

end

section
variable (W : Type) [Quiver.{0} W] [Fintype W] (k : Type) [Field k] [Countable k]

-- Below a trail length use the ordered construction. Above all trail lengths
-- the vertex cuts exclude gradable quivers, leaving just the complement test.
private lemma predecessor (h₁ : H1) (h₂ : H2) (h₃ : H3)
    [Finite (Arrow W)] (hc : Connected W) (j : ℕ)
    (hd : j+3 ∈ finiteGlobalDimensions W k) :
    j+2 ∈ finiteGlobalDimensions W k := by
  have hloop : ∀ a : Arrow W, a.1 ≠ a.2.1 := by
    obtain ⟨I, ⟨m, hm, hi⟩, hi', he⟩ := hd
    have ht : (arrowIdeal W k).IsTwoSided := by unfold arrowIdeal; infer_instance
    have ht' := image_two (arrowIdeal W k) I
    exact h₁ W hc k I ⟨m, hm, hi⟩ hi' j
      ((arrow_shift _ (j+1)).mp ((quotient_bound W k I m hi (j+2)).mp he))
  by_cases hshort : ∀ l : List (Arrow W), l.Nodup →
      l.IsChain (fun x y => x.2.1 = y.1) → l.length < j+2
  · have hcyc : ¬ ∃ g : W → ℕ, ∀ a : Arrow W, g a.1 < g a.2.1 := by
      rintro ⟨g, hg⟩
      obtain ⟨r, hr, hb⟩ := compress_grade (s := fun a : Arrow W => a.1)
        (t := fun a => a.2.1) (j+2) g hg hshort
      obtain ⟨I, ⟨m, _, hi⟩, _, he⟩ := hd
      exact ((next_value _ (j+2)).mp he).2 (graded_bound W k I m hi (j+2) r hr hb)
    apply (spectrum_test W k j).mpr
    exact h₃ W hc k j hloop hcyc hshort ((spectrum_test W k (j+1)).mp hd)
  · push Not at hshort
    obtain ⟨l, hnd, hp, hlen⟩ := hshort
    obtain ⟨w, hw, hmax, hatt⟩ := interpolate (s := fun a : Arrow W => a.1)
      (t := fun a => a.2.1) hloop (by omega) hlen hnd hp
    obtain ⟨I, ⟨m, hm, hi⟩, hi', X, hx⟩ := h₂ W hc k w hw
    have ht : (arrowIdeal W k).IsTwoSided := by unfold arrowIdeal; infer_instance
    have ht' := image_two (arrowIdeal W k) I
    refine ⟨I, ⟨m, hm, hi⟩, hi', (quotient_bound W k I m hi (j+1)).mpr
      ((arrow_shift _ j).mpr ?_)⟩
    exact radical_value (fun a b : Arrow W => a.2.1 = b.1 ∧ w a < w b)
      _ (image_nil _ I m hi) X hx j hmax hatt

end

variable (W : Type) [Quiver.{0} W] [Fintype W] (k : Type u) [Field k]

private lemma fill_interval (h₁ : H1) (h₂ : H2) (h₃ : H3)
    [Finite (Arrow W)] (hc : Connected W) (b : ℕ) (hb : 2 ≤ b) (c : ℕ) (hle : b ≤ c)
    (hd : c ∈ finiteGlobalDimensions W k) : b ∈ finiteGlobalDimensions W k := by
  induction c, hle using Nat.le_induction with
  | base => exact hd
  | succ c h ih =>
    apply ih
    obtain ⟨j, hj⟩ : ∃ j, c = j+2 := ⟨c-2, by omega⟩
    subst c
    obtain ⟨F, hF, hcount, ha, h⟩ := descend_value (V := W) (L := k) (j+1) hd
    exact ascend_value k j (predecessor W F h₁ h₂ h₃ hc j h)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_325892.main := by
  intro h₁ h₂ h₃ V _ _ _ hc k _
  constructor
  intro a ha c hc' b hb
  obtain ⟨hab, hbc⟩ := hb
  rcases eq_or_ne a 0 with rfl|ha0
  · have he := no_gap_at_zero ha hc'
    have h : b = 0 := by omega
    exact h.symm ▸ ha
  by_cases h : b = a
  · exact h.symm ▸ ha
  exact fill_interval V k h₁ h₂ h₃ hc b (by omega) c hbc hc'

end OMA.R_mo_325892_R1
