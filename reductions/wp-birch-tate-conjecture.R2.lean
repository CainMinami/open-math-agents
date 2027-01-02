import OMAStatements.S_wp_birch_tate_conjecture

/-!
# Universe Descent and Three-Part Structural Reduction of the Birch–Tate Conjecture

Descends the Birch–Tate conjecture from an arbitrary universe `F : Type u` to `Type 0` via
`Shrink.{0} F` (using countability of number fields), proving invariance of:
1. `NumberField` and `NumberField.IsTotallyReal` under ring equivalences;
2. `KTwo (RingOfIntegers F)` up to group isomorphism (via functoriality of the stable Steinberg
   presentation and its center);
3. `cyclotomicLevels F` (via isomorphism of splitting fields of `X ^ n - 1` and induced Galois
   group conjugation);
4. `NumberField.dedekindZeta F` and `IsDedekindValueAtMinusOne F z` (via ideal-norm preservation
   under `RingOfIntegers.mapRingEquiv`).

In `Type 0`, splits the conjecture cleanly into three classical components:
- `H1`: existence of the maximal elementary-abelian cyclotomic level `w₂(F)` and holomorphic
  continuation of the Dedekind zeta function off `s = 1` (Hecke);
- `H2`: finiteness of the Milnor–Quillen group `K₂(𝒪_F)` (Garland–Quillen);
- `H3`: the Birch–Tate special-value identity `|K₂(𝒪_F)| = ‖w₂(F) · ζ_F(-1)‖`.
-/

namespace OMA.R_wp_birch_tate_conjecture_R2

open OMA.S_wp_birch_tate_conjecture NumberField
open scoped commutatorElement

universe u v

private lemma kTwo_equiv_of_ringEquiv {R : Type u} {S : Type v} [Ring R] [Ring S] (e : R ≃+* S) :
    Nonempty (KTwo R ≃* KTwo S) := by
  let mapGen : Generator R → Generator S := fun g => ⟨g.row, g.col, g.different, e g.entry⟩
  let mapGenInv : Generator S → Generator R := fun g => ⟨g.row, g.col, g.different, e.symm g.entry⟩
  let f : Generator R → PresentedGroup (steinbergRelators S) := fun g => PresentedGroup.of (mapGen g)
  let g : Generator S → PresentedGroup (steinbergRelators R) :=
    fun h => PresentedGroup.of (mapGenInv h)
  have hlift_f : FreeGroup.lift f =
      (PresentedGroup.mk (steinbergRelators S)).comp (FreeGroup.map mapGen) := by
    apply FreeGroup.ext_hom
    intro gen
    rfl
  have hlift_g : FreeGroup.lift g =
      (PresentedGroup.mk (steinbergRelators R)).comp (FreeGroup.map mapGenInv) := by
    apply FreeGroup.ext_hom
    intro gen
    rfl
  have hf_x : ∀ (i j : ℕ) (h : i ≠ j) (a : R),
      FreeGroup.map mapGen (x i j h a) = x i j h (e a) := fun _ _ _ _ => rfl
  have hg_x : ∀ (i j : ℕ) (h : i ≠ j) (a : S),
      FreeGroup.map mapGenInv (x i j h a) = x i j h (e.symm a) := fun _ _ _ _ => rfl
  have hmap_f : ∀ r ∈ steinbergRelators R, FreeGroup.map mapGen r ∈ steinbergRelators S := by
    rintro r (⟨i, j, h, a, b, rfl⟩ | ⟨i, j, k, l, hij, hkl, a, b, hil, hjk, rfl⟩ |
      ⟨i, j, k, hij, hjk, hik, a, b, rfl⟩)
    · refine Or.inl ⟨i, j, h, e a, e b, ?_⟩
      simp only [map_mul, map_inv, hf_x, map_add]
    · refine Or.inr (Or.inl ⟨i, j, k, l, hij, hkl, e a, e b, hil, hjk, ?_⟩)
      simp only [commutatorElement_def, map_mul, map_inv, hf_x]
    · refine Or.inr (Or.inr ⟨i, j, k, hij, hjk, hik, e a, e b, ?_⟩)
      simp only [commutatorElement_def, map_mul, map_inv, hf_x]
  have hmap_g : ∀ r ∈ steinbergRelators S, FreeGroup.map mapGenInv r ∈ steinbergRelators R := by
    rintro r (⟨i, j, h, a, b, rfl⟩ | ⟨i, j, k, l, hij, hkl, a, b, hil, hjk, rfl⟩ |
      ⟨i, j, k, hij, hjk, hik, a, b, rfl⟩)
    · refine Or.inl ⟨i, j, h, e.symm a, e.symm b, ?_⟩
      simp only [map_mul, map_inv, hg_x, map_add]
    · refine Or.inr (Or.inl ⟨i, j, k, l, hij, hkl, e.symm a, e.symm b, hil, hjk, ?_⟩)
      simp only [commutatorElement_def, map_mul, map_inv, hg_x]
    · refine Or.inr (Or.inr ⟨i, j, k, hij, hjk, hik, e.symm a, e.symm b, ?_⟩)
      simp only [commutatorElement_def, map_mul, map_inv, hg_x]
  have hf_rel : ∀ r ∈ steinbergRelators R, FreeGroup.lift f r = 1 := fun r hr => by
    rw [hlift_f]
    exact PresentedGroup.one_of_mem (hmap_f r hr)
  have hg_rel : ∀ r ∈ steinbergRelators S, FreeGroup.lift g r = 1 := fun r hr => by
    rw [hlift_g]
    exact PresentedGroup.one_of_mem (hmap_g r hr)
  let φ : PresentedGroup (steinbergRelators R) →* PresentedGroup (steinbergRelators S) :=
    PresentedGroup.toGroup hf_rel
  let ψ : PresentedGroup (steinbergRelators S) →* PresentedGroup (steinbergRelators R) :=
    PresentedGroup.toGroup hg_rel
  have hψφ : ∀ u, ψ (φ u) = u := by
    have hcomp : ψ.comp φ = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro gen
      change ψ (φ (PresentedGroup.of gen)) = PresentedGroup.of gen
      simp [φ, ψ, f, g, mapGen, mapGenInv]
    intro u
    exact DFunLike.congr_fun hcomp u
  have hφψ : ∀ v, φ (ψ v) = v := by
    have hcomp : φ.comp ψ = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro gen
      change φ (ψ (PresentedGroup.of gen)) = PresentedGroup.of gen
      simp [φ, ψ, f, g, mapGen, mapGenInv]
    intro v
    exact DFunLike.congr_fun hcomp v
  let eqv : PresentedGroup (steinbergRelators R) ≃* PresentedGroup (steinbergRelators S) :=
    { toFun := φ
      invFun := ψ
      left_inv := hψφ
      right_inv := hφψ
      map_mul' := φ.map_mul }
  refine ⟨{
    toFun := fun u => ⟨eqv u.1, Subgroup.mem_center_iff.mpr fun y => by
      have hcomm := Subgroup.mem_center_iff.mp u.2 (eqv.symm y)
      have := congrArg eqv hcomm
      simpa [map_mul] using this⟩
    invFun := fun v => ⟨eqv.symm v.1, Subgroup.mem_center_iff.mpr fun x => by
      have hcomm := Subgroup.mem_center_iff.mp v.2 (eqv x)
      have := congrArg eqv.symm hcomm
      simpa [map_mul] using this⟩
    left_inv := fun u => Subtype.ext (eqv.symm_apply_apply u.1)
    right_inv := fun v => Subtype.ext (eqv.apply_symm_apply v.1)
    map_mul' := fun a b => Subtype.ext (map_mul eqv a.1 b.1) }⟩

private lemma dedekindZeta_eq_of_ringEquiv {F0 : Type u} {F : Type v}
    [Field F0] [NumberField F0] [Field F] [NumberField F] (e : F0 ≃+* F) :
    NumberField.dedekindZeta F0 = NumberField.dedekindZeta F := by
  funext s
  unfold NumberField.dedekindZeta
  congr 1
  funext n
  have hcard : Nat.card { I : Ideal (RingOfIntegers F0) // Ideal.absNorm I = n } =
      Nat.card { J : Ideal (RingOfIntegers F) // Ideal.absNorm J = n } := by
    let eO : RingOfIntegers F0 ≃+* RingOfIntegers F := RingOfIntegers.mapRingEquiv e
    have hnorm : ∀ I : Ideal (RingOfIntegers F0),
        Ideal.absNorm (I.map eO.toRingHom) = Ideal.absNorm I := by
      intro I
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
      have hq : (RingOfIntegers F0 ⧸ I) ≃+* (RingOfIntegers F ⧸ I.map eO.toRingHom) :=
        Ideal.quotientEquiv I (I.map eO.toRingHom) eO rfl
      exact (Nat.card_congr hq.toEquiv).symm
    have hnorm_symm : ∀ J : Ideal (RingOfIntegers F),
        Ideal.absNorm (J.map eO.symm.toRingHom) = Ideal.absNorm J := by
      intro J
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
      have hq : (RingOfIntegers F ⧸ J) ≃+* (RingOfIntegers F0 ⧸ J.map eO.symm.toRingHom) :=
        Ideal.quotientEquiv J (J.map eO.symm.toRingHom) eO.symm rfl
      exact (Nat.card_congr hq.toEquiv).symm
    apply Nat.card_congr
    exact
      { toFun := fun ⟨I, hI⟩ => ⟨I.map eO.toRingHom, (hnorm I).trans hI⟩
        invFun := fun ⟨J, hJ⟩ => ⟨J.map eO.symm.toRingHom, (hnorm_symm J).trans hJ⟩
        left_inv := fun ⟨I, _⟩ => Subtype.ext (by
          dsimp only
          rw [Ideal.map_map]
          have hcomp : eO.symm.toRingHom.comp eO.toRingHom = RingHom.id _ :=
            RingHom.ext (fun x => eO.symm_apply_apply x)
          rw [hcomp, Ideal.map_id])
        right_inv := fun ⟨J, _⟩ => Subtype.ext (by
          dsimp only
          rw [Ideal.map_map]
          have hcomp : eO.toRingHom.comp eO.symm.toRingHom = RingHom.id _ :=
            RingHom.ext (fun x => eO.apply_symm_apply x)
          rw [hcomp, Ideal.map_id]) }
  rw [hcard]

private lemma cyclotomicLevels_eq_of_ringEquiv {F0 : Type u} {F : Type v}
    [Field F0] [CharZero F0] [Field F] [CharZero F] (e : F0 ≃+* F) :
    cyclotomicLevels F0 = cyclotomicLevels F := by
  ext n
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have : NeZero ((n : ℕ) : F) := ⟨Nat.cast_ne_zero.mpr n.ne_zero⟩
  have : NeZero ((n : ℕ) : F0) := ⟨Nat.cast_ne_zero.mpr n.ne_zero⟩
  let : Algebra F0 (CyclotomicField (n : ℕ) F) :=
    ((algebraMap F (CyclotomicField (n : ℕ) F)).comp e.toRingHom).toAlgebra
  have hsplit : Polynomial.IsSplittingField F0 (CyclotomicField (n : ℕ) F)
      (Polynomial.X ^ (n : ℕ) - 1) := by
    have hF := IsCyclotomicExtension.isSplittingField_X_pow_sub_one (n : ℕ) F
      (CyclotomicField (n : ℕ) F)
    refine ⟨?_, ?_⟩
    · have hmap : Polynomial.map (algebraMap F0 (CyclotomicField (n : ℕ) F))
          (Polynomial.X ^ (n : ℕ) - 1) =
        Polynomial.map (algebraMap F (CyclotomicField (n : ℕ) F))
          (Polynomial.X ^ (n : ℕ) - 1) := by
        simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      rw [hmap]
      exact hF.splits
    · have hne0 : (Polynomial.X ^ (n : ℕ) - 1 : Polynomial F0) ≠ 0 := by
        simpa using Polynomial.X_pow_sub_C_ne_zero n.pos (1 : F0)
      have hne1 : (Polynomial.X ^ (n : ℕ) - 1 : Polynomial F) ≠ 0 := by
        simpa using Polynomial.X_pow_sub_C_ne_zero n.pos (1 : F)
      have hroots : Polynomial.rootSet (Polynomial.X ^ (n : ℕ) - 1 : Polynomial F0)
          (CyclotomicField (n : ℕ) F) =
        Polynomial.rootSet (Polynomial.X ^ (n : ℕ) - 1 : Polynomial F)
          (CyclotomicField (n : ℕ) F) := by
        ext x
        rw [Polynomial.mem_rootSet_of_ne hne0, Polynomial.mem_rootSet_of_ne hne1]
        simp [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_one]
      rw [hroots, eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin F
          (Polynomial.rootSet (Polynomial.X ^ (n : ℕ) - 1 : Polynomial F)
            (CyclotomicField (n : ℕ) F)) := by
        rw [hF.adjoin_rootSet]
        trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro y hy; exact Algebra.subset_adjoin hy
      · intro c
        have hc : algebraMap F (CyclotomicField (n : ℕ) F) c =
            algebraMap F0 (CyclotomicField (n : ℕ) F) (e.symm c) := by
          change algebraMap F (CyclotomicField (n : ℕ) F) c =
            algebraMap F (CyclotomicField (n : ℕ) F) (e (e.symm c))
          rw [e.apply_symm_apply]
        rw [hc]
        exact Subalgebra.algebraMap_mem _ _
      · intro u v _ _ hu hv; exact add_mem hu hv
      · intro u v _ _ hu hv; exact mul_mem hu hv
  have hF0 := IsCyclotomicExtension.isSplittingField_X_pow_sub_one (n : ℕ) F0
    (CyclotomicField (n : ℕ) F0)
  let eq1 : CyclotomicField (n : ℕ) F0 ≃ₐ[F0]
      (Polynomial.X ^ (n : ℕ) - 1 : Polynomial F0).SplittingField :=
    Polynomial.IsSplittingField.algEquiv (CyclotomicField (n : ℕ) F0) _
  let eq2 : CyclotomicField (n : ℕ) F ≃ₐ[F0]
      (Polynomial.X ^ (n : ℕ) - 1 : Polynomial F0).SplittingField :=
    Polynomial.IsSplittingField.algEquiv (CyclotomicField (n : ℕ) F) _
  let E : CyclotomicField (n : ℕ) F0 ≃ₐ[F0] CyclotomicField (n : ℕ) F := eq1.trans eq2.symm
  constructor
  · intro h0 τ
    let σ : CyclotomicField (n : ℕ) F0 ≃ₐ[F0] CyclotomicField (n : ℕ) F0 :=
      { toRingEquiv := (E.toRingEquiv.trans τ.toRingEquiv).trans E.symm.toRingEquiv
        commutes' := fun c => by
          change E.symm (τ (E (algebraMap F0 (CyclotomicField (n : ℕ) F0) c))) =
            algebraMap F0 (CyclotomicField (n : ℕ) F0) c
          rw [E.commutes]
          have hτ : τ (algebraMap F0 (CyclotomicField (n : ℕ) F) c) =
              algebraMap F0 (CyclotomicField (n : ℕ) F) c := by
            change τ (algebraMap F (CyclotomicField (n : ℕ) F) (e c)) =
              algebraMap F (CyclotomicField (n : ℕ) F) (e c)
            exact τ.commutes (e c)
          rw [hτ, E.symm.commutes] }
    have hsq := h0 σ
    ext x
    have h1 := AlgEquiv.congr_fun hsq (E.symm x)
    have h2 := congrArg E h1
    simpa [σ, pow_two] using h2
  · intro h1 σ
    let τ : CyclotomicField (n : ℕ) F ≃ₐ[F] CyclotomicField (n : ℕ) F :=
      { toRingEquiv := (E.symm.toRingEquiv.trans σ.toRingEquiv).trans E.toRingEquiv
        commutes' := fun c => by
          change E (σ (E.symm (algebraMap F (CyclotomicField (n : ℕ) F) c))) =
            algebraMap F (CyclotomicField (n : ℕ) F) c
          have hc : algebraMap F (CyclotomicField (n : ℕ) F) c =
              algebraMap F0 (CyclotomicField (n : ℕ) F) (e.symm c) := by
            change algebraMap F (CyclotomicField (n : ℕ) F) c =
              algebraMap F (CyclotomicField (n : ℕ) F) (e (e.symm c))
            rw [e.apply_symm_apply]
          rw [hc, E.symm.commutes, σ.commutes, E.commutes] }
    have hsq := h1 τ
    ext x
    have h2 := AlgEquiv.congr_fun hsq (E x)
    have h3 := congrArg E.symm h2
    simpa [τ, pow_two] using h3

/-- Existence of the maximal elementary-abelian cyclotomic level `w₂(F)` and the holomorphic
continuation value `ζ_F(-1)` off `s = 1` (Hecke) for `Type 0` totally real number fields. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    (∃ N : ℕ+, IsGreatest (cyclotomicLevels F) N) ∧
    (∃ z : ℂ, IsDedekindValueAtMinusOne F z)

/-- Garland–Quillen finiteness of `K₂(𝒪_F)` for `Type 0` totally real number fields. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    Finite (KTwo (NumberField.RingOfIntegers F))

/-- Birch–Tate special-value formula `|K₂(𝒪_F)| = ‖w₂(F) · ζ_F(-1)‖` for `Type 0` totally real
number fields. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (N : ℕ+) (z : ℂ),
    IsGreatest (cyclotomicLevels F) N →
    IsDedekindValueAtMinusOne F z →
    (Nat.card (KTwo (NumberField.RingOfIntegers F)) : ℝ) = ‖((N : ℕ) : ℂ) * z‖

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_birch_tate_conjecture.main := by
  intro h1 h2 h3 F _ _ _
  have : Countable F := by
    let b := Module.finBasis ℚ F
    exact Function.Injective.countable b.equivFun.injective
  have : Small.{0} F := inferInstance
  let F0 : Type := Shrink.{0} F
  let e : F0 ≃+* F := Shrink.ringEquiv.{0} F
  have : CharZero F0 := ⟨fun a b h => by
    have h' : (a : F) = (b : F) := by
      have h1 := congrArg e.toRingHom h
      rwa [map_natCast, map_natCast] at h1
    exact Nat.cast_injective h'⟩
  let eqQ : F0 ≃ₐ[ℚ] F :=
    { toRingEquiv := e
      commutes' := fun q => by
        change e (Rat.cast q) = Rat.cast q
        exact map_ratCast e q }
  have : FiniteDimensional ℚ F0 := eqQ.symm.toLinearEquiv.finiteDimensional
  have : NumberField F0 := ⟨⟩
  have : NumberField.IsTotallyReal F0 := ⟨fun v => by
    have hvF : (InfinitePlace.mk (v.embedding.comp e.symm.toRingHom)).IsReal :=
      NumberField.IsTotallyReal.isReal _
    rw [InfinitePlace.isReal_mk_iff] at hvF
    rw [InfinitePlace.isReal_iff]
    exact RingHom.ext fun x => by
      have hx : (starRingEnd ℂ) (v.embedding (e.symm (e x))) = v.embedding (e.symm (e x)) :=
        RingHom.congr_fun hvF (e x)
      rw [e.symm_apply_apply] at hx
      exact hx⟩
  obtain ⟨⟨N, hN⟩, ⟨z, hz⟩⟩ := h1 F0
  have hfin0 : Finite (KTwo (RingOfIntegers F0)) := h2 F0
  have hcard0 : (Nat.card (KTwo (RingOfIntegers F0)) : ℝ) = ‖((N : ℕ) : ℂ) * z‖ :=
    h3 F0 N z hN hz
  obtain ⟨eK⟩ := kTwo_equiv_of_ringEquiv (RingOfIntegers.mapRingEquiv e)
  have hlevels : cyclotomicLevels F0 = cyclotomicLevels F := cyclotomicLevels_eq_of_ringEquiv e
  have hzeta : NumberField.dedekindZeta F0 = NumberField.dedekindZeta F :=
    dedekindZeta_eq_of_ringEquiv e
  refine ⟨N, z, hlevels ▸ hN, ?_, Finite.of_equiv _ eK.toEquiv, ?_⟩
  · rcases hz with ⟨Z, hZdiff, hZeq, hZval⟩
    exact ⟨Z, hZdiff, fun s hs => (hZeq s hs).trans (congrFun hzeta s), hZval⟩
  · rw [← Nat.card_congr eK.toEquiv]
    exact hcard0

end OMA.R_wp_birch_tate_conjecture_R2
