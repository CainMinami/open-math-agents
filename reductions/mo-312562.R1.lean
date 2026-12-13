import OMAStatements.S_mo_312562

/-!
# Reduction of MO 312562
Credit: @SirMacke

The affine equation acts on a module pulled back from X. H2 presents the
restricted module and H3 tests the equation only over fields. Prime filtration
and a tensor diagram chase below turn this into flatness. H1 is locality.

For H4 use the cohomology sequence of multiplication from E twisted by
the inverse line bundle to E. In bases, take the matrix on H¹ and the
constant h⁰(E) - h⁰(E twisted) + h¹(E twisted). The H⁰ map is injective.
The open sets required for semicontinuity are constructed below.
-/

namespace OMA.R_mo_312562_R1

open OMA.S_mo_312562 AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct Matrix Topology
open Filter

universe u

/-- Flatness can be checked on an affine cover over the whole affine base. -/
def H1 : Prop :=
  ∀ (B Z : Scheme.{0}) (q : Z ⟶ B) (X : Scheme.{0}) (p : Z ⟶ X)
      (E : X.Modules), E.IsQuasicoherent → IsAffine B →
    let F := (Scheme.Modules.pullback p).obj E
    (∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ IsAffineOpen U ∧
      letI := Module.compHom Γ(F, U) (q.appLE ⊤ U (by exact le_top)).hom
      Module.Flat Γ(B, ⊤) Γ(F, U)) → flatOver q F

/-- On an affine chart the product module is flat over the parameter ring.
Restriction to the principal subscheme is the cokernel of multiplication. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
      (E : X.Modules), E.IsQuasicoherent →
    ∀ (n : ℕ) (Z : Scheme.{0}) (j : Z ⟶ pullback f (base k n)), IsClosedImmersion j →
    ∀ U : X.Opens, IsAffineOpen U →
    let P := pullback.fst f (base k n)
    let T := pullback.snd f (base k n)
    let W := P ⁻¹ᵁ U
    ∀ a : Γ(pullback f (base k n), W), RingHom.ker (j.app W).hom = Ideal.span {a} →
    let V := j ⁻¹ᵁ W
    let M := Γ((Scheme.Modules.pullback P).obj E, W)
    let Q := Γ((Scheme.Modules.pullback (j ≫ P)).obj E, V)
    let R := Γ(chart k n, ⊤)
    letI := Module.compHom M (T.appLE ⊤ W (by exact le_top)).hom
    letI := Module.compHom Q ((j ≫ T).appLE ⊤ V (by exact le_top)).hom
    IsAffineOpen V ∧ Module.Flat R M ∧
      ∃ (d : M →ₗ[R] M) (g : M →ₗ[R] Q), (∀ v, d v = a • v) ∧
        Function.Exact d g ∧ Function.Surjective g

/-- Fiberwise regularity on the pulled back module. On U the original
torsion-free finite module embeds into a finite free module. Base change
from the field preserves the embedding, so one can test on the free module. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)),
    IsIntegral X → ∀ E : X.Modules, E.IsQuasicoherent → torsionFree E →
    ∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(E, U) →
    ∀ (n : ℕ) (b : Fin (n+1) → Γ(X, U)), divisors f U b →
    let P := pullback.fst f (base k n)
    let T := pullback.snd f (base k n)
    let W := P ⁻¹ᵁ U
    let M := Γ((Scheme.Modules.pullback P).obj E, W)
    let R := Γ(chart k n, ⊤)
    letI := Module.compHom M (T.appLE ⊤ W (by exact le_top)).hom
    ∀ d : M →ₗ[R] M, (∀ v, d v = equation f U b • v) →
      ∀ p : PrimeSpectrum R, Function.Injective (d.lTensor p.asIdeal.ResidueField)

/-- Finite-dimensional cohomology and base change to extension fields
give a single polynomial matrix on the coefficient chart. -/
def H4 : Prop :=
  ∀ (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)),
    IsIntegral X → Smooth f → projective f →
    ∀ E : X.Modules, E.IsQuasicoherent →
    (∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(E, U)) → torsionFree E →
    ∀ (n : ℕ) (L : X.Modules) (s : Fin (n+1) → Γ(L, ⊤))
      (Z : Scheme.{0}) (j : Z ⟶ pullback f (base k n)), incidence f L s j →
    let F := (Scheme.Modules.pullback (j ≫ pullback.fst f (base k n))).obj E
    let q := j ≫ pullback.snd f (base k n)
    let A := MvPolynomial (Fin n) k
    ∃ (m l c : ℕ) (D : Matrix (Fin m) (Fin l) A), ∀ p : PrimeSpectrum A,
      hZero q F p + (D.map (algebraMap A p.asIdeal.ResidueField)).rank = c

open LinearMap
variable {R : Type u} [CommRing R] {M N Q : Type u}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
  [Module R M] [Module R N] [Module R Q]

lemma interchange {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (f : A →ₗ[R] B) (d : M →ₗ[R] N) (x : A ⊗[R] M) :
    f.rTensor N (d.lTensor A x) = d.lTensor B (f.rTensor M x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (d.lTensor B), rTensor_comp_lTensor, lTensor_comp_rTensor]

/-- First descend from a residue field to its prime quotient. Then extend
injectivity along a prime filtration of the test module. -/
lemma injective_finite [IsNoetherianRing R] [Module.Flat R M] [Module.Flat R N]
    (d : M →ₗ[R] N) (hd : ∀ p : PrimeSpectrum R,
      Function.Injective (d.lTensor p.asIdeal.ResidueField))
    (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V] :
    Function.Injective (d.lTensor V) := by
  induction ‹Module.Finite R V› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton A => exact Function.injective_of_subsingleton _
  | quotient A p e =>
    let f : A →ₗ[R] p.asIdeal.ResidueField :=
      (IsScalarTower.toAlgHom R (R ⧸ p.asIdeal) p.asIdeal.ResidueField).toLinearMap.comp
        e.toLinearMap
    have hf : Function.Injective f :=
      p.asIdeal.injective_algebraMap_quotient_residueField.comp e.injective
    intro x y he
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := M) f hf
    apply hd p
    rw [← interchange, ← interchange, he]
  | exact A B C f g hf hg hfg hA hC =>
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    have h : g.rTensor M x = 0 := by
      apply hC
      rw [← interchange, hx, map_zero, map_zero]
    obtain ⟨y, rfl⟩ := ((Module.Flat.rTensor_exact M hfg) x).mp h
    have hy : y = 0 := by
      apply hA
      apply Module.Flat.rTensor_preserves_injective_linearMap (M := N) f hf
      rw [interchange, hx, map_zero, map_zero]
    rw [hy, map_zero]

/-- Ideal criterion for flatness of a cokernel, by chasing the two rows
obtained by tensoring its presentation with I and R. -/
lemma flat_coker [IsNoetherianRing R] [Module.Flat R M] [Module.Flat R N]
    (d : M →ₗ[R] N) (g : N →ₗ[R] Q) (he : Function.Exact d g)
    (hg : Function.Surjective g)
    (hd : ∀ p : PrimeSpectrum R, Function.Injective (d.lTensor p.asIdeal.ResidueField)) :
    Module.Flat R Q := by
  apply Module.Flat.iff_rTensor_injective'.2
  intro I
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨y, rfl⟩ := lTensor_surjective I hg x
  rw [interchange] at hx
  obtain ⟨z, hz⟩ := (lTensor_exact R he hg _).mp hx
  have hz' : I.mkQ.rTensor M z = 0 := by
    apply injective_finite d hd (R ⧸ I)
    rw [← interchange, hz, map_zero]
    exact (Module.Flat.rTensor_exact N (exact_subtype_mkQ I)).apply_apply_eq_zero y
  obtain ⟨w, rfl⟩ := (Module.Flat.rTensor_exact M (exact_subtype_mkQ I) z).mp hz'
  rw [← interchange] at hz
  have hw := Module.Flat.rTensor_preserves_injective_linearMap (M := N) I.subtype
    (Submodule.injective_subtype I) hz
  rw [← hw]
  exact (lTensor_exact I he hg).apply_apply_eq_zero w
/-- Select independent rows and then independent columns, preserving rank. -/
lemma rank_minor {K : Type u} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    {r : ℕ} (hr : A.rank = r) :
    ∃ (i : Fin r → Fin m) (j : Fin r → Fin n), (A.submatrix i j).det ≠ 0 := by
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' K A.row
  let := Fintype.ofInjective a ha
  have hc : Fintype.card ι = r := by
    rw [← finrank_span_eq_card hi, hs, ← Matrix.rank_eq_finrank_span_row, hr]
  let i := a ∘ (Fintype.equivFinOfCardEq hc).symm
  let B := A.submatrix i _root_.id
  have hB : LinearIndependent K B.row :=
    hi.comp _ (Fintype.equivFinOfCardEq hc).symm.injective
  obtain ⟨κ, b, hb, ht, hj⟩ := exists_linearIndependent' K B.col
  let := Fintype.ofInjective b hb
  have hd : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hj, ht, ← Matrix.rank_eq_finrank_span_cols, hB.rank_matrix,
      Fintype.card_fin]
  let j := b ∘ (Fintype.equivFinOfCardEq hd).symm
  have hu : LinearIndependent K (A.submatrix i j).col :=
    hj.comp _ (Fintype.equivFinOfCardEq hd).symm.injective
  exact ⟨i, j, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hu)).ne_zero⟩

lemma upper_of_rank {R : Type u} [CommRing R] {m n c : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (h : PrimeSpectrum R → ℕ)
    (formula : ∀ p : PrimeSpectrum R,
      h p + (A.map (algebraMap R p.asIdeal.ResidueField)).rank = c) :
    UpperSemicontinuous h := by
  intro p t ht
  let r := (A.map (algebraMap R p.asIdeal.ResidueField)).rank
  obtain ⟨i,j,hij⟩ := rank_minor (A.map (algebraMap R p.asIdeal.ResidueField)) (r := r) rfl
  let D := (A.submatrix i j).det
  have aux (q : PrimeSpectrum R) : q ∈ PrimeSpectrum.basicOpen D ↔
      ((A.map (algebraMap R q.asIdeal.ResidueField)).submatrix i j).det ≠ 0 := by
    rw [PrimeSpectrum.mem_basicOpen, ← Ideal.algebraMap_residueField_eq_zero]
    unfold D
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    rfl
  filter_upwards [(PrimeSpectrum.basicOpen D).isOpen.mem_nhds ((aux p).2 hij)] with q hq
  have hle := (A.map (algebraMap R q.asIdeal.ResidueField)).rank_submatrix_le i j
  rw [Matrix.rank_of_det_ne_zero ((aux q).1 hq), Fintype.card_fin] at hle
  have hp : h p + r = c := formula p
  have := formula q
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_312562.main := by
  intro loc present reg formula k _ X f hi hs hp E hE hf ht n L s Z j hj
  constructor
  · obtain ⟨m,l,c,D,hD⟩ := formula k X f hi hs hp E hE hf ht n L s Z j hj
    exact upper_of_rank D _ hD
  · apply loc (chart k n) Z (j ≫ pullback.snd f (base k n)) X
      (j ≫ pullback.fst f (base k n)) E hE (by infer_instance)
    intro z
    let P := pullback.fst f (base k n)
    obtain ⟨U,b,hx,hU,_,hb,hker⟩ := hj.2.2 (P (j z))
    obtain ⟨hv,hm,d,g,hd,he,hg⟩ := present k X f E hE n Z j hj.1 U hU (equation f U b) hker
    refine ⟨j ⁻¹ᵁ (P ⁻¹ᵁ U), hx, hv, ?_⟩
    let T := pullback.snd f (base k n)
    let W := P ⁻¹ᵁ U
    let V := j ⁻¹ᵁ W
    let M := Γ((Scheme.Modules.pullback P).obj E, W)
    let Q := Γ((Scheme.Modules.pullback (j ≫ P)).obj E, V)
    let instM := Module.compHom M (T.appLE ⊤ W (by exact le_top)).hom
    let instQ := Module.compHom Q ((j ≫ T).appLE ⊤ V (by exact le_top)).hom
    have : IsNoetherianRing Γ(chart k n, ⊤) :=
      isNoetherianRing_of_ringEquiv (R := MvPolynomial (Fin n) k)
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).symm.commRingCatIsoToRingEquiv
    exact flat_coker d g he hg (reg k X f hi E hE ht U hU (hf U hU) n b hb d hd)

end OMA.R_mo_312562_R1
