import OMAStatements.S_arxiv_1801_01942_c2
import Mathlib


namespace PB
open CategoryTheory Limits MonoidalCategory

section
variable {C : Type*} [Category C] [Abelian C]

theorem dbl_exact {X₁ X₀ X : C} (f : X₁ ⟶ X₀) (p : X₀ ⟶ X) (w : f ≫ p = 0) [Mono f] [Epi p]
   (ex : (ShortComplex.mk f p w).Exact) [Projective X₁] [Projective X₀] :
   ∃ P : ProjectiveResolution X, (∀ n, 2 ≤ n → IsZero (P.complex.X n)) ∧
     ∃ (e₁ : P.complex.X 1 ≅ X₁) (e₀ : P.complex.X 0 ≅ X₀), P.complex.d 1 0 = e₁.hom ≫ f ≫ e₀.inv := by
  have h10 : (ComplexShape.down ℕ).Rel 1 0 := by simp
  let K := HomologicalComplex.double f h10
  have hz : ∀ n, 2 ≤ n → IsZero (K.X n) := fun n hn =>
    HomologicalComplex.isZero_double_X f h10 n (by omega) (by omega)
  obtain ⟨e₁, e₀, hd⟩ : ∃ (e₁ : K.X 1 ≅ X₁) (e₀ : K.X 0 ≅ X₀), K.d 1 0 = e₁.hom ≫ f ≫ e₀.inv :=
    ⟨HomologicalComplex.doubleXIso₀ f h10, HomologicalComplex.doubleXIso₁ f h10 (by decide),
      HomologicalComplex.double_d f h10 (by decide)⟩
  let π : K ⟶ (ChainComplex.single₀ C).obj X :=
    (ChainComplex.toSingle₀Equiv K X).symm ⟨e₀.hom ≫ p, by rw [hd]; simp [w]⟩
  have hπ : π.f 0 = e₀.hom ≫ p := by
    simp [π]
  have hq : QuasiIso π := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · have : Epi (π.f 0) := by rw [hπ]; exact epi_comp e₀.hom p
        refine ⟨?_, this⟩
        refine ShortComplex.exact_of_iso (S₁ := ShortComplex.mk f p w) ?_ ex
        refine ShortComplex.isoMk e₁.symm e₀.symm (Iso.refl _) ?_ ?_
        · change e₁.inv ≫ K.d 1 0 = f ≫ e₀.inv
          rw [hd, Iso.inv_hom_id_assoc]
        · change e₀.inv ≫ π.f 0 = p ≫ 𝟙 X
          rw [hπ]; exact (e₀.inv_hom_id_assoc p).trans (Category.comp_id p).symm
      · exact K.shape 0 0 (by simp)
      · rfl
      · rfl
    | succ m =>
      rw [quasiIsoAt_iff_exactAt']
      · cases m with
        | zero =>
          rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
          refine (ShortComplex.exact_iff_mono _ ((hz 2 le_rfl).eq_of_src _ _)).2 ?_
          change Mono (K.d 1 0)
          rw [hd]; infer_instance
        | succ m =>
          exact HomologicalComplex.ExactAt.of_isZero (hz _ (by omega)) 
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩
  refine ⟨{ complex := K, projective := ?_, π := π, quasiIso := hq }, hz, e₁, e₀, hd⟩
  intro n
  match n with
  | 0 => exact Projective.of_iso e₀.symm inferInstance
  | 1 => exact Projective.of_iso e₁.symm inferInstance
  | n + 2 => exact (hz (n+2) (by omega)).projective
end


section
variable {R : Type} [CommRing R]

theorem tor_vanish (M X : ModuleCat.{0} R) (r : R) (hr : ∀ x : R, r * x = 0 → x = 0)
    (p : ModuleCat.of R R ⟶ X) (hp : Function.Surjective p)
    (hk : ∀ x : R, p x = 0 ↔ ∃ y, r * y = x) (hM : ∀ m : M, r • m = 0) :
    (∀ i, 2 ≤ i → IsZero (((Tor (ModuleCat.{0} R) i).obj M).obj X)) ∧
    Nonempty (((Tor (ModuleCat.{0} R) 1).obj M).obj X ≅ M) := by
  let f : ModuleCat.of R R ⟶ ModuleCat.of R R := ModuleCat.ofHom (LinearMap.lsmul R R r)
  have hf : ∀ x : R, f x = r * x := fun x => rfl
  have w : f ≫ p = 0 := by
    ext
    exact (hk _).2 ⟨1, rfl⟩
  have : Mono f := (ModuleCat.mono_iff_injective f).2
    ((injective_iff_map_eq_zero f.hom).2 fun x hx => hr x hx)
  have : Epi p := (ModuleCat.epi_iff_surjective p).2 hp
  have hex : (ShortComplex.mk f p w).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact (hk x).1 hx
  have : Projective (ModuleCat.of R R) := ModuleCat.projective_of_free (Module.Basis.singleton Unit R)
  obtain ⟨P, hz, e₁, e₀, hd⟩ := dbl_exact f p w hex
  let F := (tensoringLeft (ModuleCat.{0} R)).obj M
  have hFf : F.map f = 0 := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m x
    change m ⊗ₜ[R] (r * x) = 0
    rw [← smul_eq_mul, ← TensorProduct.smul_tmul, hM, TensorProduct.zero_tmul]
  have key : ∀ i, ((Tor (ModuleCat.{0} R) i).obj M).obj X ≅
      ((F.mapHomologicalComplex _).obj P.complex).homology i := fun i =>
    P.isoLeftDerivedObj F i
  refine ⟨fun i hi => ?_, ⟨?_⟩⟩
  · refine IsZero.of_iso ?_ (key i)
    exact HomologicalComplex.ExactAt.isZero_homology
      (HomologicalComplex.ExactAt.of_isZero (F.map_isZero (hz i hi)))
  · refine key 1 ≪≫ ?_
    let L := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
    have h1 : (L.sc' 2 1 0).f = 0 := (F.map_isZero (hz 2 le_rfl)).eq_of_src _ _
    have h2 : (L.sc' 2 1 0).g = 0 := by
      change F.map (P.complex.d 1 0) = 0
      rw [hd]; simp [hFf]
    have i1 : L.homology 1 ≅ (L.sc' 2 1 0).homology :=
      ShortComplex.homologyMapIso (L.isoSc' 2 1 0 (by simp) (by simp))
    have i2 : (L.sc' 2 1 0).homology ≅ L.X 1 := (ShortComplex.HomologyData.ofZeros _ h1 h2).left.homologyIso
    exact i1 ≪≫ i2 ≪≫ F.mapIso e₁ ≪≫ ρ_ M
end

end PB

namespace PB
open OMA.S_arxiv_1801_01942_c2 WithConv CategoryTheory Limits

theorem inv_right (k A : Type) [Field k] [CommRing A] [HopfAlgebra k A]
    [Coalgebra.IsCocomm k A] (g : ℕ) (i : Fin g × Bool) :
    univPoint k A g i * univPointInv k A g i = 1 := by
  have h := AlgHom.comp_convMul_distrib (univPoint k A g i).ofConv
    (toConv (HopfAlgebra.antipodeAlgHom k A)) (toConv (AlgHom.id k A))
  rw [AlgHom.antipode_id_cancel] at h
  rw [mul_comm]
  apply WithConv.ofConv_injective
  refine h.symm.trans ?_
  ext a
  simp only [AlgHom.comp_apply]
  exact AlgHom.commutes _ _

theorem word_trivial (k A : Type) [Field k] [CommRing A] [HopfAlgebra k A]
    [Coalgebra.IsCocomm k A] (g : ℕ) (a : A) :
    surfaceWord k A g a = algebraMap k _ (Coalgebra.counit (R := k) a) := by
  have : surfaceWord k A g = ofConv (1 : WithConv (A →ₐ[k] RepRing k A g)) := by
    unfold surfaceWord
    congr 1
    apply List.prod_eq_one
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    rw [mul_right_comm (univPoint k A g (j, false)), inv_right, one_mul, inv_right]
  rw [this]; rfl

open LaurentPolynomial in
theorem dvd_T (k : Type) [Field k] (n : ℤ) : (T 1 - 1 : LaurentPolynomial k) ∣ T n - 1 := by
  have hn : ∀ n : ℕ, (T 1 - 1 : LaurentPolynomial k) ∣ T (n:ℤ) - 1 := by
    intro n
    have := sub_one_dvd_pow_sub_one (T 1 : LaurentPolynomial k) n
    rwa [T_pow, mul_one] at this
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hn m
  · have : (T (-(m:ℤ)) - 1 : LaurentPolynomial k) = -T (-(m:ℤ)) * (T (m:ℤ) - 1) := by
      rw [mul_sub, neg_mul, ← T_add]; simp; ring
    rw [this]; exact (hn m).mul_left _

open LaurentPolynomial in
theorem counit_ker (k : Type) [Field k] (x : LaurentPolynomial k) :
    Coalgebra.counit (R := k) x = 0 ↔ ∃ y, (T 1 - 1) * y = x := by
  constructor
  · intro h
    have key : ∀ x : LaurentPolynomial k,
        (T 1 - 1 : LaurentPolynomial k) ∣ x - C (Coalgebra.counit (R := k) x) := by
      intro x
      induction x using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
        have := dvd_add hp hq
        rw [map_add, map_add]
        convert this using 1; ring
      | C_mul_T n a =>
        have := (dvd_T k n).mul_left (C a)
        rw [LaurentPolynomial.counit_C_mul_T]
        convert this using 1
        simp [mul_sub]
    obtain ⟨y, hy⟩ := key x
    exact ⟨y, by rw [← hy, h]; simp⟩
  · rintro ⟨y, rfl⟩
    rw [Bialgebra.counit_mul, map_sub, LaurentPolynomial.counit_T]
    simp

open LaurentPolynomial in
theorem T_sub_ne (k : Type) [Field k] : (T 1 - 1 : LaurentPolynomial k) ≠ 0 := by
  intro h
  have h2 : (T 1 : LaurentPolynomial k) = T 0 := by rw [T_zero]; exact sub_eq_zero.1 h
  have h3 : Finsupp.single (1:ℤ) (1:k) = Finsupp.single (0:ℤ) (1:k) :=
    congrArg AddMonoidAlgebra.coeff h2
  exact one_ne_zero (Finsupp.single_left_injective (one_ne_zero (α := k)) h3)

end PB

open OMA.S_arxiv_1801_01942_c2 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01942_c2.main := by
  intro k _ _ g _
  let M : ModuleCat.{0} (LaurentPolynomial k) :=
    (ModuleCat.restrictScalars (surfaceWord k (LaurentPolynomial k) g).toRingHom).obj
      (ModuleCat.of (RepRing k (LaurentPolynomial k) g) (RepRing k (LaurentPolynomial k) g))
  let Y : ModuleCat.{0} (LaurentPolynomial k) :=
    (ModuleCat.restrictScalars (Bialgebra.counitAlgHom k (LaurentPolynomial k)).toRingHom).obj
      (ModuleCat.of k k)
  let q : LaurentPolynomial k →ₗ[LaurentPolynomial k] Y :=
    { toFun := fun x => (Coalgebra.counit (R := k) x : k)
      map_add' := fun x y => map_add (Coalgebra.counit (R := k) (A := LaurentPolynomial k)) x y
      map_smul' := fun r x => (Bialgebra.counit_mul (R := k) (A := LaurentPolynomial k) r x).trans rfl }
  let p : ModuleCat.of (LaurentPolynomial k) (LaurentPolynomial k) ⟶ Y := @ModuleCat.ofHom _ _ _ Y _ _ Y.isAddCommGroup Y.isModule q
  have hs : ∀ c : k, ∃ x : LaurentPolynomial k, Coalgebra.counit (R := k) x = c :=
    fun c => ⟨LaurentPolynomial.C c, LaurentPolynomial.counit_C c⟩
  have := PB.tor_vanish M Y (LaurentPolynomial.T 1 - 1)
    (fun x hx => (mul_eq_zero.1 hx).resolve_left (PB.T_sub_ne k)) p
    hs
    (fun x => PB.counit_ker k x)
    (fun m => by
      refine (?_ : surfaceWord k (LaurentPolynomial k) g (LaurentPolynomial.T 1 - 1) *
        (show RepRing k (LaurentPolynomial k) g from m) = 0)
      rw [PB.word_trivial, (PB.counit_ker k _).2 ⟨1, mul_one _⟩, map_zero, zero_mul])
  refine ⟨fun i hi => ModuleCat.subsingleton_of_isZero (this.1 i hi), ?_⟩
  obtain ⟨e⟩ := this.2
  have : Nontrivial (RepRing k (LaurentPolynomial k) g) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h2 := congrArg (fun z => PiTensorProduct.constantBaseRingEquiv (Fin g × Bool) k
      (PiTensorProduct.map (fun _ => Coalgebra.counit (R := k) (A := LaurentPolynomial k)) z)) h
    simp [PiTensorProduct.one_def, PiTensorProduct.constantBaseRingEquiv_tprod] at h2
  exact (e.toLinearEquiv.toEquiv.nontrivial_congr).2 this
