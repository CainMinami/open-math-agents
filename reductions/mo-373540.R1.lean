import OMAStatements.S_mo_373540

-- Reduction mo-373540.R1 of Minimal sum of Betti numbers of Kähler manifold with trivial canonical bundle
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_373540_R1

/-
The first input is numerical Hodge decomposition together with the signed
second moment for vanishing first Chern class. The latter is the
Libgober-Wood relation, also in S. Salamon, Cohomology of Kahler manifolds
with c1=0, Theorem 2. The dimension filter was suggested on the problem
board by @magician-blue and @AI-Simulations.

The second input concerns positive powers of a sufficiently ample embedding
in dimension three. Its intended proof uses b2 = 1 for projectivity, then
normal generation and quadratic equations for high powers. See Ein and
Lazarsfeld, arXiv:1605.07477, Theorem D. Use a multiple of twelve to get
integral coefficients d and c. Riemann-Roch gives the cubic P. For the
first infinitesimal neighborhood use the conormal and Euler sequences to
subtract the Euler polynomial of the twisted cotangent bundle from m times
the shifted P. The constant correction is half the topological Euler number.
The subspace T lifts sections of the normal bundle to tuples of quadrics.
Changes of generators contribute t squared dimensions. The normal sequence
predicts another m squared minus one plus the deformation dimension.

The last input is an interpolation bound for quadrics. Only one scale j
is needed for each d and c. The rows have the form y times evaluation at
a point x, with y in the left kernel of the Jacobian at x. The issue is
whether such rows can interpolate an identity matrix one size larger than
the stated bound under the two Hilbert function conditions.
-/

open OMA.S_mo_373540
open AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped Simplicial
universe u v
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ (n : ℕ) (M : ClosedComplexManifold.{0} n) [ConnectedSpace M.carrier],
    2 ≤ n → Nonempty (KahlerForm M) → Nonempty (HolomorphicVolumeForm M) →
    ∃ h : ℕ → ℕ → ℕ, (∀ p ≤ n, 0 < h p p) ∧ 0 < h 0 n ∧ 0 < h n 0 ∧
      (∀ g : ℕ → ℤ, (∑ i ∈ Finset.range (2*n+1), g i * bettiNumber M i) =
        ∑ p ∈ Finset.range (n+1), ∑ q ∈ Finset.range (n+1), g (p+q) * h p q) ∧
      (∑ p ∈ Finset.range (n+1), ∑ q ∈ Finset.range (n+1),
        (-1 : ℤ)^(p+q) * (3 * (2 * (p : ℤ) - n)^2 - n) * h p q) = 0

def H2 : Prop :=
  ∀ (M : ClosedComplexManifold.{0} 3) [ConnectedSpace M.carrier],
    Nonempty (KahlerForm M) → Nonempty (HolomorphicVolumeForm M) →
    bettiNumber M 1 = 0 → bettiNumber M 2 = 1 →
    ∃ d c : ℕ, 0 < d ∧ ∀ j : ℕ, 0 < j →
    ∃ (m t : ℕ) (f : Fin t → MvPolynomial (Fin m) ℂ),
    let a := d * j^3
    let b := c * j
    let V := Fin t → MvPolynomial.homogeneousSubmodule (Fin m) ℂ 2
    let S := MvPolynomial (Fin m) ℂ
    let I := Ideal.span (Set.range f)
    let HF (J : Ideal S) (k : ℕ) : ℤ :=
      Module.finrank ℂ ((MvPolynomial.homogeneousSubmodule (Fin m) ℂ k).map
        (Ideal.Quotient.mkₐ ℂ J).toLinearMap)
    let P (k : ℤ) := a * k^3 + b * k
    let A (x : Fin m → ℂ) := Matrix.of fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i))
    0 < a ∧ m = a + b ∧ LinearIndependent ℂ f ∧ (∀ i, (f i).IsHomogeneous 2) ∧ I.IsPrime ∧
    (∀ x : Fin m → ℂ, x ≠ 0 → (∀ i, MvPolynomial.eval x (f i) = 0) →
      (A x).rank + 4 = m) ∧
    (∀ k : ℕ, 0 < k → HF I k = P k) ∧
    (∃ N, ∀ k : ℕ, N ≤ k →
      2 * HF (I^2) k = 2 * (m * P (k-1 : ℤ) - 3 * P k + 12 * (b : ℤ) * k) + 4 - bettiNumber M 3) ∧
    ∃ T : Submodule ℂ V,
      (∀ z, z ∈ T ↔ ∀ x : Fin m → ℂ, x ≠ 0 → (∀ i, MvPolynomial.eval x (f i) = 0) →
        (fun i => MvPolynomial.eval x (z i : S)) ∈ LinearMap.range (A x).mulVecLin) ∧
      2 * Module.finrank ℂ T + 4 = 2 * (m^2 + t^2) + bettiNumber M 3

def H3 : Prop :=
  ∀ d c : ℕ, 0 < d → ∃ j : ℕ, 0 < j ∧
    ∀ (m t : ℕ) (f : Fin t → MvPolynomial (Fin m) ℂ),
    let a := d * j^3
    let b := c * j
    let V := Fin t → MvPolynomial.homogeneousSubmodule (Fin m) ℂ 2
    let S := MvPolynomial (Fin m) ℂ
    let I := Ideal.span (Set.range f)
    let HF (J : Ideal S) (k : ℕ) : ℤ :=
      Module.finrank ℂ ((MvPolynomial.homogeneousSubmodule (Fin m) ℂ k).map
        (Ideal.Quotient.mkₐ ℂ J).toLinearMap)
    let P (k : ℤ) := a * k^3 + b * k
    let A (x : Fin m → ℂ) := Matrix.of fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i))
    0 < a ∧ m = a + b ∧ LinearIndependent ℂ f ∧ (∀ i, (f i).IsHomogeneous 2) ∧ I.IsPrime ∧
    (∀ x : Fin m → ℂ, x ≠ 0 → (∀ i, MvPolynomial.eval x (f i) = 0) →
      (A x).rank + 4 = m) ∧
    (∀ k : ℕ, 0 < k → HF I k = P k) ∧
    (∃ N, ∀ k : ℕ, N ≤ k →
      HF (I^2) k = m * P (k-1 : ℤ) - 3 * P k + 12 * (b : ℤ) * k + 1) →
    ∀ (r : ℕ) (X : Fin r → Fin m → ℂ) (Y : Fin r → Fin t → ℂ) (Z : Fin r → V),
      (∀ a, X a ≠ 0) → (∀ a i, MvPolynomial.eval (X a) (f i) = 0) →
      (∀ a j, ∑ i, Y a i * A (X a) i j = 0) →
      (∀ a b, ∑ i, Y a i * MvPolynomial.eval (X a) (Z b i : S) = if a = b then 1 else 0) →
      r + m^2 + t^2 ≤ Module.finrank ℂ V

lemma connected_betti_zero {n : ℕ} (M : ClosedComplexManifold.{u} n)
    [ConnectedSpace M.carrier] : bettiNumber M 0 = 1 := by
  let : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (ComplexCoordinates n) M.carrier
  let : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let X := TopCat.of M.carrier
  let R := ModuleCat.of ℚ (ULift.{u} ℚ)
  let : PathConnectedSpace X := ‹PathConnectedSpace M.carrier›
  let e := asIso (X.singularHomology₀ε R)
  exact e.toLinearEquiv.finrank_eq.trans
    ((finrank_ulift (R := ℚ) (M := ℚ)).trans (Module.finrank_self ℚ))

lemma zero_case (M : ClosedComplexManifold.{u} 0) [ConnectedSpace M.carrier] :
    ∑ i ∈ Finset.range (2 * 0 + 1), bettiNumber M i ≠ 0 + 3 := by
  simp [connected_betti_zero M]

-- Compare singular homology across universes using the simplex generators.
lemma coproduct_coordinates (ι : Type u) :
    let R := ModuleCat.of ℚ (ULift.{u} ℚ)
    let f := fun _ : ι => R
    ∃ e : (∐ f : ModuleCat.{u} ℚ) ≃ₗ[ℚ] (ι →₀ ℚ),
      ∀ i : ι, ∀ q : ℚ, e ((Limits.Sigma.ι f i).hom (ULift.up q)) = Finsupp.single i q := by
  intro R f
  let B := ModuleCat.of ℚ (ι →₀ ℚ)
  let h (i : ι) : f i ⟶ B := ModuleCat.ofHom
    ((Finsupp.lsingle i).comp (ULift.moduleEquiv (R := ℚ) (M := ℚ)).toLinearMap)
  let F : ∐ f ⟶ B := Limits.Sigma.desc h
  let G : B ⟶ ∐ f := ModuleCat.ofHom (Finsupp.linearCombination ℚ
    (fun i => (Limits.Sigma.ι f i).hom (ULift.up (1 : ℚ))))
  have hF (i : ι) (q : ℚ) : F.hom ((Limits.Sigma.ι f i).hom (ULift.up q)) = Finsupp.single i q := by
    have H := Limits.Sigma.ι_desc h i
    exact congrArg (fun k : f i ⟶ B => k.hom (ULift.up q)) H
  have hG (i : ι) (q : ℚ) : G.hom (Finsupp.single i q) = (Limits.Sigma.ι f i).hom (ULift.up q) := by
    dsimp only [G, ModuleCat.hom_ofHom]
    rw [Finsupp.linearCombination_single, ← map_smul]
    congr 1
    exact ULift.ext _ _ (mul_one q)
  have hFG : F ≫ G = 𝟙 _ := by
    apply Limits.Sigma.hom_ext
    intro i
    apply ModuleCat.hom_ext
    ext x
    obtain ⟨q⟩ := x
    change G.hom (F.hom ((Limits.Sigma.ι f i).hom (ULift.up q))) = _
    rw [hF, hG]
    rfl
  have hGF : G ≫ F = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro i q
    change F.hom (G.hom (Finsupp.single i q)) = Finsupp.single i q
    rw [hG, hF]
  exact ⟨Iso.toLinearEquiv (⟨F, G, hFG, hGF⟩ : ∐ f ≅ B), hF⟩

lemma simplex_boundary (X : SSet.{u}) :
    let R := ModuleCat.of ℚ (ULift.{u} ℚ)
    ∀ (n : ℕ) (x : X _⦋n+1⦌) (q : ℚ),
      ((X.chainComplex R).d (n+1) n).hom ((X.ιChainComplex (R := R) x).hom (ULift.up q)) =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
          (X.ιChainComplex (R := R) (X.δ i x)).hom (ULift.up q) := by
  intro R n x q
  have h := congrArg (fun k => ModuleCat.homAddEquiv k) (X.ιChainComplex_d R x)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  have H := LinearMap.congr_fun h (ULift.up q)
  rw [LinearMap.sum_apply] at H
  exact H

lemma chain_correspondence (X : SSet.{u}) (Y : SSet.{v}) (s : ∀ n : ℕ, X _⦋n⦌ ≃ Y _⦋n⦌)
    (ds : ∀ (n : ℕ) (x : X _⦋n+1⦌) (i : Fin (n+2)), s n (X.δ i x) = Y.δ i (s (n+1) x)) :
    let R := ModuleCat.of ℚ (ULift.{u} ℚ)
    let S := ModuleCat.of ℚ (ULift.{v} ℚ)
    let C := X.chainComplex R
    let D := Y.chainComplex S
    ∃ e : ∀ n : ℕ, C.X n ≃ₗ[ℚ] D.X n,
      ∀ (i j : ℕ) (z : C.X i), e j ((C.d i j).hom z) = (D.d i j).hom (e i z) := by
  intro R S C D
  have AX (n : ℕ) : ∃ a : C.X n ≃ₗ[ℚ] (X _⦋n⦌ →₀ ℚ),
      ∀ (x : X _⦋n⦌) (q : ℚ), a ((X.ιChainComplex (R := R) x).hom (ULift.up q)) = Finsupp.single x q :=
    coproduct_coordinates (X _⦋n⦌)
  have BY (n : ℕ) : ∃ b : D.X n ≃ₗ[ℚ] (Y _⦋n⦌ →₀ ℚ),
      ∀ (x : Y _⦋n⦌) (q : ℚ), b ((Y.ιChainComplex (R := S) x).hom (ULift.up q)) = Finsupp.single x q :=
    coproduct_coordinates (Y _⦋n⦌)
  choose a ha using AX
  choose b hb using BY
  let e (n : ℕ) : C.X n ≃ₗ[ℚ] D.X n :=
    (a n).trans ((Finsupp.domLCongr (R := ℚ) (s n)).trans (b n).symm)
  have hx (n : ℕ) (x : X _⦋n⦌) (q : ℚ) :
      e n ((X.ιChainComplex (R := R) x).hom (ULift.up q)) =
        (Y.ιChainComplex (R := S) (s n x)).hom (ULift.up q) := by
    apply (b n).injective
    change b n ((b n).symm ((Finsupp.domLCongr (R := ℚ) (s n))
      (a n ((X.ιChainComplex (R := R) x).hom (ULift.up q))))) = _
    rw [LinearEquiv.apply_symm_apply, show a n ((X.ιChainComplex (R := R) x).hom (ULift.up q)) =
      Finsupp.single x q from ha n x q, Finsupp.domLCongr_single]
    exact (hb n (s n x) q).symm
  refine ⟨e, ?_⟩
  intro i j z
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · change j + 1 = i at hij
    subst i
    let g : (X _⦋j+1⦌ →₀ ℚ) →ₗ[ℚ] D.X j :=
      (e j).toLinearMap.comp ((C.d (j+1) j).hom.comp (a (j+1)).symm.toLinearMap)
    let h : (X _⦋j+1⦌ →₀ ℚ) →ₗ[ℚ] D.X j :=
      (D.d (j+1) j).hom.comp ((e (j+1)).toLinearMap.comp (a (j+1)).symm.toLinearMap)
    have hg : g = h := by
      apply Finsupp.lhom_ext
      intro x q
      have hh : (a (j+1)).symm (Finsupp.single x q) =
          (X.ιChainComplex (R := R) x).hom (ULift.up q) :=
        (a (j+1)).symm_apply_eq.mpr (ha (j+1) x q).symm
      simp only [g, h, LinearMap.comp_apply, LinearEquiv.coe_coe, hh]
      rw [hx]
      unfold C D R S
      rw [simplex_boundary X, simplex_boundary Y, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hx, ds]
    have he := LinearMap.congr_fun hg (a (j+1) z)
    simpa only [g, h, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using he
  · rw [C.shape _ _ hij, D.shape _ _ hij]
    simp

lemma short_compare (A : ShortComplex (ModuleCat.{u} ℚ)) (B : ShortComplex (ModuleCat.{v} ℚ))
    (a : A.X₁ ≃ₗ[ℚ] B.X₁) (b : A.X₂ ≃ₗ[ℚ] B.X₂) (c : A.X₃ ≃ₗ[ℚ] B.X₃)
    (hf : ∀ x, b (A.f.hom x) = B.f.hom (a x)) (hg : ∀ x, c (A.g.hom x) = B.g.hom (b x)) :
    Module.finrank ℚ A.homology = Module.finrank ℚ B.homology := by
  have hk : (LinearMap.ker A.g.hom).map b.toLinearMap = LinearMap.ker B.g.hom := by
    ext y
    obtain ⟨x, rfl⟩ := b.surjective y
    rw [LinearMap.mem_ker, ← hg, map_eq_zero_iff _ c.injective]
    constructor
    · rintro ⟨w, hw, he⟩
      exact b.injective he ▸ (LinearMap.mem_ker.mp hw)
    · exact fun h => ⟨x, LinearMap.mem_ker.mpr h, rfl⟩
  let e := b.ofSubmodules _ _ hk
  have he (x : A.X₁) : e (A.moduleCatToCycles x) = B.moduleCatToCycles (a x) :=
    Subtype.ext (hf x)
  have hi : (LinearMap.range A.moduleCatToCycles).map e.toLinearMap =
      LinearMap.range B.moduleCatToCycles := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨a x, (he x).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := a.surjective x
      exact ⟨_, ⟨z, rfl⟩, he z⟩
  exact A.moduleCatHomologyIso.toLinearEquiv.finrank_eq.trans
    ((Submodule.Quotient.equiv _ _ e hi).finrank_eq.trans
      B.moduleCatHomologyIso.toLinearEquiv.finrank_eq.symm)

lemma compare_simplices (X : TopCat.{u}) (Y : TopCat.{v}) (e : X ≃ₜ Y) :
    let A := TopCat.toSSet.obj X
    let B := TopCat.toSSet.obj Y
    ∃ s : ∀ n : ℕ, A _⦋n⦌ ≃ B _⦋n⦌,
      ∀ (n : ℕ) (x : A _⦋n+1⦌) (i : Fin (n+2)), s n (A.δ i x) = B.δ i (s (n+1) x) := by
  intro A B
  let h (n : ℕ) : (SimplexCategory.toTop.{u}.obj ⦋n⦌) ≃ₜ (SimplexCategory.toTop.{v}.obj ⦋n⦌) :=
    (Homeomorph.ulift.{u} (X := SimplexCategory.toTop₀.obj ⦋n⦌)).trans
      (Homeomorph.ulift.{v} (X := SimplexCategory.toTop₀.obj ⦋n⦌)).symm
  let g (n : ℕ) := (h n).arrowCongr e
  let s (n : ℕ) : A _⦋n⦌ ≃ B _⦋n⦌ := {
    toFun := fun x => ULift.up (TopCat.ofHom
      (g n (TopCat.Hom.hom x.down)))
    invFun := fun y => ULift.up (TopCat.ofHom
      ((g n).symm (TopCat.Hom.hom y.down)))
    left_inv := by
      intro x
      apply ULift.ext
      apply TopCat.Hom.ext
      exact (g n).symm_apply_apply _
    right_inv := by
      intro y
      apply ULift.ext
      apply TopCat.Hom.ext
      exact (g n).apply_symm_apply _ }
  refine ⟨s, fun n x i => ?_⟩
  rfl

lemma betti_compare (X : TopCat.{u}) (Y : TopCat.{v}) (e : X ≃ₜ Y) (n : ℕ) :
    Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj
      (ModuleCat.of ℚ (ULift.{u} ℚ))).obj X) =
    Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{v} ℚ) n).obj
      (ModuleCat.of ℚ (ULift.{v} ℚ))).obj Y) := by
  obtain ⟨s, hs⟩ := compare_simplices X Y e
  obtain ⟨a, ha⟩ := chain_correspondence _ _ s hs
  let C := (TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℚ (ULift.{u} ℚ))
  let D := (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℚ (ULift.{v} ℚ))
  let p := (ComplexShape.down ℕ).prev n
  let q := (ComplexShape.down ℕ).next n
  exact short_compare (C.sc n) (D.sc n) (a p) (a n) (a q) (ha p n) (ha n q)

-- A countable basis codes the carrier by sets of naturals. Pull back the charts.
lemma space_small (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] :
    Small.{0} X := by
  let D := TopologicalSpace.countableBasis X
  have hc : Countable D := (TopologicalSpace.countable_countableBasis X).to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat D
  let g (x : X) : Set ℕ := Set.image f (fun s : D => x ∈ s.val)
  have h : Function.Injective g := by
    intro x y hxy
    by_contra hne
    have hx : x ∈ ({y} : Set X)ᶜ := hne
    obtain ⟨s, hs, hxs, hsub⟩ :=
      (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hx
        isClosed_singleton.isOpen_compl
    have hg : f ⟨s,hs⟩ ∈ g x := ⟨⟨s,hs⟩, hxs, rfl⟩
    rw [hxy] at hg
    obtain ⟨t, ht, he⟩ := hg
    have hy : y ∈ s := by
      have he' : t = (⟨s,hs⟩ : D) := hf he
      rw [he'] at ht
      exact ht
    exact (hsub hy) rfl
  exact small_of_injective h

lemma transfer_transition {X : Type u} {Y : Type v} {H : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]
    (e : Y ≃ₜ X) (a b : OpenPartialHomeomorph X H) :
    (e.transOpenPartialHomeomorph a).symm.trans (e.transOpenPartialHomeomorph b) =
      a.symm.trans b := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change b (e (e.symm (a.symm x))) = b (a.symm x)
    rw [e.apply_symm_apply]
  · intro x
    change a (e (e.symm (b.symm x))) = a (b.symm x)
    rw [e.apply_symm_apply]
  · ext x
    change (x ∈ a.target ∧ e (e.symm (a.symm x)) ∈ b.source) ↔
      (x ∈ a.target ∧ a.symm x ∈ b.source)
    rw [e.apply_symm_apply]

lemma transfer_manifold {n : ℕ} (M : ClosedComplexManifold.{u} n) [ConnectedSpace M.carrier]
    (K : KahlerForm M) (W : HolomorphicVolumeForm M) :
    ∃ N : ClosedComplexManifold.{0} n, ConnectedSpace N.carrier ∧
      Nonempty (KahlerForm N) ∧ Nonempty (HolomorphicVolumeForm N) ∧
      Nonempty (N.carrier ≃ₜ M.carrier) := by
  have hsmall : Small.{0} M.carrier := space_small M.carrier
  let Y := Shrink.{0} M.carrier
  let d : Y ≃ M.carrier := (equivShrink M.carrier).symm
  let : TopologicalSpace Y := d.topologicalSpace
  let e : Y ≃ₜ M.carrier := d.homeomorph
  let H := ComplexCoordinates n
  let tr (a : ComplexChart M) := e.transOpenPartialHomeomorph a.val
  let : ChartedSpace H Y := {
    atlas := Set.range tr
    chartAt := fun y => e.transOpenPartialHomeomorph (chartAt H (e y))
    mem_chart_source := fun y => mem_chart_source H (e y)
    chart_mem_atlas := fun y => ⟨⟨_, chart_mem_atlas H (e y)⟩, rfl⟩ }
  have hg : HasGroupoid Y (contDiffGroupoid ω 𝓘(ℂ, H)) := by
    constructor
    rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    unfold tr
    rw [transfer_transition]
    exact HasGroupoid.compatible x.property y.property
  let N : ClosedComplexManifold.{0} n := {
    carrier := Y
    topology := inferInstance
    charted := ‹ChartedSpace H Y›
    analytic := IsManifold.mk' 𝓘(ℂ, H) ω Y
    compact := e.symm.compactSpace
    hausdorff := e.symm.t2Space
    secondCountable := e.secondCountableTopology }
  have htr (a : ComplexChart N) : ∃ b : ComplexChart M, tr b = a.val := a.property
  choose b hb using htr
  have htarget (a : ComplexChart N) : a.val.target = (b a).val.target :=
    congrArg (fun p : OpenPartialHomeomorph Y (ComplexCoordinates n) => p.target) (hb a).symm
  have hsource (a a' : ComplexChart N) (z : ComplexCoordinates n) :
      a.val.symm z ∈ a'.val.source → (b a).val.symm z ∈ (b a').val.source := by
    rw [← hb a, ← hb a']
    change e (e.symm ((b a).val.symm z)) ∈ (b a').val.source → _
    rw [e.apply_symm_apply]
    exact id
  have hcomp (a a' : ComplexChart N) :
      (fun w => a'.val (a.val.symm w)) = fun w => (b a').val ((b a).val.symm w) := by
    rw [← hb a, ← hb a']
    funext w
    change (b a').val (e (e.symm ((b a).val.symm w))) = _
    rw [e.apply_symm_apply]
  refine ⟨N, e.symm.surjective.connectedSpace e.symm.continuous, ?_, ?_, ⟨e⟩⟩
  · refine ⟨⟨fun a => K.form (b a), ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro a
      rw [htarget]
      exact K.smooth _
    · intro a a' z hz hz'
      rw [htarget] at hz
      dsimp only
      rw [hcomp, congrFun (hcomp a a') z]
      exact K.compatible _ _ _ hz (hsource a a' z hz')
    · intro a
      rw [htarget]
      exact K.closed _
    · intro a
      rw [htarget]
      exact K.type_one_one _
    · intro a
      rw [htarget]
      exact K.positive _
  · refine ⟨⟨fun a => W.form (b a), ?_, ?_, ?_⟩⟩
    · intro a
      rw [htarget]
      exact W.holomorphic _
    · intro a a' z hz hz'
      rw [htarget] at hz
      dsimp only
      rw [hcomp, congrFun (hcomp a a') z]
      exact W.compatible _ _ _ hz (hsource a a' z hz')
    · intro a
      rw [htarget]
      exact W.nowhere_zero _

-- Equality forces the minimal array. Its moment rules out all but two dimensions.
lemma minimal_table {n : ℕ} (hn : 0 < n) (h : ℕ → ℕ → ℕ)
    (hd : ∀ p ≤ n, 0 < h p p) (hl : 0 < h 0 n) (hr : 0 < h n 0)
    (ht : (∑ p ∈ Finset.range (n+1), ∑ q ∈ Finset.range (n+1), (h p q : ℤ)) = (n : ℤ)+3)
    (f : ℕ → ℕ → ℤ) :
    (∑ p ∈ Finset.range (n+1), ∑ q ∈ Finset.range (n+1), f p q * h p q) =
      (∑ p ∈ Finset.range (n+1), f p p) + f 0 n + f n 0 := by
  let s := Finset.range (n+1)
  let d (p q : ℕ) : ℤ := (if q = p then 1 else 0) +
    (if q = n then (if p = 0 then 1 else 0) else 0) +
    (if q = 0 then (if p = n then 1 else 0) else 0)
  have heval (g : ℕ → ℕ → ℤ) :
      (∑ p ∈ s, ∑ q ∈ s, g p q * d p q) = (∑ p ∈ s, g p p) + g 0 n + g n 0 := by
    have hz : 0 ∈ s := by simp [s]
    have hm : n ∈ s := by simp [s]
    simp only [d, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', hz, hm, if_true]
    exact congrArg (fun x => x + g 0 n + g n 0)
      (Finset.sum_congr rfl fun p hp => if_pos hp)
  have hlo (p : ℕ) (hp : p ∈ s) (q : ℕ) (_hq : q ∈ s) : d p q ≤ h p q := by
    have hpp := hd p (Nat.le_of_lt_succ (Finset.mem_range.mp hp))
    simp only [d]
    split_ifs <;> subst_vars <;> omega
  have heq : (∑ p ∈ s, ∑ q ∈ s, d p q) = ∑ p ∈ s, ∑ q ∈ s, (h p q : ℤ) := by
    rw [show (∑ p ∈ s, ∑ q ∈ s, (h p q : ℤ)) = (n : ℤ)+3 from ht]
    simpa [s, add_assoc] using heval (fun _ _ => 1)
  have hrw := (Finset.sum_eq_sum_iff_of_le
    (fun p hp => Finset.sum_le_sum (hlo p hp))).mp heq
  refine Eq.trans ?_ (heval f)
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  rw [(Finset.sum_eq_sum_iff_of_le (hlo p hp)).mp (hrw p hp) q hq]

lemma diagonal_moment (n : ℕ) :
    (∑ p ∈ Finset.range (n+1), (3 * (2 * (p : ℤ) - n)^2 - n)) =
      (n : ℤ) * (n+1)^2 := by
  let F (p : ℕ) : ℤ := 2 * (p : ℤ) * (p-1 : ℤ) * (2 * (p : ℤ)-1) -
    6 * (n : ℤ) * p * (p-1 : ℤ) + (3 * (n : ℤ)^2 - n) * p
  calc
    _ = ∑ p ∈ Finset.range (n+1), (F (p+1) - F p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [F, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp only [F, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      ring

lemma moment_restriction {n : ℕ} (hn : 0 < n)
    (hm : (∑ p ∈ Finset.range (n+1), (-1 : ℤ)^(p+p) * (3 * (2 * (p : ℤ) - n)^2 - n)) +
      (-1 : ℤ)^(0+n) * (3 * (2 * (0 : ℤ) - n)^2 - n) +
      (-1 : ℤ)^(n+0) * (3 * (2 * (n : ℤ) - n)^2 - n) = 0) :
    n = 1 ∨ n = 3 := by
  have hs (p : ℕ) : (-1 : ℤ)^(p+p) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  simp only [hs, one_mul, diagonal_moment, zero_add, add_zero] at hm
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : ((n : ℤ)+1)^2 + (-1 : ℤ)^n * (6 * n - 2) = 0 := by
    apply (mul_eq_zero.mp (show (n : ℤ) * (((n : ℤ)+1)^2 + (-1 : ℤ)^n * (6 * n - 2)) = 0 from
      by linear_combination hm)).resolve_left hnz
  rcases neg_one_pow_eq_or ℤ n with he | ho
  · rw [he] at h
    have hp : (1 : ℤ) ≤ n := by omega
    nlinarith
  · rw [ho] at h
    have h' : ((n : ℤ)-1) * (n-3) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with ha | ha <;> omega

lemma equality_constraints {n : ℕ} (hn : 0 < n) (b : ℕ → ℕ)
    (ht : (∑ i ∈ Finset.range (2*n+1), b i) = n+3)
    (h : ℕ → ℕ → ℕ)
    (hd : ∀ p ≤ n, 0 < h p p) (hl : 0 < h 0 n) (hr : 0 < h n 0)
    (hb : ∀ g : ℕ → ℤ, (∑ i ∈ Finset.range (2*n+1), g i * b i) =
      ∑ p ∈ Finset.range (n+1), ∑ q ∈ Finset.range (n+1), g (p+q) * h p q)
    (hm : (∑ p ∈ Finset.range (n+1), ∑ q ∈ Finset.range (n+1),
      (-1 : ℤ)^(p+q) * (3 * (2 * (p : ℤ) - n)^2 - n) * h p q) = 0) :
    (n = 1 ∨ n = 3) ∧
    (∀ g : ℕ → ℤ, (∑ i ∈ Finset.range (2*n+1), g i * b i) =
      (∑ p ∈ Finset.range (n+1), g (p+p)) + g n + g n) := by
  have hs : (∑ p ∈ Finset.range (n+1), ∑ q ∈ Finset.range (n+1), (h p q : ℤ)) =
      (n : ℤ) + 3 := by
    have hcast : (∑ i ∈ Finset.range (2*n+1), (b i : ℤ)) = (n : ℤ)+3 := by
      exact_mod_cast ht
    simpa using (hb (fun _ => 1)).symm.trans (by simpa using hcast : _ = (n : ℤ)+3)
  have key := minimal_table hn h hd hl hr hs
  constructor
  · apply moment_restriction hn
    simpa only [Nat.cast_zero] using
      (key (fun p q => (-1 : ℤ)^(p+q) * (3 * (2 * (p : ℤ) - n)^2 - n))).symm.trans hm
  · intro g
    rw [hb g]
    simpa only [zero_add, add_zero] using key (fun p q => g (p+q))

lemma in_dimension_three (b : ℕ → ℕ)
    (hb : ∀ g : ℕ → ℤ, (∑ i ∈ Finset.range (2*3+1), g i * b i) =
      (∑ p ∈ Finset.range (3+1), g (p+p)) + g 3 + g 3) :
    b 1 = 0 ∧ b 2 = 1 ∧ b 3 = 2 := by
  have h1 := hb (fun i => if i = 1 then 1 else 0)
  have h2 := hb (fun i => if i = 2 then 1 else 0)
  have h3 := hb (fun i => if i = 3 then 1 else 0)
  simp only [show 2*3+1 = (7 : ℕ) by decide, Finset.sum_range_succ,
    Finset.sum_range_zero] at h1 h2 h3
  norm_num at h1 h2 h3
  omega

-- Extract a finite interpolation problem from the pointwise normal conditions.
lemma interpolate_rows {V ι : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Submodule ℂ V) (L : ι → V →ₗ[ℂ] ℂ)
    (sep : ∀ v : V, v ∉ T → ∃ i, L i v ≠ 0)
    (r : ℕ) (hr : r + Module.finrank ℂ T ≤ Module.finrank ℂ V) :
    ∃ (a : Fin r → ι) (z : Fin r → V),
      ∀ i j, L (a i) (z j) = if i = j then 1 else 0 := by
  induction r with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨a, z, haz⟩ := ih (by omega)
    let F : V →ₗ[ℂ] (Fin r → ℂ) := LinearMap.pi (fun i => L (a i))
    have hnot : ¬ LinearMap.ker F ≤ T := by
      intro hh
      have hle := Submodule.finrank_mono hh
      have hdim := F.finrank_range_add_finrank_ker
      have hmem := F.range.finrank_le
      rw [Module.finrank_pi, Fintype.card_fin] at hmem
      omega
    obtain ⟨v, hv, hvt⟩ := Set.not_subset.mp hnot
    obtain ⟨p, hp⟩ := sep v hvt
    let w := (L p v)⁻¹ • v
    have hw : L p w = 1 := by simp [w, hp]
    have hz (i : Fin r) : L (a i) w = 0 := by
      have hi : L (a i) v = 0 := congrFun (LinearMap.mem_ker.mp hv) i
      simp [w, hi]
    refine ⟨Fin.cons p a, Fin.cons w (fun j => z j - L p (z j) • w), ?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hw, hz, haz]
    exact Ne.symm (Fin.succ_ne_zero _)

lemma separate_column {m t : ℕ} (A : Matrix (Fin t) (Fin m) ℂ)
    (b : Fin t → ℂ) (hb : b ∉ LinearMap.range A.mulVecLin) :
    ∃ y : Fin t → ℂ, (∀ j, ∑ i, y i * A i j = 0) ∧ ∑ i, y i * b i ≠ 0 := by
  let U := LinearMap.range A.mulVecLin
  have hne : U.mkQ b ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hb
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℂ hne
  let G := g.comp U.mkQ
  let y := fun i : Fin t => G (Pi.single i 1)
  have hy (v : Fin t → ℂ) : ∑ i, y i * v i = G v := by
    have hv : (∑ i, v i • (Pi.single i 1 : Fin t → ℂ)) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = G (∑ i, v i • (Pi.single i 1 : Fin t → ℂ)) := by
        simp [y, map_sum, mul_comm]
      _ = _ := by rw [hv]
  refine ⟨y, fun j => ?_, (hy b).symm ▸ hg⟩
  change (∑ i, y i * (A.col j) i) = 0
  rw [hy, ← A.mulVec_single_one j, ← Matrix.mulVecLin_apply]
  have hq : U.mkQ (A.mulVecLin (Pi.single j 1)) = 0 :=
    (Submodule.Quotient.mk_eq_zero U).mpr ⟨_, rfl⟩
  exact (congrArg g hq).trans (map_zero g)

lemma quadratic_interpolation {m t : ℕ} (f : Fin t → MvPolynomial (Fin m) ℂ)
    (T : Submodule ℂ (Fin t → MvPolynomial.homogeneousSubmodule (Fin m) ℂ 2)) :
    let V := Fin t → MvPolynomial.homogeneousSubmodule (Fin m) ℂ 2
    let S := MvPolynomial (Fin m) ℂ
    let A (x : Fin m → ℂ) := Matrix.of fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i))
    (∀ z, z ∈ T ↔ ∀ x : Fin m → ℂ, x ≠ 0 → (∀ i, MvPolynomial.eval x (f i) = 0) →
        (fun i => MvPolynomial.eval x (z i : S)) ∈ LinearMap.range (A x).mulVecLin) →
    (∀ (r : ℕ) (X : Fin r → Fin m → ℂ) (Y : Fin r → Fin t → ℂ) (Z : Fin r → V),
      (∀ a, X a ≠ 0) → (∀ a i, MvPolynomial.eval (X a) (f i) = 0) →
      (∀ a j, ∑ i, Y a i * A (X a) i j = 0) →
      (∀ a b, ∑ i, Y a i * MvPolynomial.eval (X a) (Z b i : S) = if a = b then 1 else 0) →
      r + m^2 + t^2 ≤ Module.finrank ℂ V) →
    m^2 + t^2 ≤ Module.finrank ℂ T := by
  intro V S A hT hbound
  let B := {p : (Fin m → ℂ) × (Fin t → ℂ) //
    p.1 ≠ 0 ∧ (∀ i, MvPolynomial.eval p.1 (f i) = 0) ∧ (∀ j, ∑ i, p.2 i * A p.1 i j = 0)}
  let L (p : B) : V →ₗ[ℂ] ℂ := {
    toFun := fun z => ∑ i, p.val.2 i * MvPolynomial.eval p.val.1 (z i : S)
    map_add' := by
      intro u v
      unfold V at *
      simp only [Pi.add_apply, Submodule.coe_add, map_add, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      unfold V at *
      simp only [Pi.smul_apply, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,
        map_mul, MvPolynomial.eval_C, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _ }
  have sep : ∀ v : V, v ∉ T → ∃ p, L p v ≠ 0 := by
    intro v h
    rw [hT] at h
    push Not at h
    obtain ⟨x, hx, hf, hbad⟩ := h
    obtain ⟨y, hy, hne⟩ := separate_column (A x) _ hbad
    exact ⟨⟨(x,y), hx, hf, hy⟩, hne⟩
  have hfin : Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ 2) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  let r := Module.finrank ℂ V - Module.finrank ℂ T
  have hle : Module.finrank ℂ T ≤ Module.finrank ℂ V := T.finrank_le
  obtain ⟨a, z, h⟩ := interpolate_rows T L sep r (Nat.sub_add_cancel hle).le
  have hb := hbound r (fun i => (a i).val.1) (fun i => (a i).val.2) z
    (fun i => (a i).property.1) (fun i => (a i).property.2.1) (fun i => (a i).property.2.2) h
  rw [Nat.add_assoc, ← Nat.sub_add_cancel hle] at hb
  exact Nat.le_of_add_le_add_left hb

lemma rule_out_threefold (h2 : H2) (h3 : H3)
    (M : ClosedComplexManifold.{0} 3) [ConnectedSpace M.carrier]
    (K : Nonempty (KahlerForm M)) (W : Nonempty (HolomorphicVolumeForm M))
    (hb : bettiNumber M 1 = 0 ∧ bettiNumber M 2 = 1 ∧ bettiNumber M 3 = 2) : False := by
  obtain ⟨h1b, h2b, h3b⟩ := hb
  obtain ⟨d, c, hd, models⟩ := h2 M K W h1b h2b
  obtain ⟨j, hj, bound⟩ := h3 d c hd
  obtain ⟨m, t, f, ha, hm, hli, hq, hp, hjac, hf, ⟨N, hn⟩, T, hT, ht⟩ := models j hj
  have hlow : m^2 + t^2 ≤ Module.finrank ℂ T := by
    apply quadratic_interpolation f T hT
    apply bound m t f
    refine ⟨ha, hm, hli, hq, hp, hjac, hf, N, ?_⟩
    intro k hk
    have hk' := hn k hk
    rw [h3b] at hk'
    omega
  rw [h3b] at ht
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_373540.main := by
  intro h1 h2 h3 n X hc KX WX htX
  by_cases h0 : n = 0
  · subst n
    exact (zero_case X htX).elim
  by_cases he : n = 1
  · exact he
  obtain ⟨M, hM, K, W, ⟨e⟩⟩ := transfer_manifold X KX.some WX.some
  have hbetti : bettiNumber M = bettiNumber X := by
    funext i
    exact betti_compare (TopCat.of M.carrier) (TopCat.of X.carrier) e i
  have ht : (∑ i ∈ Finset.range (2 * n + 1), bettiNumber M i) = n + 3 := by
    rw [hbetti]
    exact htX
  obtain ⟨h, hd, hl, hr, hb, hm⟩ := h1 n M (by omega) K W
  obtain ⟨hn, hb'⟩ := equality_constraints (by omega : 0 < n) (bettiNumber M) ht h hd hl hr hb hm
  have he3 := hn.resolve_left he
  subst n
  exact (rule_out_threefold h2 h3 M K W (in_dimension_three _ hb')).elim

end OMA.R_mo_373540_R1
