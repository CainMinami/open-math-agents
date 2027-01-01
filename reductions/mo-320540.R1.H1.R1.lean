import OMAReductions.R_mo_320540_R1

/-!
# Single exponentials from logarithms of eigenvalues

Source: https://mathoverflow.net/questions/320540
The stabilizer formulation is due to YCor. The path argument adapts
@para1lel's parameterization in PR #259956.

First seek a semisimple representative in each coset φ C_x, where C_x
stabilizes x. This asks for more than an exponential representative,
which need not be semisimple. Then join a semisimple representative to
the identity by a path diagonal in one fixed basis.

Lift each diagonal entry along the complex exponential starting at zero.
On a nonzero bracket coefficient the eigenvalues multiply, so uniqueness
of the lifts makes their logarithms add. The resulting diagonal operator
is a derivation, hence inner. Exponentiation in the original basis
recovers the representative. For the reverse inclusion we construct
a path of automorphisms directly.
-/

-- Credit: @winsid96

namespace OMA.R_mo_320540_R1_H1_R1

open NormedSpace OMA.S_mo_320540
open scoped Matrix Matrix.Norms.Operator

/-- Right multiplication by an element fixing x makes φ semisimple. -/
def H1 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    [Module.Free ℂ L] [LieAlgebra.IsSemisimple ℂ L] (x : L),
    LieAlgebra.IsRegular ℂ x → (LieAlgebra.ad ℂ L x).IsSemisimple →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ L)
      (φ : L ≃ₗ⁅ℂ⁆ L), IsInIdentityComponent b φ →
      ∃ s : L ≃ₗ⁅ℂ⁆ L, IsInIdentityComponent b s ∧ s x = x ∧
        Module.End.IsSemisimple (s.trans φ).toLinearEquiv.toLinearMap

/-- Join a semisimple automorphism to the identity inside a single
diagonal subgroup. Continuity is required on each diagonal entry. -/
def H2 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    [Module.Free ℂ L] [LieAlgebra.IsSemisimple ℂ L]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ L)
    (ψ : L ≃ₗ⁅ℂ⁆ L), IsInIdentityComponent b ψ →
      Module.End.IsSemisimple ψ.toLinearEquiv.toLinearMap →
      ∃ (e : Module.Basis ι ℂ L) (γ : ℝ → (L ≃ₗ⁅ℂ⁆ L)) (u : ι → C(ℝ, ℂ)),
        γ 0 = .refl ∧ γ 1 = ψ ∧ ∀ i t, γ t (e i) = u i t • e i

variable {L ι : Type} [LieRing L] [LieAlgebra ℂ L] [Fintype ι] [DecidableEq ι]

/-- Exponentiating an inner derivation preserves the bracket.
No regularity or semisimplicity assumption is needed. -/
theorem expAd_lie (b : Module.Basis ι ℂ L) (y x z : L) :
    expAd b y ⁅x,z⁆ = ⁅expAd b y x, expAd b y z⁆ := by
  let : NormedAddCommGroup L :=
    NormedAddCommGroup.induced L (ι → ℂ) b.equivFun b.equivFun.injective
  let : NormedSpace ℂ L := NormedSpace.induced ℂ L (ι → ℂ) b.equivFun
  let : Module.Finite ℂ L := Module.Finite.of_basis b
  let : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
  let C : (L →ₗ[ℂ] L) ≃ₗ[ℂ] (L →L[ℂ] L) := LinearMap.toContinuousLinearMap
  let M : Matrix ι ι ℂ →L[ℂ] (L →L[ℂ] L) :=
    (C.toLinearMap.comp (Matrix.toLin b b).toLinearMap).toContinuousLinearMap
  let B : L →L[ℂ] (L →L[ℂ] L) :=
    (C.toLinearMap.comp (LieAlgebra.ad ℂ L).toLinearMap).toContinuousLinearMap
  let A := LinearMap.toMatrix b b (LieAlgebra.ad ℂ L y)
  let E (t : ℂ) := M (exp (t • A))
  have mult (P Q : Matrix ι ι ℂ) (v : L) : M (P * Q) v = M P (M Q v) := by
    change Matrix.toLin b b (P * Q) v = Matrix.toLin b b P (Matrix.toLin b b Q v)
    rw [Matrix.toLin_mul b b b]
    rfl
  have ad (v : L) : M A v = ⁅y,v⁆ := by
    change Matrix.toLin b b (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L y)) v = _
    rw [Matrix.toLin_toMatrix, LieAlgebra.ad_apply]
  have velocity (t : ℂ) (v : L) :
      HasDerivAt (fun u => E u v) ⁅y,E t v⁆ t := by
    have h : HasDerivAt E (M (A * exp (t • A))) t :=
      M.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
    have h' := h.clm_apply (hasDerivAt_const t v)
    rw [mult, ad, map_zero, add_zero] at h'
    exact h'
  let F (t : ℂ) := E (1 - t) ⁅E t x,E t z⁆
  have stationary (t : ℂ) : HasDerivAt F 0 t := by
    have db : HasDerivAt (fun u => B (E u x)) (B ⁅y,E t x⁆) t :=
      B.hasFDerivAt.comp_hasDerivAt t (velocity t x)
    have inner : HasDerivAt (fun u => ⁅E u x,E u z⁆)
        (⁅⁅y,E t x⁆,E t z⁆ + ⁅E t x,⁅y,E t z⁆⁆) t :=
      db.clm_apply (velocity t z)
    rw [← leibniz_lie] at inner
    have back : HasDerivAt E (M (exp ((1-t) • A) * A)) (1-t) :=
      M.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_exp_smul_const A (1-t))
    have rev := back.scomp t ((hasDerivAt_id' t).const_sub 1)
    rw [neg_one_smul] at rev
    have h := rev.clm_apply inner
    rw [neg_apply, mult, ad] at h
    change HasDerivAt F (-E (1-t) ⁅y,⁅E t x,E t z⁆⁆ + E (1-t) ⁅y,⁅E t x,E t z⁆⁆) t at h
    rwa [neg_add_cancel] at h
  have h := is_const_of_deriv_eq_zero (fun t => (stationary t).differentiableAt)
    (fun t => (stationary t).deriv) 0 1
  have e0 (v : L) : E 0 v = v := by
    unfold E
    rw [zero_smul, exp_zero]
    change Matrix.toLin b b 1 v = _
    rw [Matrix.toLin_one]
    rfl
  have e1 (v : L) : E 1 v = expAd b y v := by
    unfold E
    rw [one_smul]
    rfl
  simpa only [F, sub_zero, sub_self, e0, e1] using h

/-- A path within the automorphism group, parametrized by real t. -/
lemma exponentialPath (b : Module.Basis ι ℂ L) (y : L) :
    ∃ φ : L ≃ₗ⁅ℂ⁆ L, IsInIdentityComponent b φ ∧ ∀ z, φ z = expAd b y z := by
  let aut : L → (L ≃ₗ⁅ℂ⁆ L) := fun v =>
    let A := LinearMap.toMatrix b b (LieAlgebra.ad ℂ L v)
    let eqv := Matrix.toLinOfInv b b (M := exp A) (M' := exp (-A))
      (by rw [← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right,
        add_neg_cancel, exp_zero])
      (by rw [← Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left,
        neg_add_cancel, exp_zero])
    { eqv with map_lie' := fun {x z} => expAd_lie b v x z }
  have mat (v : L) : LinearMap.toMatrix b b (aut v).toLinearEquiv.toLinearMap =
      exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L v)) :=
    LinearMap.toMatrix_toLin b b _
  refine ⟨aut y, ?_, fun _ => rfl⟩
  refine ⟨fun t : ℝ => aut ((t : ℂ) • y), ?_, ?_, ?_⟩
  · simp only [mat, map_smul]
    exact exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  · ext x
    change expAd b ((↑(0 : ℝ) : ℂ) • y) x = x
    simp [expAd]
  · simp

theorem trans_path {b : Module.Basis ι ℂ L} {φ ψ : L ≃ₗ⁅ℂ⁆ L}
    (hφ : IsInIdentityComponent b φ) (hψ : IsInIdentityComponent b ψ) :
    IsInIdentityComponent b (φ.trans ψ) := by
  obtain ⟨p, hp, hp0, hp1⟩ := hφ
  obtain ⟨q, hq, hq0, hq1⟩ := hψ
  refine ⟨fun t => (p t).trans (q t), ?_, ?_, ?_⟩
  · change Continuous fun t => LinearMap.toMatrix b b
      ((q t).toLinearEquiv.toLinearMap.comp (p t).toLinearEquiv.toLinearMap)
    simp only [LinearMap.toMatrix_comp b b b]
    exact hq.mul hp
  · change (p 0).trans (q 0) = _
    rw [hp0, hq0]
    rfl
  · change (p 1).trans (q 1) = _
    rw [hp1, hq1]

/-- Lift the eigenvalues starting at zero. Uniqueness forces additivity
of the lifts when the eigenvalues multiply, without a period ambiguity. -/
lemma liftWeights {κ : Type} (u : κ → C(ℝ, ℂ)) (h0 : ∀ i, u i 0 = 1)
    (hn : ∀ i t, u i t ≠ 0) :
    ∃ w : κ → ℂ, (∀ i, Complex.exp (w i) = u i 1) ∧
      ∀ i j k, (∀ t, u k t = u i t * u j t) → w k = w i + w j := by
  have lift (i : κ) : ∃! f : C(ℝ, ℂ), f 0 = 0 ∧ Complex.exp ∘ f = u i :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts (u i)
      (Complex.exp_zero.trans (h0 i).symm) (hn i)
  choose f hf using fun i => (lift i).exists
  have val (i : κ) (t : ℝ) : Complex.exp (f i t) = u i t := congrFun (hf i).2 t
  refine ⟨fun i => f i 1, fun i => val i 1, ?_⟩
  intro i j k hk
  let total : C(ℝ, ℂ) := ⟨fun t => f i t + f j t, (f i).continuous.add (f j).continuous⟩
  have eq : f k = total := by
    apply (lift k).unique (hf k)
    constructor
    · change f i 0 + f j 0 = 0
      rw [(hf i).1, (hf j).1, add_zero]
    · funext t
      change Complex.exp (f i t + f j t) = u k t
      rw [Complex.exp_add, val, val, hk]
  exact DFunLike.congr_fun eq 1

/-- A path within a single diagonal subgroup gives compatible labels. -/
lemma pathLabels (e : Module.Basis ι ℂ L) (γ : ℝ → (L ≃ₗ⁅ℂ⁆ L))
    (u : ι → C(ℝ, ℂ)) (start : γ 0 = .refl)
    (diag : ∀ i t, γ t (e i) = u i t • e i) :
    ∃ w : ι → ℂ, (∀ i, γ 1 (e i) = Complex.exp (w i) • e i) ∧
      ∀ i j k, e.repr ⁅e i, e j⁆ k ≠ 0 → w k = w i + w j := by
  have coord (t : ℝ) (k : ι) (z : L) :
      e.repr (γ t z) k = u k t * e.repr z k := by
    have h : (e.coord k).comp (γ t).toLinearEquiv.toLinearMap = u k t • e.coord k := by
      apply e.ext
      intro i
      change e.repr (γ t (e i)) k = u k t * e.repr (e i) k
      rw [diag, map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hi : i = k
      · rw [hi]
      · simp [Ne.symm hi]
    exact LinearMap.congr_fun h z
  have h0 (i : ι) : u i 0 = 1 := by
    have h := coord 0 i (e i)
    simpa [start] using h.symm
  have hn (i : ι) (t : ℝ) : u i t ≠ 0 := by
    intro h
    apply e.ne_zero i
    apply (γ t).injective
    change γ t (e i) = γ t 0
    rw [diag, h, zero_smul]
    exact (map_zero (γ t).toLinearEquiv).symm
  obtain ⟨w, hw, add⟩ := liftWeights u h0 hn
  refine ⟨w, fun i => by rw [diag, hw], ?_⟩
  intro i j k hk
  apply add i j k
  intro t
  have h := coord t k ⁅e i, e j⁆
  rw [LieEquiv.map_lie, diag, diag, smul_lie, lie_smul, smul_smul,
    map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ hk h.symm

/-- The bracket relation on labels makes the diagonal linear map a derivation. -/
lemma innerLabels [Module.Finite ℂ L] [LieAlgebra.IsSemisimple ℂ L]
    (e : Module.Basis ι ℂ L) (w : ι → ℂ)
    (h : ∀ i j k, e.repr ⁅e i, e j⁆ k ≠ 0 → w k = w i + w j) :
    ∃ y : L, LinearMap.toMatrix e e (LieAlgebra.ad ℂ L y) = Matrix.diagonal w := by
  let D := Matrix.toLin e e (Matrix.diagonal w)
  have db (i : ι) : D (e i) = w i • e i := by
    simp [D, Matrix.toLin_self, Matrix.diagonal_apply, ite_smul]
  have coeff (z : L) (k : ι) : e.repr (D z) k = w k * e.repr z k := by
    change e.equivFun (e.equivFun.symm (Matrix.diagonal w *ᵥ e.equivFun z)) k = _
    rw [e.equivFun.apply_symm_apply, Matrix.mulVec_diagonal]
    rfl
  have basisRule (i j : ι) :
      D ⁅e i, e j⁆ = ⁅D (e i), e j⁆ + ⁅e i, D (e j)⁆ := by
    rw [db, db, smul_lie, lie_smul, ← add_smul]
    apply e.ext_elem_iff.mpr
    intro k
    rw [coeff, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hz : e.repr ⁅e i, e j⁆ k = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [h i j k hz]
  have rule (x z : L) : D ⁅x,z⁆ = ⁅D x,z⁆ + ⁅x,D z⁆ := by
    rw [← e.sum_repr x, ← e.sum_repr z]
    simp only [map_sum, sum_lie, lie_sum, smul_lie, lie_smul, map_smul,
      basisRule, smul_add, Finset.sum_add_distrib]
  let d : LieDerivation ℂ L L := ⟨D, fun x z => by
    rw [rule, ← lie_skew z (D x), sub_neg_eq_add, add_comm]⟩
  obtain ⟨y, hy⟩ := LieDerivation.IsKilling.exists_eq_ad d
  refine ⟨y, ?_⟩
  have hd : LieAlgebra.ad ℂ L y = D := by
    rw [← LieDerivation.coe_ad_apply_eq_ad_apply, hy]
  rw [hd]
  exact LinearMap.toMatrix_toLin e e _

/-- The matrix exponential is unchanged as an operator when we change bases. -/
lemma changeBasisExp (e b : Module.Basis ι ℂ L) (A : L →ₗ[ℂ] L) :
    Matrix.toLin b b (exp (LinearMap.toMatrix b b A)) =
      Matrix.toLin e e (exp (LinearMap.toMatrix e e A)) := by
  let C := (LinearMap.toMatrixAlgEquiv b).symm.trans (LinearMap.toMatrixAlgEquiv e)
  have cont : Continuous C := C.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have comm := map_exp C cont (LinearMap.toMatrix b b A)
  change LinearMap.toMatrix e e (Matrix.toLin b b (exp (LinearMap.toMatrix b b A))) =
    exp (LinearMap.toMatrix e e (Matrix.toLin b b (LinearMap.toMatrix b b A))) at comm
  rw [Matrix.toLin_toMatrix] at comm
  rw [← comm, Matrix.toLin_toMatrix]

lemma diagonalExp (e : Module.Basis ι ℂ L) (w : ι → ℂ) (i : ι) :
    Matrix.toLin e e (exp (Matrix.diagonal w)) (e i) = Complex.exp (w i) • e i := by
  rw [Matrix.exp_diagonal]
  simp [Matrix.toLin_self, Matrix.diagonal_apply, ite_smul, Complex.exp_eq_exp_ℂ]

lemma fromLabels [Module.Finite ℂ L] [LieAlgebra.IsSemisimple ℂ L]
    (b e : Module.Basis ι ℂ L) (φ : L ≃ₗ⁅ℂ⁆ L) (w : ι → ℂ)
    (he : ∀ i, φ (e i) = Complex.exp (w i) • e i)
    (h : ∀ i j k, e.repr ⁅e i, e j⁆ k ≠ 0 → w k = w i + w j) :
    ∃ y : L, ∀ x : L, expAd b y x = φ x := by
  obtain ⟨y, hy⟩ := innerLabels e w h
  refine ⟨y, ?_⟩
  have eq : Matrix.toLin b b (exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L y))) =
      φ.toLinearEquiv.toLinearMap := by
    rw [changeBasisExp e b, hy]
    apply e.ext
    intro i
    exact (diagonalExp e w i).trans (he i).symm
  exact fun x => LinearMap.congr_fun eq x

theorem main : H1 → H2 → OMA.R_mo_320540_R1.H1 := by
  intro select lift L _ _ _ _ _ x _ hx hs ι _ _ b
  apply Set.Subset.antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨s, hpath, hfix, hss⟩ := select L x hx hs b φ hφ
    obtain ⟨e, γ, u, h0, h1, diag⟩ := lift L b (s.trans φ) (trans_path hpath hφ) hss
    obtain ⟨w, he, hw⟩ := pathLabels e γ u h0 diag
    rw [h1] at he
    obtain ⟨y, hy⟩ := fromLabels b e _ w he hw
    refine ⟨y, ?_⟩
    rw [hy]
    change φ (s x) = φ x
    rw [hfix]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨φ, hφ, h⟩ := exponentialPath b y
    exact ⟨φ, hφ, h x⟩

end OMA.R_mo_320540_R1_H1_R1
