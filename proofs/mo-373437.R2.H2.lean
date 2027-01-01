import OMAReductions.R_mo_373437_R2

open OMA.S_mo_373437 OMA.R_mo_373437_R2 Manifold Matrix Filter
open scoped Manifold ContDiff BigOperators Topology

namespace MO373437H2Proof

/-! ### Section 1: Elementary calculus and matrix smoothness helpers -/

private lemma coord_basis_decomp {n : ℕ} (v : Model n) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma coordinateDerivative_congr_of_eventuallyEq {n : ℕ} {f g : Model n → ℝ}
    {x : Model n} (h : f =ᶠ[𝓝 x] g) (i : Fin n) :
    coordinateDerivative i f x = coordinateDerivative i g x := by
  unfold coordinateDerivative
  rw [h.fderiv_eq]

private lemma coordinateDerivative_add {n : ℕ} {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    coordinateDerivative i (fun y => f y + g y) x =
      coordinateDerivative i f x + coordinateDerivative i g x := by
  unfold coordinateDerivative
  change fderiv ℝ (f + g) x (EuclideanSpace.single i 1) = _
  rw [fderiv_add hf hg]
  rfl

private lemma coordinateDerivative_sub {n : ℕ} {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    coordinateDerivative i (fun y => f y - g y) x =
      coordinateDerivative i f x - coordinateDerivative i g x := by
  unfold coordinateDerivative
  change fderiv ℝ (f - g) x (EuclideanSpace.single i 1) = _
  rw [fderiv_sub hf hg]
  rfl

private lemma coordinateDerivative_const_mul {n : ℕ} (c : ℝ) {f : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    coordinateDerivative i (fun y => c * f y) x = c * coordinateDerivative i f x := by
  unfold coordinateDerivative
  change fderiv ℝ (c • f) x (EuclideanSpace.single i 1) = _
  rw [fderiv_const_smul hf]
  rfl

private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by
  change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.2 le_top

private lemma coordinateDerivative_mul {n : ℕ} {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    coordinateDerivative i (fun y => f y * g y) x =
      coordinateDerivative i f x * g x + f x * coordinateDerivative i g x := by
  unfold coordinateDerivative
  change fderiv ℝ (f * g) x (EuclideanSpace.single i 1) = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp
  ring

private lemma coordinateDerivative_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Model n → ℝ) {x : Model n}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin n) :
    coordinateDerivative i (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, coordinateDerivative i (f a) x := by
  unfold coordinateDerivative
  have h := (HasFDerivAt.fun_sum (u := s) (fun a ha => (hf a ha).hasFDerivAt)).fderiv
  rw [h]
  simp

private lemma coordinateDerivative_const {n : ℕ} (c : ℝ) (x : Model n) (i : Fin n) :
    coordinateDerivative i (fun _ : Model n => c) x = 0 := by
  unfold coordinateDerivative
  simp

private lemma contDiffAt_coordinateDerivative {n : ℕ} {f : Model n → ℝ} {x : Model n}
    (hf : ContDiffAt ℝ ∞ f x) (i : Fin n) :
    ContDiffAt ℝ ∞ (coordinateDerivative i f) x := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have happ : ContDiffAt ℝ ∞
      (fun L : Model n →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) (fderiv ℝ f x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt
  exact happ.comp x hfd

private lemma coordinateDerivative_comm {n : ℕ} {f : Model n → ℝ} {x : Model n}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    coordinateDerivative i (coordinateDerivative j f) x =
      coordinateDerivative j (coordinateDerivative i f) x := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hdiff_ev : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with y hy
    exact (hy.differentiableAt (by simp)).hasFDerivAt
  have hfd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hfd.differentiableAt (by simp)).hasFDerivAt
  have hsymm := second_derivative_symmetric_of_eventually_of_real hdiff_ev hfd2
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hstep : ∀ a b : Fin n,
      coordinateDerivative a (coordinateDerivative b f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    unfold coordinateDerivative
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp
      x hfd2).fderiv
    change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))) ∘ fderiv ℝ f) x
      (EuclideanSpace.single a 1) = _
    rw [hcomp]
    rfl
  rw [hstep i j, hstep j i, hsymm]

private noncomputable def jacMat {n : ℕ} (ψ : Model n → Model n) (x : Model n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun p i => (fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ))) p

private lemma jacMat_eq_coordDeriv {n : ℕ} {ψ : Model n → Model n} {x : Model n}
    (hψ : DifferentiableAt ℝ ψ x) (p i : Fin n) :
    jacMat ψ x p i = coordinateDerivative i (fun y => ψ y p) x := by
  unfold jacMat coordinateDerivative
  let ev : Model n →L[ℝ] ℝ := EuclideanSpace.proj p
  have hcomp : HasFDerivAt (fun y => ev (ψ y)) (ev.comp (fderiv ℝ ψ x)) x :=
    ev.hasFDerivAt.comp x hψ.hasFDerivAt
  change (ev.comp (fderiv ℝ ψ x)) (EuclideanSpace.single i 1) = _
  rw [← hcomp.fderiv]
  rfl

private lemma contDiffAt_jacMat {n : ℕ} {ψ : Model n → Model n} {x : Model n}
    (hψ : ContDiffAt ℝ ∞ ψ x) (p i : Fin n) :
    ContDiffAt ℝ ∞ (fun y => jacMat ψ y p i) x := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ ψ) x := hψ.fderiv_right (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun L : Model n →L[ℝ] Model n => L (EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ ψ x) :=
    (ContinuousLinearMap.apply ℝ (Model n) (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun v : Model n => v p) (fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
    (EuclideanSpace.proj p : Model n →L[ℝ] ℝ).contDiff.contDiffAt
  exact h2.comp x (h1.comp x hfd)

private lemma differentiableAt_jacMat {n : ℕ} {ψ : Model n → Model n} {x : Model n}
    (hψ : ContDiffAt ℝ 2 ψ x) (p i : Fin n) :
    DifferentiableAt ℝ (fun y => jacMat ψ y p i) x := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun L : Model n →L[ℝ] Model n => L (EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ ψ x) :=
    (ContinuousLinearMap.apply ℝ (Model n) (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun v : Model n => v p) (fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
    (EuclideanSpace.proj p : Model n →L[ℝ] ℝ).contDiff.contDiffAt
  exact (h2.comp x (h1.comp x hfd)).differentiableAt (by simp)

private lemma jacMat_deriv_symm {n : ℕ} {ψ : Model n → Model n} {x : Model n}
    (hψ : ContDiffAt ℝ 2 ψ x) (p i j : Fin n) :
    coordinateDerivative i (fun y => jacMat ψ y p j) x =
      coordinateDerivative j (fun y => jacMat ψ y p i) x := by
  have hψp : ContDiffAt ℝ 2 (fun y => ψ y p) x :=
    (EuclideanSpace.proj p : Model n →L[ℝ] ℝ).contDiff.contDiffAt.comp x hψ
  have hev : ∀ k : Fin n, (fun y => jacMat ψ y p k) =ᶠ[𝓝 x] coordinateDerivative k (fun y => ψ y p) := by
    intro k
    filter_upwards [hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with y hy
    exact jacMat_eq_coordDeriv (hy.differentiableAt (by simp)) p k
  rw [coordinateDerivative_congr_of_eventuallyEq (hev j) i,
      coordinateDerivative_congr_of_eventuallyEq (hev i) j]
  exact coordinateDerivative_comm hψp i j

private lemma coordinateDerivative_comp {n : ℕ} {f : Model n → ℝ} {ψ : Model n → Model n}
    {x : Model n} (hf : DifferentiableAt ℝ f (ψ x)) (hψ : DifferentiableAt ℝ ψ x) (i : Fin n) :
    coordinateDerivative i (fun y => f (ψ y)) x =
      ∑ p : Fin n, jacMat ψ x p i * coordinateDerivative p f (ψ x) := by
  unfold coordinateDerivative
  have hcomp : HasFDerivAt (fun y => f (ψ y)) ((fderiv ℝ f (ψ x)).comp (fderiv ℝ ψ x)) x :=
    hf.hasFDerivAt.comp x hψ.hasFDerivAt
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [coord_basis_decomp (fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)))]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul, smul_eq_mul]
  rfl

private lemma contDiffAt_finset_prod {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Model n → ℝ) {x : Model n} (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert ha] using h1.mul h2

private lemma contDiffAt_det {n : ℕ} {A : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  have heq : (fun y => (A y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_finset_prod Finset.univ (fun i y => A y (σ i) i) fun i _ => hA (σ i) i)

private lemma contDiffAt_adjugate {n : ℕ} {A : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun y => (A y).adjugate a b) x := by
  have heq : (fun y => (A y).adjugate a b) =
      fun y => ((A y).updateRow b (Pi.single a (1 : ℝ))).det := by
    funext y
    exact Matrix.adjugate_apply (A y) a b
  rw [heq]
  apply contDiffAt_det
  intro i j
  by_cases hi : i = b
  · subst hi
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hi]
    exact hA i j

private lemma contDiffAt_matrix_inv {n : ℕ} {A : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) (hdet : (A x).det ≠ 0) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun y => (A y)⁻¹ a b) x := by
  have heq : (fun y => (A y)⁻¹ a b) = fun y => ((A y).det)⁻¹ * (A y).adjugate a b := by
    funext y
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact ((contDiffAt_det hA).inv hdet).mul (contDiffAt_adjugate hA a b)

private lemma contDiffAt_christoffel {n : ℕ} {g : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (a i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => christoffel g y a i j) x := by
  unfold christoffel
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro b _
  refine (contDiffAt_matrix_inv hg hdet a b).mul ?_
  exact ((contDiffAt_coordinateDerivative (hg j b) i).add
    (contDiffAt_coordinateDerivative (hg i b) j)).sub
    (contDiffAt_coordinateDerivative (hg i j) b)

private lemma contDiffAt_curvature {n : ℕ} {g : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (a i j k : Fin n) :
    ContDiffAt ℝ ∞ (fun y => curvature g y a i j k) x := by
  unfold curvature
  refine ((contDiffAt_coordinateDerivative (contDiffAt_christoffel hg hdet a j k) i).sub
    (contDiffAt_coordinateDerivative (contDiffAt_christoffel hg hdet a i k) j)).add ?_
  apply ContDiffAt.sum
  intro b _
  exact ((contDiffAt_christoffel hg hdet a i b).mul (contDiffAt_christoffel hg hdet b j k)).sub
    ((contDiffAt_christoffel hg hdet a j b).mul (contDiffAt_christoffel hg hdet b i k))

private lemma matrix_mul_inv_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hdet : A.det ≠ 0)
    (a b : Fin n) :
    ∑ c : Fin n, A a c * A⁻¹ c b = if a = b then 1 else 0 := by
  have h : (A * A⁻¹) a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
    rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)]
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma matrix_inv_mul_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hdet : A.det ≠ 0)
    (a b : Fin n) :
    ∑ c : Fin n, A⁻¹ a c * A c b = if a = b then 1 else 0 := by
  have h : (A⁻¹ * A) a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
    rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet)]
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma coordinateDerivative_matrix_inv {n : ℕ}
    {A : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) (hdet : (A x).det ≠ 0)
    (i a b : Fin n) :
    coordinateDerivative i (fun y => (A y)⁻¹ a b) x =
      - ∑ c : Fin n, ∑ d : Fin n,
          (A x)⁻¹ a c * coordinateDerivative i (fun y => A y c d) x * (A x)⁻¹ d b := by
  have hdet_ev : ∀ᶠ y in 𝓝 x, (A y).det ≠ 0 :=
    ((contDiffAt_det hA).continuousAt.eventually_ne hdet)
  have hprod : ∀ d : Fin n,
      (fun y => ∑ c : Fin n, (A y)⁻¹ a c * A y c d) =ᶠ[𝓝 x]
        fun _ => (if a = d then (1 : ℝ) else 0) := by
    intro d
    filter_upwards [hdet_ev] with y hy
    exact matrix_inv_mul_sum hy a d
  have hderiv : ∀ d : Fin n,
      ∑ c : Fin n,
        (coordinateDerivative i (fun y => (A y)⁻¹ a c) x * A x c d +
          (A x)⁻¹ a c * coordinateDerivative i (fun y => A y c d) x) = 0 := by
    intro d
    have h0 : coordinateDerivative i (fun y => ∑ c : Fin n, (A y)⁻¹ a c * A y c d) x = 0 := by
      rw [coordinateDerivative_congr_of_eventuallyEq (hprod d) i, coordinateDerivative_const]
    rw [coordinateDerivative_sum] at h0
    · rw [← h0]
      apply Finset.sum_congr rfl
      intro c _
      exact (coordinateDerivative_mul ((contDiffAt_matrix_inv hA hdet a c).differentiableAt (by simp))
        ((hA c d).differentiableAt (by simp)) i).symm
    · intro c _
      exact ((contDiffAt_matrix_inv hA hdet a c).differentiableAt (by simp)).mul
        ((hA c d).differentiableAt (by simp))
  have hsum : ∑ d : Fin n,
      (∑ c : Fin n,
        (coordinateDerivative i (fun y => (A y)⁻¹ a c) x * A x c d +
          (A x)⁻¹ a c * coordinateDerivative i (fun y => A y c d) x)) * (A x)⁻¹ d b = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    rw [hderiv d, zero_mul]
  have hsplit : ∑ d : Fin n,
      (∑ c : Fin n,
        (coordinateDerivative i (fun y => (A y)⁻¹ a c) x * A x c d +
          (A x)⁻¹ a c * coordinateDerivative i (fun y => A y c d) x)) * (A x)⁻¹ d b =
      coordinateDerivative i (fun y => (A y)⁻¹ a b) x +
      ∑ c : Fin n, ∑ d : Fin n,
        (A x)⁻¹ a c * coordinateDerivative i (fun y => A y c d) x * (A x)⁻¹ d b := by
    simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      calc ∑ c : Fin n, ∑ d : Fin n,
              coordinateDerivative i (fun y => (A y)⁻¹ a c) x * (A x c d * (A x)⁻¹ d b)
          = ∑ c : Fin n, coordinateDerivative i (fun y => (A y)⁻¹ a c) x *
              ∑ d : Fin n, A x c d * (A x)⁻¹ d b := by
                apply Finset.sum_congr rfl; intro c _; rw [Finset.mul_sum]
        _ = ∑ c : Fin n, coordinateDerivative i (fun y => (A y)⁻¹ a c) x *
              (if c = b then 1 else 0) := by
                apply Finset.sum_congr rfl; intro c _; rw [matrix_mul_inv_sum hdet]
        _ = coordinateDerivative i (fun y => (A y)⁻¹ a b) x := by simp
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
  linarith

/-! ### Section 2: Lowered curvature formula and symmetries -/

private noncomputable def christoffelLow {n : ℕ}
    (g : Model n → Matrix (Fin n) (Fin n) ℝ) (x : Model n) (b i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) *
    (coordinateDerivative i (fun y => g y j b) x +
      coordinateDerivative j (fun y => g y i b) x -
      coordinateDerivative b (fun y => g y i j) x)

private noncomputable def curvatureLow {n : ℕ}
    (g : Model n → Matrix (Fin n) (Fin n) ℝ) (x : Model n) (k l i j : Fin n) : ℝ :=
  ∑ a : Fin n, g x a k * curvature g x a i j l

private lemma sum_g_christoffel {n : ℕ} {g : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hsym : ∀ i j, g x j i = g x i j) (hdet : (g x).det ≠ 0) (k i j : Fin n) :
    ∑ a : Fin n, g x a k * christoffel g x a i j = christoffelLow g x k i j := by
  unfold christoffel christoffelLow
  calc ∑ a : Fin n, g x a k * ((1 / 2 : ℝ) * ∑ b : Fin n, (g x)⁻¹ a b *
          (coordinateDerivative i (fun y => g y j b) x +
            coordinateDerivative j (fun y => g y i b) x -
            coordinateDerivative b (fun y => g y i j) x))
      = (1 / 2 : ℝ) * ∑ b : Fin n, (∑ a : Fin n, g x k a * (g x)⁻¹ a b) *
          (coordinateDerivative i (fun y => g y j b) x +
            coordinateDerivative j (fun y => g y i b) x -
            coordinateDerivative b (fun y => g y i j) x) := by
          conv_lhs =>
            arg 2; ext a
            rw [← mul_assoc, mul_comm (g x a k) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          rw [hsym k a]; ring
    _ = (1 / 2 : ℝ) * ∑ b : Fin n, (if k = b then (1 : ℝ) else 0) *
          (coordinateDerivative i (fun y => g y j b) x +
            coordinateDerivative j (fun y => g y i b) x -
            coordinateDerivative b (fun y => g y i j) x) := by
          congr 1; apply Finset.sum_congr rfl; intro b _
          rw [matrix_mul_inv_sum hdet]
    _ = _ := by simp

private lemma metric_deriv_eq_christoffelLow_add {n : ℕ}
    {g : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hsym_ev : ∀ᶠ y in 𝓝 x, ∀ i j, g y j i = g y i j) (i k a : Fin n) :
    coordinateDerivative i (fun y => g y a k) x =
      christoffelLow g x k i a + christoffelLow g x a i k := by
  unfold christoffelLow
  have h1 : coordinateDerivative i (fun y => g y k a) x = coordinateDerivative i (fun y => g y a k) x :=
    coordinateDerivative_congr_of_eventuallyEq (by filter_upwards [hsym_ev] with y hy; exact hy a k) i
  have h2 : coordinateDerivative a (fun y => g y i k) x = coordinateDerivative a (fun y => g y k i) x :=
    coordinateDerivative_congr_of_eventuallyEq (by filter_upwards [hsym_ev] with y hy; exact hy k i) a
  have h3 : coordinateDerivative k (fun y => g y i a) x = coordinateDerivative k (fun y => g y a i) x :=
    coordinateDerivative_congr_of_eventuallyEq (by filter_upwards [hsym_ev] with y hy; exact hy a i) k
  linarith

private lemma curvatureLow_formula {n : ℕ} {g : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsym_ev : ∀ᶠ y in 𝓝 x, ∀ i j, g y j i = g y i j)
    (hdet : (g x).det ≠ 0) (k l i j : Fin n) :
    curvatureLow g x k l i j =
      (1 / 2 : ℝ) *
        (coordinateDerivative i (coordinateDerivative l (fun y => g y j k)) x -
         coordinateDerivative i (coordinateDerivative k (fun y => g y j l)) x -
         coordinateDerivative j (coordinateDerivative l (fun y => g y i k)) x +
         coordinateDerivative j (coordinateDerivative k (fun y => g y i l)) x) +
      ∑ a : Fin n, ∑ b : Fin n, g x a b *
        (christoffel g x a j k * christoffel g x b i l -
         christoffel g x a i k * christoffel g x b j l) := by
  have hsym : ∀ a b, g x b a = g x a b := hsym_ev.self_of_nhds
  have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 := (contDiffAt_det hg).continuousAt.eventually_ne hdet
  have hlow_ev : ∀ p q : Fin n,
      (fun y => ∑ a : Fin n, g y a k * christoffel g y a p q) =ᶠ[𝓝 x]
        fun y => christoffelLow g y k p q := by
    intro p q
    filter_upwards [hsym_ev, hdet_ev] with y hy1 hy2
    exact sum_g_christoffel hy1 hy2 k p q
  have hdiff_term : ∀ r p q : Fin n,
      ∑ a : Fin n, g x a k * coordinateDerivative r (fun y => christoffel g y a p q) x =
        coordinateDerivative r (fun y => christoffelLow g y k p q) x -
        ∑ a : Fin n, coordinateDerivative r (fun y => g y a k) x * christoffel g x a p q := by
    intro r p q
    have h0 := coordinateDerivative_congr_of_eventuallyEq (hlow_ev p q) r
    rw [coordinateDerivative_sum] at h0
    · have h1 : ∑ a : Fin n, coordinateDerivative r (fun y => g y a k * christoffel g y a p q) x =
          ∑ a : Fin n, coordinateDerivative r (fun y => g y a k) x * christoffel g x a p q +
          ∑ a : Fin n, g x a k * coordinateDerivative r (fun y => christoffel g y a p q) x := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _
        exact coordinateDerivative_mul ((hg a k).differentiableAt (by simp))
          ((contDiffAt_christoffel hg hdet a p q).differentiableAt (by simp)) r
      linarith
    · intro a _
      exact ((hg a k).differentiableAt (by simp)).mul
        ((contDiffAt_christoffel hg hdet a p q).differentiableAt (by simp))
  have hR1 : curvatureLow g x k l i j =
      coordinateDerivative i (fun y => christoffelLow g y k j l) x -
      coordinateDerivative j (fun y => christoffelLow g y k i l) x -
      ∑ a : Fin n, christoffelLow g x a i k * christoffel g x a j l +
      ∑ a : Fin n, christoffelLow g x a j k * christoffel g x a i l := by
    unfold curvatureLow curvature
    simp_rw [mul_add, mul_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hdiff_term i j l, hdiff_term j i l]
    have hq : ∑ a : Fin n, g x a k * ∑ b : Fin n,
        (christoffel g x a i b * christoffel g x b j l -
         christoffel g x a j b * christoffel g x b i l) =
        ∑ b : Fin n, christoffelLow g x k i b * christoffel g x b j l -
        ∑ b : Fin n, christoffelLow g x k j b * christoffel g x b i l := by
      simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      congr 1 <;>
      · apply Finset.sum_congr rfl; intro b _
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, sum_g_christoffel hsym hdet]
    rw [hq]
    have hs1 : ∑ a : Fin n, coordinateDerivative i (fun y => g y a k) x * christoffel g x a j l =
        ∑ a : Fin n, christoffelLow g x k i a * christoffel g x a j l +
        ∑ a : Fin n, christoffelLow g x a i k * christoffel g x a j l := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [metric_deriv_eq_christoffelLow_add hsym_ev i k a]; ring
    have hs2 : ∑ a : Fin n, coordinateDerivative j (fun y => g y a k) x * christoffel g x a i l =
        ∑ a : Fin n, christoffelLow g x k j a * christoffel g x a i l +
        ∑ a : Fin n, christoffelLow g x a j k * christoffel g x a i l := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [metric_deriv_eq_christoffelLow_add hsym_ev j k a]; ring
    rw [hs1, hs2]
    ring
  rw [hR1]
  have hd_cl : ∀ r p q : Fin n,
      coordinateDerivative r (fun y => christoffelLow g y k p q) x =
        (1 / 2 : ℝ) *
          (coordinateDerivative r (coordinateDerivative p (fun y => g y q k)) x +
           coordinateDerivative r (coordinateDerivative q (fun y => g y p k)) x -
           coordinateDerivative r (coordinateDerivative k (fun y => g y p q)) x) := by
    intro r p q
    unfold christoffelLow
    have h1 : DifferentiableAt ℝ (fun y => coordinateDerivative p (fun y => g y q k) y) x :=
      (contDiffAt_coordinateDerivative (hg q k) p).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun y => coordinateDerivative q (fun y => g y p k) y) x :=
      (contDiffAt_coordinateDerivative (hg p k) q).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ (fun y => coordinateDerivative k (fun y => g y p q) y) x :=
      (contDiffAt_coordinateDerivative (hg p q) k).differentiableAt (by simp)
    have h12 : DifferentiableAt ℝ (fun y =>
        coordinateDerivative p (fun y => g y q k) y + coordinateDerivative q (fun y => g y p k) y) x :=
      h1.add h2
    have h123 : DifferentiableAt ℝ (fun y =>
        coordinateDerivative p (fun y => g y q k) y + coordinateDerivative q (fun y => g y p k) y -
          coordinateDerivative k (fun y => g y p q) y) x :=
      h12.sub h3
    rw [coordinateDerivative_const_mul (1 / 2 : ℝ) h123 r,
        coordinateDerivative_sub h12 h3 r,
        coordinateDerivative_add h1 h2 r]
  rw [hd_cl i j l, hd_cl j i l]
  have hcomm : coordinateDerivative i (coordinateDerivative j (fun y => g y l k)) x =
      coordinateDerivative j (coordinateDerivative i (fun y => g y l k)) x :=
    coordinateDerivative_comm ((hg l k).of_le two_le_infty) i j
  have hquad :
      - ∑ a : Fin n, christoffelLow g x a i k * christoffel g x a j l +
        ∑ a : Fin n, christoffelLow g x a j k * christoffel g x a i l =
      ∑ a : Fin n, ∑ b : Fin n, g x a b *
        (christoffel g x a j k * christoffel g x b i l -
         christoffel g x a i k * christoffel g x b j l) := by
    have hsub : ∀ p q : Fin n,
        ∑ b : Fin n, christoffelLow g x b p k * christoffel g x b q l =
          ∑ a : Fin n, ∑ b : Fin n, g x a b * (christoffel g x a p k * christoffel g x b q l) := by
      intro p q
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, sum_g_christoffel hsym hdet]
    rw [hsub i j, hsub j i, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    ring
  linarith

private lemma curvatureLow_antisymm_right {n : ℕ}
    {g : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n} (k l i j : Fin n) :
    curvatureLow g x k l j i = - curvatureLow g x k l i j := by
  unfold curvatureLow curvature
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hsum : ∑ b : Fin n,
      (christoffel g x a j b * christoffel g x b i l -
       christoffel g x a i b * christoffel g x b j l) =
      - ∑ b : Fin n,
      (christoffel g x a i b * christoffel g x b j l -
       christoffel g x a j b * christoffel g x b i l) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b _; ring
  rw [hsum]; ring

private lemma curvatureLow_antisymm_left {n : ℕ}
    {g : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsym_ev : ∀ᶠ y in 𝓝 x, ∀ i j, g y j i = g y i j)
    (hdet : (g x).det ≠ 0) (k l i j : Fin n) :
    curvatureLow g x l k i j = - curvatureLow g x k l i j := by
  rw [curvatureLow_formula hg hsym_ev hdet l k i j,
      curvatureLow_formula hg hsym_ev hdet k l i j]
  have hsym : ∀ a b, g x b a = g x a b := hsym_ev.self_of_nhds
  have hch_sym : ∀ a p q, christoffel g x a q p = christoffel g x a p q := by
    intro a p q
    unfold christoffel
    congr 1; apply Finset.sum_congr rfl; intro b _
    congr 1
    have hc := coordinateDerivative_congr_of_eventuallyEq
      (by filter_upwards [hsym_ev] with y hy; exact hy p q) b
    rw [hc]; ring
  have h1 : coordinateDerivative i (coordinateDerivative k (fun y => g y j l)) x =
      coordinateDerivative i (coordinateDerivative k (fun y => g y j l)) x := rfl
  have hq : ∑ a : Fin n, ∑ b : Fin n, g x a b *
        (christoffel g x a j l * christoffel g x b i k -
         christoffel g x a i l * christoffel g x b j k) =
      - ∑ a : Fin n, ∑ b : Fin n, g x a b *
        (christoffel g x a j k * christoffel g x b i l -
         christoffel g x a i k * christoffel g x b j l) := by
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [hsym a b]; ring
  linarith

/-! ### Section 3: Coordinate pullback tensoriality -/

private lemma pullback_inv_eq {n : ℕ} {g₁ g₂ J : Matrix (Fin n) (Fin n) ℝ}
    (hdet2 : g₂.det ≠ 0) (hdetJ : J.det ≠ 0)
    (hpull : ∀ i j, g₁ i j = ∑ p : Fin n, ∑ q : Fin n, J p i * J q j * g₂ p q) :
    g₁.det ≠ 0 ∧ ∀ a b, g₁⁻¹ a b = ∑ r : Fin n, ∑ s : Fin n, J⁻¹ a r * J⁻¹ b s * g₂⁻¹ r s := by
  have hmat : g₁ = Jᵀ * g₂ * J := by
    ext i j
    rw [hpull i j, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    ring
  have hdet1 : g₁.det ≠ 0 := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hdetJ hdet2) hdetJ
  refine ⟨hdet1, fun a b => ?_⟩
  have hinv : g₁⁻¹ = J⁻¹ * g₂⁻¹ * (Jᵀ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hmat]
    calc Jᵀ * g₂ * J * (J⁻¹ * g₂⁻¹ * (Jᵀ)⁻¹)
        = Jᵀ * g₂ * (J * J⁻¹) * g₂⁻¹ * (Jᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Jᵀ * (g₂ * g₂⁻¹) * (Jᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.2 hdetJ), Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Jᵀ * (Jᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv g₂ (isUnit_iff_ne_zero.2 hdet2), Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Jᵀ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hdetJ)
  rw [hinv, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  ring

private lemma pullback_christoffel {n : ℕ}
    {g₁ g₂ : Model n → Matrix (Fin n) (Fin n) ℝ} {ψ : Model n → Model n} {u : Model n}
    (hg₂ : ∀ i j, ContDiffAt ℝ 1 (fun y => g₂ y i j) (ψ u))
    (hψ : ContDiffAt ℝ 2 ψ u)
    (hsym₂ : ∀ p q, g₂ (ψ u) q p = g₂ (ψ u) p q)
    (hdet₂ : (g₂ (ψ u)).det ≠ 0)
    (hdetJ : (jacMat ψ u).det ≠ 0)
    (hpull : ∀ᶠ z in 𝓝 u, ∀ i j, g₁ z i j =
      ∑ p : Fin n, ∑ q : Fin n, jacMat ψ z p i * jacMat ψ z q j * g₂ (ψ z) p q)
    (a i j : Fin n) :
    christoffel g₁ u a i j =
      (∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (jacMat ψ u)⁻¹ a b * jacMat ψ u p i * jacMat ψ u q j * christoffel g₂ (ψ u) b p q) +
      ∑ b : Fin n, (jacMat ψ u)⁻¹ a b * coordinateDerivative i (fun z => jacMat ψ z b j) u := by
  have hpull_u := hpull.self_of_nhds
  obtain ⟨_, hinv₁⟩ := pullback_inv_eq hdet₂ hdetJ hpull_u
  have hd_g₁ : ∀ k r s : Fin n,
      coordinateDerivative k (fun z => g₁ z r s) u =
        (∑ p : Fin n, ∑ q : Fin n,
          coordinateDerivative k (fun z => jacMat ψ z p r) u * jacMat ψ u q s * g₂ (ψ u) p q) +
        (∑ p : Fin n, ∑ q : Fin n,
          jacMat ψ u p r * coordinateDerivative k (fun z => jacMat ψ z q s) u * g₂ (ψ u) p q) +
        ∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
          jacMat ψ u p r * jacMat ψ u q s * jacMat ψ u t k *
            coordinateDerivative t (fun w => g₂ w p q) (ψ u) := by
    intro k r s
    rw [coordinateDerivative_congr_of_eventuallyEq
      (by filter_upwards [hpull] with z hz; exact hz r s) k]
    have hd_j : ∀ p q, DifferentiableAt ℝ (fun z => jacMat ψ z p q) u :=
      fun p q => differentiableAt_jacMat hψ p q
    have hd_g2ψ : ∀ p q, DifferentiableAt ℝ (fun z => g₂ (ψ z) p q) u :=
      fun p q => ((hg₂ p q).differentiableAt (by simp)).comp u (hψ.differentiableAt (by simp))
    rw [coordinateDerivative_sum]
    · trans ∑ p : Fin n, ∑ q : Fin n,
          (coordinateDerivative k (fun z => jacMat ψ z p r) u * jacMat ψ u q s * g₂ (ψ u) p q +
           jacMat ψ u p r * coordinateDerivative k (fun z => jacMat ψ z q s) u * g₂ (ψ u) p q +
           jacMat ψ u p r * jacMat ψ u q s *
             ∑ t : Fin n, jacMat ψ u t k * coordinateDerivative t (fun w => g₂ w p q) (ψ u))
      · apply Finset.sum_congr rfl; intro p _
        rw [coordinateDerivative_sum]
        · apply Finset.sum_congr rfl; intro q _
          have hjj : DifferentiableAt ℝ (fun z => jacMat ψ z p r * jacMat ψ z q s) u :=
            (hd_j p r).mul (hd_j q s)
          rw [coordinateDerivative_mul hjj (hd_g2ψ p q) k,
              coordinateDerivative_mul (hd_j p r) (hd_j q s) k,
              coordinateDerivative_comp ((hg₂ p q).differentiableAt (by simp))
                (hψ.differentiableAt (by simp)) k]
          ring
        · intro q _; exact ((hd_j p r).mul (hd_j q s)).mul (hd_g2ψ p q)
      · simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        apply Finset.sum_congr rfl; intro t _; ring
    · intro p _
      exact DifferentiableAt.fun_sum fun q _ => ((hd_j p r).mul (hd_j q s)).mul (hd_g2ψ p q)
  have hcomb : ∀ b : Fin n,
      coordinateDerivative i (fun z => g₁ z j b) u +
      coordinateDerivative j (fun z => g₁ z i b) u -
      coordinateDerivative b (fun z => g₁ z i j) u =
        2 * (∑ p : Fin n, ∑ q : Fin n,
          coordinateDerivative i (fun z => jacMat ψ z p j) u * jacMat ψ u q b * g₂ (ψ u) p q) +
        ∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
          jacMat ψ u p i * jacMat ψ u q j * jacMat ψ u t b *
            (coordinateDerivative p (fun w => g₂ w q t) (ψ u) +
             coordinateDerivative q (fun w => g₂ w p t) (ψ u) -
             coordinateDerivative t (fun w => g₂ w p q) (ψ u)) := by
    intro b
    rw [hd_g₁ i j b, hd_g₁ j i b, hd_g₁ b i j]
    have h1 : ∑ p : Fin n, ∑ q : Fin n,
        coordinateDerivative j (fun z => jacMat ψ z p i) u * jacMat ψ u q b * g₂ (ψ u) p q =
        ∑ p : Fin n, ∑ q : Fin n,
        coordinateDerivative i (fun z => jacMat ψ z p j) u * jacMat ψ u q b * g₂ (ψ u) p q := by
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [jacMat_deriv_symm hψ p j i]
    have h2 : ∑ p : Fin n, ∑ q : Fin n,
        jacMat ψ u p j * coordinateDerivative i (fun z => jacMat ψ z q b) u * g₂ (ψ u) p q =
        ∑ p : Fin n, ∑ q : Fin n,
        coordinateDerivative b (fun z => jacMat ψ z p i) u * jacMat ψ u q j * g₂ (ψ u) p q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [hsym₂ q p, jacMat_deriv_symm hψ p i b]; ring
    have h3 : ∑ p : Fin n, ∑ q : Fin n,
        jacMat ψ u p i * coordinateDerivative j (fun z => jacMat ψ z q b) u * g₂ (ψ u) p q =
        ∑ p : Fin n, ∑ q : Fin n,
        jacMat ψ u p i * coordinateDerivative b (fun z => jacMat ψ z q j) u * g₂ (ψ u) p q := by
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [jacMat_deriv_symm hψ q j b]
    have hg_term1 : ∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
        jacMat ψ u p j * jacMat ψ u q b * jacMat ψ u t i *
          coordinateDerivative t (fun w => g₂ w p q) (ψ u) =
        ∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
        jacMat ψ u p i * jacMat ψ u q j * jacMat ψ u t b *
          coordinateDerivative p (fun w => g₂ w q t) (ψ u) := by
      calc ∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
            jacMat ψ u p j * jacMat ψ u q b * jacMat ψ u t i *
              coordinateDerivative t (fun w => g₂ w p q) (ψ u)
          = ∑ t : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            jacMat ψ u t i * jacMat ψ u p j * jacMat ψ u q b *
              coordinateDerivative t (fun w => g₂ w p q) (ψ u) := by
              conv_lhs =>
                arg 2; ext p; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro t _
              apply Finset.sum_congr rfl; intro p _
              apply Finset.sum_congr rfl; intro q _; ring
        _ = _ := rfl
    have hg_term2 : ∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
        jacMat ψ u p i * jacMat ψ u q b * jacMat ψ u t j *
          coordinateDerivative t (fun w => g₂ w p q) (ψ u) =
        ∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
        jacMat ψ u p i * jacMat ψ u q j * jacMat ψ u t b *
          coordinateDerivative q (fun w => g₂ w p t) (ψ u) := by
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro t _; ring
    rw [h1, h2, h3, hg_term1, hg_term2]
    have hmerge :
        (∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
          jacMat ψ u p i * jacMat ψ u q j * jacMat ψ u t b *
            coordinateDerivative p (fun w => g₂ w q t) (ψ u)) +
        (∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
          jacMat ψ u p i * jacMat ψ u q j * jacMat ψ u t b *
            coordinateDerivative q (fun w => g₂ w p t) (ψ u)) -
        (∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
          jacMat ψ u p i * jacMat ψ u q j * jacMat ψ u t b *
            coordinateDerivative t (fun w => g₂ w p q) (ψ u)) =
        ∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n,
          jacMat ψ u p i * jacMat ψ u q j * jacMat ψ u t b *
            (coordinateDerivative p (fun w => g₂ w q t) (ψ u) +
             coordinateDerivative q (fun w => g₂ w p t) (ψ u) -
             coordinateDerivative t (fun w => g₂ w p q) (ψ u)) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro t _; ring
    linarith
  -- Contract with (1/2) * (g₁ u)⁻¹ a b
  unfold christoffel
  simp_rw [hcomb, hinv₁, mul_add, Finset.sum_add_distrib]
  rw [mul_add, add_comm]
  congr 1
  · -- First term: tensorial Christoffel part
    trans ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ t : Fin n, ∑ s : Fin n,
        (∑ b : Fin n, jacMat ψ u t b * (jacMat ψ u)⁻¹ b s) *
        ((1 / 2 : ℝ) * (jacMat ψ u)⁻¹ a r * jacMat ψ u p i * jacMat ψ u q j *
          (g₂ (ψ u))⁻¹ r s *
          (coordinateDerivative p (fun w => g₂ w q t) (ψ u) +
           coordinateDerivative q (fun w => g₂ w p t) (ψ u) -
           coordinateDerivative t (fun w => g₂ w p q) (ψ u)))
    · simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro b _; ring
    · apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      have hkr : ∀ s : Fin n,
          ∑ b : Fin n, jacMat ψ u t b * (jacMat ψ u)⁻¹ b s = if t = s then 1 else 0 :=
        fun s => matrix_mul_inv_sum hdetJ t s
      simp_rw [hkr]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
  · -- Second term: inhomogeneous derivative-of-Jacobian part
    trans ∑ r : Fin n, ∑ p : Fin n,
        (∑ q : Fin n, (∑ s : Fin n, (∑ b : Fin n, jacMat ψ u q b * (jacMat ψ u)⁻¹ b s) *
          (g₂ (ψ u))⁻¹ r s) * g₂ (ψ u) p q) *
        ((jacMat ψ u)⁻¹ a r * coordinateDerivative i (fun z => jacMat ψ z p j) u)
    · simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro b _; ring
    · have hinner : ∀ r p : Fin n,
          ∑ q : Fin n, (∑ s : Fin n, (∑ b : Fin n, jacMat ψ u q b * (jacMat ψ u)⁻¹ b s) *
            (g₂ (ψ u))⁻¹ r s) * g₂ (ψ u) p q = if r = p then 1 else 0 := by
        intro r p
        calc ∑ q : Fin n, (∑ s : Fin n, (∑ b : Fin n, jacMat ψ u q b * (jacMat ψ u)⁻¹ b s) *
                (g₂ (ψ u))⁻¹ r s) * g₂ (ψ u) p q
            = ∑ q : Fin n, (g₂ (ψ u))⁻¹ r q * g₂ (ψ u) q p := by
                apply Finset.sum_congr rfl; intro q _
                have hkr : ∀ s, ∑ b : Fin n, jacMat ψ u q b * (jacMat ψ u)⁻¹ b s =
                    if q = s then 1 else 0 := fun s => matrix_mul_inv_sum hdetJ q s
                simp_rw [hkr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
                rw [hsym₂ q p]
          _ = if r = p then 1 else 0 := matrix_inv_mul_sum hdet₂ r p
      simp_rw [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma pullback_curvature {n : ℕ}
    {g₁ g₂ : Model n → Matrix (Fin n) (Fin n) ℝ} {ψ : Model n → Model n} {u : Model n}
    (_hg₁ : ∀ i j, ContDiffAt ℝ ∞ (fun y => g₁ y i j) u)
    (hg₂ : ∀ i j, ContDiffAt ℝ ∞ (fun y => g₂ y i j) (ψ u))
    (hψ : ContDiffAt ℝ ∞ ψ u)
    (hsym₂_ev : ∀ᶠ w in 𝓝 (ψ u), ∀ p q, g₂ w q p = g₂ w p q)
    (hdet₂ : (g₂ (ψ u)).det ≠ 0)
    (hdetJ : (jacMat ψ u).det ≠ 0)
    (hpull : ∀ᶠ z in 𝓝 u, ∀ i j, g₁ z i j =
      ∑ p : Fin n, ∑ q : Fin n, jacMat ψ z p i * jacMat ψ z q j * g₂ (ψ z) p q)
    (a i j k : Fin n) :
    curvature g₁ u a i j k =
      ∑ b : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (jacMat ψ u)⁻¹ a b * jacMat ψ u r i * jacMat ψ u p j * jacMat ψ u q k *
          curvature g₂ (ψ u) b r p q := by
  let J := fun z => jacMat ψ z
  let K := fun z => (jacMat ψ z)⁻¹
  let A : Model n → Fin n → Fin n → Fin n → ℝ := fun z a' j' k' =>
    ∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      K z a' b * J z p j' * J z q k' * christoffel g₂ (ψ z) b p q
  let B : Model n → Fin n → Fin n → Fin n → ℝ := fun z a' j' k' =>
    ∑ b : Fin n, K z a' b * coordinateDerivative j' (fun w => J w b k') z
  have hJ_cd : ∀ p q, ContDiffAt ℝ ∞ (fun z => J z p q) u := fun p q => contDiffAt_jacMat hψ p q
  have hK_cd : ∀ p q, ContDiffAt ℝ ∞ (fun z => K z p q) u :=
    fun p q => contDiffAt_matrix_inv hJ_cd hdetJ p q
  have hψ_cont : ContinuousAt ψ u := hψ.continuousAt
  have hdet₂_ev : ∀ᶠ z in 𝓝 u, (g₂ (ψ z)).det ≠ 0 :=
    hψ_cont.eventually ((contDiffAt_det hg₂).continuousAt.eventually_ne hdet₂)
  have hdetJ_ev : ∀ᶠ z in 𝓝 u, (J z).det ≠ 0 :=
    (contDiffAt_det hJ_cd).continuousAt.eventually_ne hdetJ
  have hsym₂_u : ∀ᶠ z in 𝓝 u, ∀ p q, g₂ (ψ z) q p = g₂ (ψ z) p q := hψ_cont.eventually hsym₂_ev
  have hg₂_ev : ∀ᶠ z in 𝓝 u, ∀ p q, ContDiffAt ℝ 1 (fun y => g₂ y p q) (ψ z) := by
    have h1 : ∀ p q, ∀ᶠ w in 𝓝 (ψ u), ContDiffAt ℝ 1 (fun y => g₂ y p q) w :=
      fun p q => ((hg₂ p q).of_le (by simp)).eventually (by simp)
    have h2 : ∀ᶠ w in 𝓝 (ψ u), ∀ p q, ContDiffAt ℝ 1 (fun y => g₂ y p q) w := by
      rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q; exact h1 p q
    exact hψ_cont.eventually h2
  have hψ_ev : ∀ᶠ z in 𝓝 u, ContDiffAt ℝ 2 ψ z := (hψ.of_le two_le_infty).eventually (by simp)
  have hpull_ev : ∀ᶠ z in 𝓝 u, ∀ᶠ w in 𝓝 z, ∀ p q, g₁ w p q =
      ∑ r : Fin n, ∑ s : Fin n, J w r p * J w s q * g₂ (ψ w) r s :=
    eventually_eventually_nhds.2 hpull
  have hch_ev : ∀ a' j' k',
      (fun z => christoffel g₁ z a' j' k') =ᶠ[𝓝 u] fun z => A z a' j' k' + B z a' j' k' := by
    intro a' j' k'
    filter_upwards [hg₂_ev, hψ_ev, hsym₂_u, hdet₂_ev, hdetJ_ev, hpull_ev] with
      z hz2 hzψ hzsym hzd2 hzdJ hzpull
    exact pullback_christoffel hz2 hzψ hzsym hzd2 hzdJ hzpull a' j' k'
  have hch_u : ∀ a' j' k', christoffel g₁ u a' j' k' = A u a' j' k' + B u a' j' k' :=
    fun a' j' k' => (hch_ev a' j' k').self_of_nhds
  -- Derivative of K in terms of B
  have hdK : ∀ r a' b,
      coordinateDerivative r (fun z => K z a' b) u = - ∑ d : Fin n, B u a' r d * K u d b := by
    intro r a' b
    rw [coordinateDerivative_matrix_inv hJ_cd hdetJ r a' b]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    simp only [B, Finset.sum_mul]
    rfl
  -- Contraction J * B = dJ
  have hJB : ∀ r q k', ∑ d : Fin n, J u q d * B u d r k' = coordinateDerivative r (fun z => J z q k') u := by
    intro r q k'
    simp only [B, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ b : Fin n, ∑ d : Fin n, J u q d * (K u d b * coordinateDerivative r (fun z => J z b k') u)
        = ∑ b : Fin n, (∑ d : Fin n, J u q d * K u d b) *
            coordinateDerivative r (fun z => J z b k') u := by
              apply Finset.sum_congr rfl; intro b _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d _; ring
      _ = ∑ b : Fin n, (if q = b then (1 : ℝ) else 0) *
            coordinateDerivative r (fun z => J z b k') u := by
              apply Finset.sum_congr rfl; intro b _; rw [matrix_mul_inv_sum hdetJ]
      _ = coordinateDerivative r (fun z => J z q k') u := by simp
  -- Differentiate B
  have hB_cd : ∀ a' j' k', ContDiffAt ℝ ∞ (fun z => B z a' j' k') u := by
    intro a' j' k'
    apply ContDiffAt.sum; intro b _
    exact (hK_cd a' b).mul (contDiffAt_coordinateDerivative (hJ_cd b k') j')
  have hA_cd : ∀ a' j' k', ContDiffAt ℝ ∞ (fun z => A z a' j' k') u := by
    intro a' j' k'
    apply ContDiffAt.sum; intro b _
    apply ContDiffAt.sum; intro p _
    apply ContDiffAt.sum; intro q _
    exact (((hK_cd a' b).mul (hJ_cd p j')).mul (hJ_cd q k')).mul
      ((contDiffAt_christoffel hg₂ hdet₂ b p q).comp u hψ)
  have hdB : ∀ r j' k',
      coordinateDerivative r (fun z => B z a j' k') u =
        - ∑ d : Fin n, B u a r d * B u d j' k' +
        ∑ b : Fin n, K u a b * coordinateDerivative r (coordinateDerivative j' (fun z => J z b k')) u := by
    intro r j' k'
    change coordinateDerivative r
      (fun z => ∑ b : Fin n, K z a b * coordinateDerivative j' (fun w => J w b k') z) u = _
    rw [coordinateDerivative_sum]
    · trans ∑ b : Fin n,
          ((- ∑ d : Fin n, B u a r d * K u d b) * coordinateDerivative j' (fun z => J z b k') u +
           K u a b * coordinateDerivative r (coordinateDerivative j' (fun z => J z b k')) u)
      · apply Finset.sum_congr rfl; intro b _
        rw [coordinateDerivative_mul ((hK_cd a b).differentiableAt (by simp))
          ((contDiffAt_coordinateDerivative (hJ_cd b k') j').differentiableAt (by simp)) r, hdK]
      · rw [Finset.sum_add_distrib]
        congr 1
        simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1; apply Finset.sum_congr rfl; intro d _
        change ∑ b : Fin n, B u a r d * K u d b * coordinateDerivative j' (fun z => J z b k') u =
          B u a r d * ∑ b : Fin n, K u d b * coordinateDerivative j' (fun w => J w b k') u
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    · intro b _
      exact ((hK_cd a b).differentiableAt (by simp)).mul
        ((contDiffAt_coordinateDerivative (hJ_cd b k') j').differentiableAt (by simp))
  -- Differentiate A
  have hdA : ∀ r j' k',
      coordinateDerivative r (fun z => A z a j' k') u =
        - ∑ d : Fin n, B u a r d * A u d j' k' +
        (∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          K u a b * coordinateDerivative r (fun z => J z p j') u * J u q k' * christoffel g₂ (ψ u) b p q) +
        (∑ d : Fin n, A u a j' d * B u d r k') +
        (∑ b : Fin n, ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          K u a b * J u s r * J u p j' * J u q k' *
            coordinateDerivative s (fun w => christoffel g₂ w b p q) (ψ u)) := by
    intro r j' k'
    have hd_c2 : ∀ b p q, DifferentiableAt ℝ (fun z => christoffel g₂ (ψ z) b p q) u :=
      fun b p q => ((contDiffAt_christoffel hg₂ hdet₂ b p q).differentiableAt (by simp)).comp u
        (hψ.differentiableAt (by simp))
    unfold A
    rw [coordinateDerivative_sum]
    · trans ∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          ((- ∑ d : Fin n, B u a r d * K u d b) * J u p j' * J u q k' * christoffel g₂ (ψ u) b p q +
           K u a b * coordinateDerivative r (fun z => J z p j') u * J u q k' * christoffel g₂ (ψ u) b p q +
           K u a b * J u p j' * coordinateDerivative r (fun z => J z q k') u * christoffel g₂ (ψ u) b p q +
           K u a b * J u p j' * J u q k' *
             ∑ s : Fin n, J u s r * coordinateDerivative s (fun w => christoffel g₂ w b p q) (ψ u))
      · apply Finset.sum_congr rfl; intro b _
        rw [coordinateDerivative_sum]
        · apply Finset.sum_congr rfl; intro p _
          rw [coordinateDerivative_sum]
          · apply Finset.sum_congr rfl; intro q _
            have h1 := (hK_cd a b).differentiableAt (by simp)
            have h2 := (hJ_cd p j').differentiableAt (by simp)
            have h3 := (hJ_cd q k').differentiableAt (by simp)
            have h4 := hd_c2 b p q
            have h12 : DifferentiableAt ℝ (fun z => K z a b * J z p j') u := h1.mul h2
            have h123 : DifferentiableAt ℝ (fun z => K z a b * J z p j' * J z q k') u := h12.mul h3
            rw [coordinateDerivative_mul h123 h4 r,
                coordinateDerivative_mul h12 h3 r,
                coordinateDerivative_mul h1 h2 r,
                hdK r a b,
                coordinateDerivative_comp ((contDiffAt_christoffel hg₂ hdet₂ b p q).differentiableAt (by simp))
                  (hψ.differentiableAt (by simp)) r]
            ring
          · intro q _
            exact (((hK_cd a b).differentiableAt (by simp)).mul ((hJ_cd p j').differentiableAt (by simp))).mul
              ((hJ_cd q k').differentiableAt (by simp)) |>.mul (hd_c2 b p q)
        · intro p _
          exact DifferentiableAt.fun_sum fun q _ =>
            ((((hK_cd a b).differentiableAt (by simp)).mul ((hJ_cd p j').differentiableAt (by simp))).mul
              ((hJ_cd q k').differentiableAt (by simp))).mul (hd_c2 b p q)
      · simp_rw [Finset.sum_add_distrib]
        congr 1
        · congr 1
          · congr 1
            · -- Term 1: - ∑ d, B u a r d * A u d j' k'
              symm
              calc - ∑ d : Fin n, B u a r d *
                    (∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
                      K u d b * J u p j' * J u q k' * christoffel g₂ (ψ u) b p q)
                  = - ∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ d : Fin n,
                      B u a r d * K u d b * J u p j' * J u q k' * christoffel g₂ (ψ u) b p q := by
                      congr 1
                      simp_rw [Finset.mul_sum]
                      rw [Finset.sum_comm]
                      apply Finset.sum_congr rfl; intro b _
                      rw [Finset.sum_comm]
                      apply Finset.sum_congr rfl; intro p _
                      rw [Finset.sum_comm]
                      apply Finset.sum_congr rfl; intro q _
                      apply Finset.sum_congr rfl; intro d _; ring
                _ = _ := by
                      simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          · -- Term 3: ∑ d, A u a j' d * B u d r k'
            calc ∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
                  K u a b * J u p j' * coordinateDerivative r (fun z => J z q k') u *
                    christoffel g₂ (ψ u) b p q
                = ∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
                  K u a b * J u p j' * (∑ d : Fin n, J u q d * B u d r k') *
                    christoffel g₂ (ψ u) b p q := by
                    apply Finset.sum_congr rfl; intro b _
                    apply Finset.sum_congr rfl; intro p _
                    apply Finset.sum_congr rfl; intro q _
                    rw [hJB r q k']
              _ = ∑ d : Fin n, (∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
                    K u a b * J u p j' * J u q d * christoffel g₂ (ψ u) b p q) * B u d r k' := by
                    symm
                    simp_rw [Finset.sum_mul]
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro b _
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro p _
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro q _
                    simp_rw [Finset.mul_sum, Finset.sum_mul]
                    apply Finset.sum_congr rfl; intro d _; ring
        · -- Term 4: s-sum moved out
          apply Finset.sum_congr rfl; intro b _
          simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _; ring
    · intro b _
      exact DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
        ((((hK_cd a b).differentiableAt (by simp)).mul ((hJ_cd p j').differentiableAt (by simp))).mul
          ((hJ_cd q k').differentiableAt (by simp))).mul (hd_c2 b p q)
  -- Quadratic term A * A
  have hAA : ∀ r j' k',
      ∑ d : Fin n, A u a r d * A u d j' k' =
        ∑ b : Fin n, ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          K u a b * J u s r * J u p j' * J u q k' *
            ∑ c : Fin n, christoffel g₂ (ψ u) b s c * christoffel g₂ (ψ u) c p q := by
    intro r j' k'
    have hstep1 : ∑ d : Fin n, A u a r d * A u d j' k' =
        ∑ d : Fin n, ∑ b : Fin n, ∑ s : Fin n, ∑ c' : Fin n, ∑ c : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (K u a b * J u s r * J u c' d * christoffel g₂ (ψ u) b s c') *
          (K u d c * J u p j' * J u q k' * christoffel g₂ (ψ u) c p q) := by
      unfold A
      apply Finset.sum_congr rfl; intro d _
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hstep1]
    have hstep2 :
        ∑ d : Fin n, ∑ b : Fin n, ∑ s : Fin n, ∑ c' : Fin n, ∑ c : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (K u a b * J u s r * J u c' d * christoffel g₂ (ψ u) b s c') *
          (K u d c * J u p j' * J u q k' * christoffel g₂ (ψ u) c p q) =
        ∑ b : Fin n, ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ d : Fin n,
          (J u c' d * K u d c) *
          (K u a b * J u s r * J u p j' * J u q k' *
            christoffel g₂ (ψ u) b s c' * christoffel g₂ (ψ u) c p q) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      -- Current order: d, c', c, p, q -> move p, q out to front!
      conv_lhs =>
        arg 2; ext d; arg 2; ext c'; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext d; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      -- Current order: d, c', c, q -> move q out to front!
      conv_lhs =>
        arg 2; ext d; arg 2; ext c'; arg 2; ext c; rfl
      conv_lhs =>
        arg 2; ext d; arg 2; ext c'; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext d; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      -- Current order: d, c', c -> need c, c', d
      conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d _; ring
    rw [hstep2]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    have hkr : ∀ c', (∑ d : Fin n, J u c' d * K u d c *
        (K u a b * J u s r * J u p j' * J u q k' *
          christoffel g₂ (ψ u) b s c' * christoffel g₂ (ψ u) c p q)) =
        (if c' = c then (1 : ℝ) else 0) *
        (K u a b * J u s r * J u p j' * J u q k' *
          christoffel g₂ (ψ u) b s c' * christoffel g₂ (ψ u) c p q) := by
      intro c'
      rw [← Finset.sum_mul, matrix_mul_inv_sum hdetJ c' c]
    simp_rw [hkr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  -- Put everything together in curvature g₁ u a i j k
  unfold curvature
  rw [coordinateDerivative_congr_of_eventuallyEq (hch_ev a j k) i,
      coordinateDerivative_congr_of_eventuallyEq (hch_ev a i k) j,
      coordinateDerivative_add ((hA_cd a j k).differentiableAt (by simp))
        ((hB_cd a j k).differentiableAt (by simp)) i,
      coordinateDerivative_add ((hA_cd a i k).differentiableAt (by simp))
        ((hB_cd a i k).differentiableAt (by simp)) j,
      hdA i j k, hdA j i k, hdB i j k, hdB j i k]
  have hBcomm : ∑ b : Fin n, K u a b * coordinateDerivative i (coordinateDerivative j (fun z => J z b k)) u =
      ∑ b : Fin n, K u a b * coordinateDerivative j (coordinateDerivative i (fun z => J z b k)) u := by
    apply Finset.sum_congr rfl; intro b _
    rw [coordinateDerivative_comm ((hJ_cd b k).of_le two_le_infty) i j]
  have hA2sym :
      ∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * coordinateDerivative i (fun z => J z p j) u * J u q k * christoffel g₂ (ψ u) b p q =
      ∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * coordinateDerivative j (fun z => J z p i) u * J u q k * christoffel g₂ (ψ u) b p q := by
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    rw [jacMat_deriv_symm (hψ.of_le two_le_infty) p i j]
  have hquad_exp :
      ∑ d : Fin n, (christoffel g₁ u a i d * christoffel g₁ u d j k -
        christoffel g₁ u a j d * christoffel g₁ u d i k) =
      (∑ d : Fin n, A u a i d * A u d j k) - (∑ d : Fin n, A u a j d * A u d i k) +
      (∑ d : Fin n, A u a i d * B u d j k) - (∑ d : Fin n, A u a j d * B u d i k) +
      (∑ d : Fin n, B u a i d * A u d j k) - (∑ d : Fin n, B u a j d * A u d i k) +
      (∑ d : Fin n, B u a i d * B u d j k) - (∑ d : Fin n, B u a j d * B u d i k) := by
    simp_rw [hch_u]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _; ring
  rw [hquad_exp, hBcomm, hA2sym, hAA i j k, hAA j i k]
  -- Swap (s, p) in the j-i terms to match (r, p) in the i-j terms
  have hswap1 :
      ∑ b : Fin n, ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * J u s j * J u p i * J u q k *
          coordinateDerivative s (fun w => christoffel g₂ w b p q) (ψ u) =
      ∑ b : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * J u r i * J u p j * J u q k *
          coordinateDerivative p (fun w => christoffel g₂ w b r q) (ψ u) := by
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _; ring
  have hswap2 :
      ∑ b : Fin n, ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * J u s j * J u p i * J u q k *
          ∑ c : Fin n, christoffel g₂ (ψ u) b s c * christoffel g₂ (ψ u) c p q =
      ∑ b : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * J u r i * J u p j * J u q k *
          ∑ c : Fin n, christoffel g₂ (ψ u) b p c * christoffel g₂ (ψ u) c r q := by
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _; ring
  rw [hswap1, hswap2]
  have hfin :
      (∑ b : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * J u r i * J u p j * J u q k *
          coordinateDerivative r (fun w => christoffel g₂ w b p q) (ψ u)) -
      (∑ b : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * J u r i * J u p j * J u q k *
          coordinateDerivative p (fun w => christoffel g₂ w b r q) (ψ u)) +
      (∑ b : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * J u r i * J u p j * J u q k *
          ∑ c : Fin n, christoffel g₂ (ψ u) b r c * christoffel g₂ (ψ u) c p q) -
      (∑ b : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * J u r i * J u p j * J u q k *
          ∑ c : Fin n, christoffel g₂ (ψ u) b p c * christoffel g₂ (ψ u) c r q) =
      ∑ b : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        K u a b * J u r i * J u p j * J u q k *
          (coordinateDerivative r (fun w => christoffel g₂ w b p q) (ψ u) -
           coordinateDerivative p (fun w => christoffel g₂ w b r q) (ψ u) +
           ∑ c : Fin n, (christoffel g₂ (ψ u) b r c * christoffel g₂ (ψ u) c p q -
             christoffel g₂ (ψ u) b p c * christoffel g₂ (ψ u) c r q)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_sub_distrib]; ring
  linarith

private lemma pullback_curvatureLow {n : ℕ}
    {g₁ g₂ : Model n → Matrix (Fin n) (Fin n) ℝ} {ψ : Model n → Model n} {u : Model n}
    (hg₁ : ∀ i j, ContDiffAt ℝ ∞ (fun y => g₁ y i j) u)
    (hg₂ : ∀ i j, ContDiffAt ℝ ∞ (fun y => g₂ y i j) (ψ u))
    (hψ : ContDiffAt ℝ ∞ ψ u)
    (hsym₂_ev : ∀ᶠ w in 𝓝 (ψ u), ∀ p q, g₂ w q p = g₂ w p q)
    (hdet₂ : (g₂ (ψ u)).det ≠ 0)
    (hdetJ : (jacMat ψ u).det ≠ 0)
    (hpull : ∀ᶠ z in 𝓝 u, ∀ i j, g₁ z i j =
      ∑ p : Fin n, ∑ q : Fin n, jacMat ψ z p i * jacMat ψ z q j * g₂ (ψ z) p q)
    (l k i j : Fin n) :
    curvatureLow g₁ u l k i j =
      ∑ s : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        jacMat ψ u s l * jacMat ψ u r k * jacMat ψ u p i * jacMat ψ u q j *
          curvatureLow g₂ (ψ u) s r p q := by
  have hpull_u := hpull.self_of_nhds
  unfold curvatureLow
  simp_rw [hpull_u, pullback_curvature hg₁ hg₂ hψ hsym₂_ev hdet₂ hdetJ hpull]
  calc ∑ a : Fin n,
        (∑ b' : Fin n, ∑ s : Fin n, jacMat ψ u b' a * jacMat ψ u s l * g₂ (ψ u) b' s) *
        (∑ b : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
          (jacMat ψ u)⁻¹ a b * jacMat ψ u p i * jacMat ψ u q j * jacMat ψ u r k *
            curvature g₂ (ψ u) b p q r)
      = ∑ s : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
          (∑ a : Fin n, jacMat ψ u b' a * (jacMat ψ u)⁻¹ a b) *
          (jacMat ψ u s l * jacMat ψ u r k * jacMat ψ u p i * jacMat ψ u q j *
            g₂ (ψ u) b' s * curvature g₂ (ψ u) b p q r) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          -- Current order: a, b', s, b, p, q, r -> target: s, r, p, q, b, b', a
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          -- Current: a, b', b, p, q, r -> move r out!
          conv_lhs => arg 2; ext a; arg 2; ext b'; arg 2; ext b; arg 2; ext p; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; arg 2; ext b'; arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; arg 2; ext b'; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          -- Current: a, b', b, p, q -> move p out!
          conv_lhs => arg 2; ext a; arg 2; ext b'; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          -- Current: a, b', b, q -> move q out!
          conv_lhs => arg 2; ext a; arg 2; ext b'; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q _
          -- Current: a, b', b -> move b out!
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          -- Current: a, b' -> swap to b', a!
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b' _
          apply Finset.sum_congr rfl; intro a _; ring
    _ = ∑ s : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          jacMat ψ u s l * jacMat ψ u r k * jacMat ψ u p i * jacMat ψ u q j *
          ∑ b : Fin n, g₂ (ψ u) b s * curvature g₂ (ψ u) b p q r := by
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          have hkr : ∀ b', ∑ a : Fin n, jacMat ψ u b' a * (jacMat ψ u)⁻¹ a b = if b' = b then 1 else 0 :=
            fun b' => matrix_mul_inv_sum hdetJ b' b
          simp_rw [hkr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring

/-! ### Section 4: Exterior square and bivector congruence -/

private def wedge2 (M : Matrix (Fin 6) (Fin 6) ℝ) : Matrix BivectorIndex BivectorIndex ℝ :=
  fun p q => M p.val.1 q.val.1 * M p.val.2 q.val.2 - M p.val.1 q.val.2 * M p.val.2 q.val.1

private lemma sum_symm_pair_eq_two_mul_bivector (f : Fin 6 → Fin 6 → ℝ)
    (hsym : ∀ a b, f b a = f a b) (hdiag : ∀ a, f a a = 0) :
    ∑ a : Fin 6, ∑ b : Fin 6, f a b = 2 * ∑ p : BivectorIndex, f p.val.1 p.val.2 := by
  have hlt : ∑ p : BivectorIndex, f p.val.1 p.val.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2), f p.1 p.2 := by
    refine Finset.sum_nbij Subtype.val
      (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.2 < p.1), f p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2), f p.1 p.2 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩, Prod.swap_swap p⟩
    · intro p _; exact (hsym p.1 p.2).symm
  have heq0 : ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 = p.2), f p.1 p.2 = 0 := by
    apply Finset.sum_eq_zero; intro p hp
    have hpe : p.1 = p.2 := (Finset.mem_filter.1 hp).2
    rw [hpe, hdiag]
  have hprod : ∑ a : Fin 6, ∑ b : Fin 6, f a b = ∑ p : Fin 6 × Fin 6, f p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin 6 × Fin 6 => f p.1 p.2)).symm
  have hpart : (Finset.univ : Finset (Fin 6 × Fin 6)) =
      Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2) ∪
      (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 = p.2) ∪
       Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.2 < p.1)) := by
    ext ⟨a, b⟩
    simp [lt_trichotomy a b]
  have hd1 : Disjoint (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2))
      (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 = p.2) ∪
       Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp2 with h | h <;> omega
  have hd2 : Disjoint (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 = p.2))
      (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; omega
  have htot : ∑ p : Fin 6 × Fin 6, f p.1 p.2 =
      2 * ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2), f p.1 p.2 := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, heq0, hgt]; ring
  rw [hprod, htot, hlt]

private lemma sum_antisymm_pair_eq_bivector (c d : Fin 6 → ℝ) (f : Fin 6 → Fin 6 → ℝ)
    (hanti : ∀ a b, f b a = - f a b) :
    ∑ a : Fin 6, ∑ b : Fin 6, c a * d b * f a b =
      ∑ p : BivectorIndex, (c p.val.1 * d p.val.2 - c p.val.2 * d p.val.1) * f p.val.1 p.val.2 := by
  have hdiag : ∀ a, f a a = 0 := fun a => by linarith [hanti a a]
  have hdouble : 2 * ∑ a : Fin 6, ∑ b : Fin 6, c a * d b * f a b =
      ∑ a : Fin 6, ∑ b : Fin 6, (c a * d b - c b * d a) * f a b := by
    have hsw : ∑ a : Fin 6, ∑ b : Fin 6, c b * d a * f a b =
        - ∑ a : Fin 6, ∑ b : Fin 6, c a * d b * f a b := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro b _
      rw [hanti b a]; ring
    have hsplit : ∑ a : Fin 6, ∑ b : Fin 6, (c a * d b - c b * d a) * f a b =
        (∑ a : Fin 6, ∑ b : Fin 6, c a * d b * f a b) -
        (∑ a : Fin 6, ∑ b : Fin 6, c b * d a * f a b) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hsym := sum_symm_pair_eq_two_mul_bivector (fun a b => (c a * d b - c b * d a) * f a b)
    (fun a b => by rw [hanti a b]; ring) (fun a => by rw [hdiag a]; ring)
  linarith

private lemma wedge2_mul (M₁ M₂ : Matrix (Fin 6) (Fin 6) ℝ) :
    wedge2 (M₁ * M₂) = wedge2 M₁ * wedge2 M₂ := by
  ext p q
  rw [Matrix.mul_apply]
  unfold wedge2
  have hsym := sum_symm_pair_eq_two_mul_bivector
    (fun r₁ r₂ =>
      (M₁ p.val.1 r₁ * M₁ p.val.2 r₂ - M₁ p.val.1 r₂ * M₁ p.val.2 r₁) *
      (M₂ r₁ q.val.1 * M₂ r₂ q.val.2 - M₂ r₁ q.val.2 * M₂ r₂ q.val.1))
    (fun a b => by ring) (fun a => by ring)
  have hexp : ∑ r₁ : Fin 6, ∑ r₂ : Fin 6,
      (M₁ p.val.1 r₁ * M₁ p.val.2 r₂ - M₁ p.val.1 r₂ * M₁ p.val.2 r₁) *
      (M₂ r₁ q.val.1 * M₂ r₂ q.val.2 - M₂ r₁ q.val.2 * M₂ r₂ q.val.1) =
      2 * ((M₁ * M₂) p.val.1 q.val.1 * (M₁ * M₂) p.val.2 q.val.2 -
           (M₁ * M₂) p.val.1 q.val.2 * (M₁ * M₂) p.val.2 q.val.1) := by
    simp_rw [Matrix.mul_apply]
    have hprod : ∀ i₁ i₂ j₁ j₂ : Fin 6,
        (∑ r₁ : Fin 6, M₁ i₁ r₁ * M₂ r₁ j₁) * (∑ r₂ : Fin 6, M₁ i₂ r₂ * M₂ r₂ j₂) =
          ∑ r₁ : Fin 6, ∑ r₂ : Fin 6, M₁ i₁ r₁ * M₁ i₂ r₂ * M₂ r₁ j₁ * M₂ r₂ j₂ := by
      intro i₁ i₂ j₁ j₂
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r₂ _; ring
    rw [hprod, hprod]
    have h1 : ∑ r₁ : Fin 6, ∑ r₂ : Fin 6, M₁ p.val.1 r₂ * M₁ p.val.2 r₁ * M₂ r₂ q.val.1 * M₂ r₁ q.val.2 =
        ∑ r₁ : Fin 6, ∑ r₂ : Fin 6, M₁ p.val.1 r₁ * M₁ p.val.2 r₂ * M₂ r₁ q.val.1 * M₂ r₂ q.val.2 := by
      rw [Finset.sum_comm]
    have h2 : ∑ r₁ : Fin 6, ∑ r₂ : Fin 6, M₁ p.val.1 r₂ * M₁ p.val.2 r₁ * M₂ r₁ q.val.1 * M₂ r₂ q.val.2 =
        ∑ r₁ : Fin 6, ∑ r₂ : Fin 6, M₁ p.val.1 r₁ * M₁ p.val.2 r₂ * M₂ r₁ q.val.2 * M₂ r₂ q.val.1 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r₁ _
      apply Finset.sum_congr rfl; intro r₂ _; ring
    have hsplit : ∑ r₁ : Fin 6, ∑ r₂ : Fin 6,
        (M₁ p.val.1 r₁ * M₁ p.val.2 r₂ - M₁ p.val.1 r₂ * M₁ p.val.2 r₁) *
        (M₂ r₁ q.val.1 * M₂ r₂ q.val.2 - M₂ r₁ q.val.2 * M₂ r₂ q.val.1) =
        (∑ r₁ : Fin 6, ∑ r₂ : Fin 6, M₁ p.val.1 r₁ * M₁ p.val.2 r₂ * M₂ r₁ q.val.1 * M₂ r₂ q.val.2) -
        (∑ r₁ : Fin 6, ∑ r₂ : Fin 6, M₁ p.val.1 r₁ * M₁ p.val.2 r₂ * M₂ r₁ q.val.2 * M₂ r₂ q.val.1) -
        (∑ r₁ : Fin 6, ∑ r₂ : Fin 6, M₁ p.val.1 r₂ * M₁ p.val.2 r₁ * M₂ r₁ q.val.1 * M₂ r₂ q.val.2) +
        (∑ r₁ : Fin 6, ∑ r₂ : Fin 6, M₁ p.val.1 r₂ * M₁ p.val.2 r₁ * M₂ r₂ q.val.1 * M₂ r₁ q.val.2) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r₁ _
      apply Finset.sum_congr rfl; intro r₂ _; ring
    linarith
  linarith

private lemma wedge2_one : wedge2 (1 : Matrix (Fin 6) (Fin 6) ℝ) = 1 := by
  ext p q
  unfold wedge2
  simp only [Matrix.one_apply]
  have hp := p.property
  have hq := q.property
  by_cases h : p = q
  · subst h
    have hne : p.val.1 ≠ p.val.2 := ne_of_lt hp
    simp [hne]
  · have hne : p.val ≠ q.val := fun hval => h (Subtype.ext hval)
    have h1 : ¬ (p.val.1 = q.val.1 ∧ p.val.2 = q.val.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    have h2 : ¬ (p.val.1 = q.val.2 ∧ p.val.2 = q.val.1) := fun ⟨h1, h2⟩ => by omega
    by_cases ha : p.val.1 = q.val.1 <;> by_cases hb : p.val.2 = q.val.2 <;>
    by_cases hc : p.val.1 = q.val.2 <;> by_cases hd : p.val.2 = q.val.1 <;>
    simp [h, ha, hb, hc, hd] at h1 h2 ⊢

private lemma isUnit_det_wedge2 {M : Matrix (Fin 6) (Fin 6) ℝ} (hdet : M.det ≠ 0) :
    IsUnit (wedge2 M).det := by
  have hmul : wedge2 M * wedge2 M⁻¹ = 1 := by
    rw [← wedge2_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet), wedge2_one]
  have h1 : (wedge2 M).det * (wedge2 M⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one h1)

private lemma bivector_congr_of_pullback
    {g₁ g₂ : Model 6 → Matrix (Fin 6) (Fin 6) ℝ} {ψ : Model 6 → Model 6} {u : Model 6}
    (hg₁ : ∀ i j, ContDiffAt ℝ ∞ (fun y => g₁ y i j) u)
    (hg₂ : ∀ i j, ContDiffAt ℝ ∞ (fun y => g₂ y i j) (ψ u))
    (hψ : ContDiffAt ℝ ∞ ψ u)
    (hsym₂_ev : ∀ᶠ w in 𝓝 (ψ u), ∀ p q, g₂ w q p = g₂ w p q)
    (hdet₂ : (g₂ (ψ u)).det ≠ 0)
    (hdetJ : (jacMat ψ u).det ≠ 0)
    (hpull : ∀ᶠ z in 𝓝 u, ∀ i j, g₁ z i j =
      ∑ p : Fin 6, ∑ q : Fin 6, jacMat ψ z p i * jacMat ψ z q j * g₂ (ψ z) p q) :
    let P := wedge2 (jacMat ψ u)
    let R₁ : Matrix BivectorIndex BivectorIndex ℝ :=
      fun i j => curvatureLow g₁ u j.val.1 j.val.2 i.val.1 i.val.2
    let R₂ : Matrix BivectorIndex BivectorIndex ℝ :=
      fun i j => curvatureLow g₂ (ψ u) j.val.1 j.val.2 i.val.1 i.val.2
    IsUnit P.det ∧ Pᵀ * R₂ * P = R₁ := by
  refine ⟨isUnit_det_wedge2 hdetJ, ?_⟩
  let P := wedge2 (jacMat ψ u)
  let R₁ : Matrix BivectorIndex BivectorIndex ℝ :=
    fun i j => curvatureLow g₁ u j.val.1 j.val.2 i.val.1 i.val.2
  let R₂ : Matrix BivectorIndex BivectorIndex ℝ :=
    fun i j => curvatureLow g₂ (ψ u) j.val.1 j.val.2 i.val.1 i.val.2
  change Pᵀ * R₂ * P = R₁
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  change ∑ q : BivectorIndex,
      (∑ p : BivectorIndex, wedge2 (jacMat ψ u) p i * curvatureLow g₂ (ψ u) q.val.1 q.val.2 p.val.1 p.val.2) *
      wedge2 (jacMat ψ u) q j =
    curvatureLow g₁ u j.val.1 j.val.2 i.val.1 i.val.2
  rw [pullback_curvatureLow hg₁ hg₂ hψ hsym₂_ev hdet₂ hdetJ hpull j.val.1 j.val.2 i.val.1 i.val.2]
  have hinner : ∀ s r : Fin 6,
      ∑ p : Fin 6, ∑ q : Fin 6,
        jacMat ψ u s j.val.1 * jacMat ψ u r j.val.2 * jacMat ψ u p i.val.1 * jacMat ψ u q i.val.2 *
          curvatureLow g₂ (ψ u) s r p q =
      jacMat ψ u s j.val.1 * jacMat ψ u r j.val.2 *
        ∑ p : BivectorIndex, wedge2 (jacMat ψ u) p i * curvatureLow g₂ (ψ u) s r p.val.1 p.val.2 := by
    intro s r
    have hw : ∀ p : BivectorIndex,
        wedge2 (jacMat ψ u) p i =
          jacMat ψ u p.val.1 i.val.1 * jacMat ψ u p.val.2 i.val.2 -
          jacMat ψ u p.val.2 i.val.1 * jacMat ψ u p.val.1 i.val.2 :=
      fun p => by unfold wedge2; ring
    simp_rw [hw]
    rw [← sum_antisymm_pair_eq_bivector (fun p => jacMat ψ u p i.val.1) (fun q => jacMat ψ u q i.val.2)
      (fun p q => curvatureLow g₂ (ψ u) s r p q) (fun a b => curvatureLow_antisymm_right s r a b)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _; ring
  simp_rw [hinner]
  have hanti_sr : ∀ s r : Fin 6,
      (∑ p : BivectorIndex, wedge2 (jacMat ψ u) p i * curvatureLow g₂ (ψ u) r s p.val.1 p.val.2) =
      - (∑ p : BivectorIndex, wedge2 (jacMat ψ u) p i * curvatureLow g₂ (ψ u) s r p.val.1 p.val.2) := by
    intro s r
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [curvatureLow_antisymm_left hg₂ hsym₂_ev hdet₂ s r p.val.1 p.val.2]; ring
  rw [sum_antisymm_pair_eq_bivector (fun s => jacMat ψ u s j.val.1) (fun r => jacMat ψ u r j.val.2)
    (fun s r => ∑ p : BivectorIndex, wedge2 (jacMat ψ u) p i * curvatureLow g₂ (ψ u) s r p.val.1 p.val.2)
    hanti_sr]
  apply Finset.sum_congr rfl; intro q _
  unfold wedge2; ring

/-! ### Section 5: Manifold bridge and OMA.solution -/

private lemma chartMetric_symm {M : Type} [TopologicalSpace M] [ChartedSpace (Model 6) M]
    [IsManifold (𝓡 6) ∞ M] (g : SmoothMetric 6 M) (p : M) (u : Model 6) (i j : Fin 6) :
    chartMetric g p u j i = chartMetric g p u i j := by
  unfold chartMetric
  exact g.symm _ _ _

private lemma chartMetric_contDiffAt {M : Type} [TopologicalSpace M] [ChartedSpace (Model 6) M]
    [IsManifold (𝓡 6) ∞ M] (g : SmoothMetric 6 M) (p : M) {u : Model 6}
    (hu : u ∈ (chartAt (Model 6) p).target) (i j : Fin 6) :
    ContDiffAt ℝ ∞ (fun z => chartMetric g p z i j) u := by
  let s : Set (Model 6) := (chartAt (Model 6) p).target
  let inv : Model 6 → M := (chartAt (Model 6) p).symm
  have hs_open : IsOpen s := (chartAt (Model 6) p).open_target
  have hs_nhds : s ∈ 𝓝 u := hs_open.mem_nhds hu
  have hinv_on : ContMDiffOn (𝓡 6) (𝓡 6) ∞ inv s := contMDiffOn_chart_symm
  have htan : ContMDiffOn (𝓡 6).tangent (𝓡 6).tangent ∞ (tangentMapWithin (𝓡 6) (𝓡 6) inv s)
      (Bundle.TotalSpace.proj ⁻¹' s) :=
    hinv_on.contMDiffOn_tangentMapWithin (by simp) hs_open.uniqueMDiffOn
  have hsec : ∀ k : Fin 6,
      ContMDiffAt (𝓡 6) (𝓡 6).tangent ∞
        (fun z : Model 6 => (Bundle.TotalSpace.mk' (Model 6) (inv z)
          (mfderiv (𝓡 6) (𝓡 6) inv z (EuclideanSpace.single k (1 : ℝ))) :
          TangentBundle (𝓡 6) M)) u := by
    intro k
    let σ : Model 6 → TangentBundle (𝓡 6) (Model 6) :=
      fun z => Bundle.TotalSpace.mk' (Model 6) z (EuclideanSpace.single k (1 : ℝ))
    have hσ : ContMDiffAt (𝓡 6) (𝓡 6).tangent ∞ σ u := by
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, ?_⟩
      simpa using contMDiffAt_const (c := EuclideanSpace.single k (1 : ℝ))
    have hcomp : ContMDiffAt (𝓡 6) (𝓡 6).tangent ∞
        (fun z => tangentMapWithin (𝓡 6) (𝓡 6) inv s (σ z)) u := by
      have hmem : σ u ∈ Bundle.TotalSpace.proj ⁻¹' s := hu
      have hop : IsOpen (Bundle.TotalSpace.proj ⁻¹' s : Set (TangentBundle (𝓡 6) (Model 6))) :=
        hs_open.preimage (FiberBundle.continuous_proj _ _)
      exact (htan.contMDiffAt (hop.mem_nhds hmem)).comp u hσ
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hs_nhds] with z hz
    show Bundle.TotalSpace.mk' (Model 6) (inv z)
        (mfderiv (𝓡 6) (𝓡 6) inv z (EuclideanSpace.single k (1 : ℝ))) =
      Bundle.TotalSpace.mk' (Model 6) (inv z)
        (mfderivWithin (𝓡 6) (𝓡 6) inv s z (EuclideanSpace.single k (1 : ℝ)))
    rw [mfderivWithin_eq_mfderiv (hs_open.uniqueMDiffWithinAt hz)
      ((hinv_on.contMDiffAt (hs_open.mem_nhds hz)).mdifferentiableAt (by simp))]
  have hinv_at : ContMDiffAt (𝓡 6) (𝓡 6) ∞ inv u := hinv_on.contMDiffAt hs_nhds
  have hinner_tot : ContMDiffAt (𝓡 6) ((𝓡 6).prod 𝓘(ℝ)) ∞
      (fun z => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (inv z)
        (g.inner (inv z)
          (mfderiv (𝓡 6) (𝓡 6) inv z (EuclideanSpace.single i (1 : ℝ)))
          (mfderiv (𝓡 6) (𝓡 6) inv z (EuclideanSpace.single j (1 : ℝ))))) u := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := Model 6) (F₂ := Model 6)
    · exact g.contMDiff.contMDiffAt.comp u hinv_at
    · exact hsec i
    · exact hsec j
  have hinner : ContMDiffAt (𝓡 6) 𝓘(ℝ) ∞ (fun z => chartMetric g p z i j) u :=
    (Bundle.contMDiffAt_totalSpace.mp hinner_tot).2
  exact contMDiffAt_iff_contDiffAt.mp hinner

private lemma chartMetric_det_ne_zero {M : Type} [TopologicalSpace M] [ChartedSpace (Model 6) M]
    [IsManifold (𝓡 6) ∞ M] (g : SmoothMetric 6 M) (p : M) {u : Model 6}
    (hu : u ∈ (chartAt (Model 6) p).target) :
    (chartMetric g p u).det ≠ 0 := by
  let φ := chartAt (Model 6) p
  let D := mfderiv (𝓡 6) (𝓡 6) φ.symm u
  have hinv_md : MDifferentiableAt (𝓡 6) (𝓡 6) φ.symm u :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt (φ.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
  have hφ_md : MDifferentiableAt (𝓡 6) (𝓡 6) φ (φ.symm u) :=
    ((contMDiffOn_chart (n := ∞)).contMDiffAt (φ.open_source.mem_nhds (φ.map_target hu))).mdifferentiableAt (by simp)
  have hcomp_id : (mfderiv (𝓡 6) (𝓡 6) φ (φ.symm u)).comp D =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 6) u) := by
    rw [← mfderiv_comp u hφ_md hinv_md]
    have hev : (φ ∘ φ.symm) =ᶠ[𝓝 u] id := by
      filter_upwards [φ.open_target.mem_nhds hu] with z hz
      exact φ.right_inv hz
    rw [hev.mfderiv_eq, mfderiv_id]
  have hD_inj : Function.Injective D := by
    intro v₁ v₂ hv
    have h1 := congrArg (mfderiv (𝓡 6) (𝓡 6) φ (φ.symm u)) hv
    have h2 := congrArg (fun L : TangentSpace (𝓡 6) u →L[ℝ] TangentSpace (𝓡 6) u => L v₁) hcomp_id
    have h3 := congrArg (fun L : TangentSpace (𝓡 6) u →L[ℝ] TangentSpace (𝓡 6) u => L v₂) hcomp_id
    simp only [ContinuousLinearMap.id_apply] at h2 h3
    exact h2.symm.trans (h1.trans h3)
  have hinj : Function.Injective (chartMetric g p u).mulVec := by
    intro v₁ v₂ hv12
    let v : Fin 6 → ℝ := v₁ - v₂
    have hv' : (chartMetric g p u).mulVec v = 0 := by
      simp [v, Matrix.mulVec_sub, hv12]
    let e : Fin 6 → TangentSpace (𝓡 6) u := fun j => EuclideanSpace.single j (1 : ℝ)
    let w : TangentSpace (𝓡 6) u := ∑ j : Fin 6, v j • e j
    have hDw : D w = ∑ j : Fin 6, v j • D (e j) := by
      dsimp only [w]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro j _
      exact map_smul D (v j) (e j)
    have hlin1 : ∀ z : TangentSpace (𝓡 6) (φ.symm u),
        g.inner (φ.symm u) (∑ i : Fin 6, v i • D (e i)) z =
        ∑ i : Fin 6, v i * g.inner (φ.symm u) (D (e i)) z := by
      intro z
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hinner0 : g.inner (φ.symm u) (D w) (D w) = 0 := by
      rw [hDw, hlin1]
      calc ∑ i : Fin 6, v i * g.inner (φ.symm u) (D (e i)) (∑ j : Fin 6, v j • D (e j))
          = ∑ i : Fin 6, v i * ((chartMetric g p u).mulVec v i) := by
              apply Finset.sum_congr rfl; intro i _
              congr 1
              rw [map_sum]
              simp only [Matrix.mulVec, dotProduct]
              apply Finset.sum_congr rfl; intro j _
              rw [map_smul, smul_eq_mul]
              unfold chartMetric
              ring
        _ = 0 := by simp [hv']
    have hDw0 : D w = 0 := by
      by_contra hne
      linarith [g.pos (φ.symm u) (D w) hne]
    have hw0 : w = 0 := hD_inj (by rw [hDw0]; exact (map_zero D).symm)
    ext j
    have hj : (EuclideanSpace.proj j : Model 6 →L[ℝ] ℝ) w = 0 := by
      have hw0' : (w : Model 6) = (0 : Model 6) := hw0
      rw [hw0', map_zero]
    have hproj : (EuclideanSpace.proj j : Model 6 →L[ℝ] ℝ) w = v j := by
      change (EuclideanSpace.proj j : Model 6 →L[ℝ] ℝ) (∑ i : Fin 6, v i • EuclideanSpace.single i (1 : ℝ)) = v j
      rw [map_sum]
      simp [map_smul, PiLp.single_apply]
    exact sub_eq_zero.mp (hproj.symm.trans hj)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

private lemma chartMetric_pullback {M : Type} [TopologicalSpace M] [ChartedSpace (Model 6) M]
    [IsManifold (𝓡 6) ∞ M] (g : SmoothMetric 6 M) (x y : M)
    (hy : y ∈ (chartAt (Model 6) x).source) :
    let φx := chartAt (Model 6) x
    let φy := chartAt (Model 6) y
    let ψ : Model 6 → Model 6 := φy ∘ φx.symm
    let u := φx y
    ContDiffAt ℝ ∞ ψ u ∧ (jacMat ψ u).det ≠ 0 ∧
      ∀ᶠ z in 𝓝 u, ∀ i j, chartMetric g x z i j =
        ∑ p : Fin 6, ∑ q : Fin 6,
          jacMat ψ z p i * jacMat ψ z q j * chartMetric g y (ψ z) p q := by
  let φx := chartAt (Model 6) x
  let φy := chartAt (Model 6) y
  let ψ : Model 6 → Model 6 := φy ∘ φx.symm
  let ψinv : Model 6 → Model 6 := φx ∘ φy.symm
  let u := φx y
  let v := φy y
  have hu : u ∈ φx.target := φx.map_source hy
  have hv : v ∈ φy.target := φy.map_source (mem_chart_source _ y)
  have hψ_at : ContDiffAt ℝ ∞ ψ u := by
    have h1 : ContMDiffAt (𝓡 6) (𝓡 6) ∞ φx.symm u :=
      contMDiffOn_chart_symm.contMDiffAt (φx.open_target.mem_nhds hu)
    have h2 : ContMDiffAt (𝓡 6) (𝓡 6) ∞ φy (φx.symm u) := by
      rw [φx.left_inv hy]
      exact contMDiffOn_chart.contMDiffAt (φy.open_source.mem_nhds (mem_chart_source _ y))
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp u h1)
  have hψinv_at : ContDiffAt ℝ ∞ ψinv v := by
    have h1 : ContMDiffAt (𝓡 6) (𝓡 6) ∞ φy.symm v :=
      contMDiffOn_chart_symm.contMDiffAt (φy.open_target.mem_nhds hv)
    have h2 : ContMDiffAt (𝓡 6) (𝓡 6) ∞ φx (φy.symm v) := by
      rw [φy.left_inv (mem_chart_source _ y)]
      exact contMDiffOn_chart.contMDiffAt (φx.open_source.mem_nhds hy)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp v h1)
  have hψu : ψ u = v := by simp [ψ, u, v, φx.left_inv hy]
  have hU_nhds : φx.target ∩ φx.symm ⁻¹' φy.source ∈ 𝓝 u := by
    refine Filter.inter_mem (φx.open_target.mem_nhds hu) ?_
    have hc : ContinuousAt φx.symm u := φx.continuousOn_symm.continuousAt (φx.open_target.mem_nhds hu)
    exact hc.preimage_mem_nhds (by rw [φx.left_inv hy]; exact φy.open_source.mem_nhds (mem_chart_source _ y))
  have hdetJ : (jacMat ψ u).det ≠ 0 := by
    have hcomp : jacMat ψinv v * jacMat ψ u = 1 := by
      have hev : (ψinv ∘ ψ) =ᶠ[𝓝 u] id := by
        filter_upwards [hU_nhds] with z ⟨hz1, hz2⟩
        simp only [Function.comp_apply, ψ, ψinv, id_eq]
        rw [φy.left_inv hz2, φx.right_inv hz1]
      have hψinv_at' : ContDiffAt ℝ ∞ ψinv (ψ u) := by rwa [hψu]
      have hfd : (fderiv ℝ ψinv v).comp (fderiv ℝ ψ u) = ContinuousLinearMap.id ℝ (Model 6) := by
        rw [← hψu, ← ((hψinv_at'.differentiableAt (by simp)).hasFDerivAt.comp u
          (hψ_at.differentiableAt (by simp)).hasFDerivAt).fderiv]
        rw [hev.fderiv_eq, fderiv_id]
      ext p i
      rw [Matrix.mul_apply, Matrix.one_apply]
      have happly := congrArg (fun L : Model 6 →L[ℝ] Model 6 => (L (EuclideanSpace.single i (1 : ℝ))) p) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        PiLp.single_apply] at happly
      rw [← happly]
      conv_rhs => rw [coord_basis_decomp (fderiv ℝ ψ u (EuclideanSpace.single i (1 : ℝ)))]
      rw [map_sum]
      simp_rw [map_smul]
      change ∑ r : Fin 6, jacMat ψinv v p r * jacMat ψ u r i =
        (EuclideanSpace.proj p : Model 6 →L[ℝ] ℝ)
          (∑ r : Fin 6, ((fderiv ℝ ψ u (EuclideanSpace.single i (1 : ℝ))) r) •
            fderiv ℝ ψinv v (EuclideanSpace.single r (1 : ℝ)))
      rw [map_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [map_smul, smul_eq_mul]
      unfold jacMat
      exact mul_comm _ _
    have h1 : (jacMat ψinv v).det * (jacMat ψ u).det = 1 := by
      rw [← Matrix.det_mul, hcomp, Matrix.det_one]
    exact right_ne_zero_of_mul_eq_one h1
  refine ⟨hψ_at, hdetJ, ?_⟩
  filter_upwards [hU_nhds, (hψ_at.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z ⟨hz1, hz2⟩ hψz
  have hinv_eq : φx.symm =ᶠ[𝓝 z] φy.symm ∘ ψ := by
    have hnhds_z : φx.target ∩ φx.symm ⁻¹' φy.source ∈ 𝓝 z := by
      refine Filter.inter_mem (φx.open_target.mem_nhds hz1) ?_
      have hc : ContinuousAt φx.symm z := φx.continuousOn_symm.continuousAt (φx.open_target.mem_nhds hz1)
      exact hc.preimage_mem_nhds (φy.open_source.mem_nhds hz2)
    filter_upwards [hnhds_z] with w ⟨_, hw2⟩
    simp only [Function.comp_apply, ψ]
    exact (φy.left_inv hw2).symm
  have hψz_mem : ψ z ∈ φy.target := φy.map_source hz2
  have hmd_invy : MDifferentiableAt (𝓡 6) (𝓡 6) φy.symm (ψ z) :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt (φy.open_target.mem_nhds hψz_mem)).mdifferentiableAt (by simp)
  have hmd_ψ : MDifferentiableAt (𝓡 6) (𝓡 6) ψ z :=
    (contMDiffAt_iff_contDiffAt.mpr hψz).mdifferentiableAt (by simp)
  have hD_apply : ∀ w : Model 6,
      mfderiv (𝓡 6) (𝓡 6) φx.symm z w =
        mfderiv (𝓡 6) (𝓡 6) φy.symm (ψ z) (fderiv ℝ ψ z w) := by
    intro w
    have h1 : mfderiv (𝓡 6) (𝓡 6) φx.symm z = mfderiv (𝓡 6) (𝓡 6) (φy.symm ∘ ψ) z :=
      hinv_eq.mfderiv_eq
    have h2 : mfderiv (𝓡 6) (𝓡 6) (φy.symm ∘ ψ) z =
        (mfderiv (𝓡 6) (𝓡 6) φy.symm (ψ z)).comp (mfderiv (𝓡 6) (𝓡 6) ψ z) :=
      mfderiv_comp z hmd_invy hmd_ψ
    have h3 : (mfderiv (𝓡 6) (𝓡 6) φx.symm z) w =
        (mfderiv (𝓡 6) (𝓡 6) φy.symm (ψ z)) ((mfderiv (𝓡 6) (𝓡 6) ψ z) w) :=
      congrArg (fun L => L w) (h1.trans h2)
    rw [h3, mfderiv_eq_fderiv]
    rfl
  have hDe : ∀ k : Fin 6,
      mfderiv (𝓡 6) (𝓡 6) φx.symm z (EuclideanSpace.single k (1 : ℝ)) =
        ∑ p : Fin 6, jacMat ψ z p k •
          mfderiv (𝓡 6) (𝓡 6) φy.symm (ψ z) (EuclideanSpace.single p (1 : ℝ)) := by
    intro k
    rw [hD_apply]
    let e : Fin 6 → TangentSpace (𝓡 6) (ψ z) := fun p => EuclideanSpace.single p (1 : ℝ)
    have hdecomp : (fderiv ℝ ψ z (EuclideanSpace.single k (1 : ℝ)) : TangentSpace (𝓡 6) (ψ z)) =
        ∑ p : Fin 6, jacMat ψ z p k • e p :=
      coord_basis_decomp (fderiv ℝ ψ z (EuclideanSpace.single k (1 : ℝ)))
    rw [hdecomp, map_sum]
    apply Finset.sum_congr rfl; intro p _
    exact map_smul (mfderiv (𝓡 6) (𝓡 6) φy.symm (ψ z)) (jacMat ψ z p k) (e p)
  intro i j
  unfold chartMetric
  rw [hDe i, hDe j]
  have hpt : φx.symm z = φy.symm (ψ z) := (φy.left_inv hz2).symm
  have hlin1 : ∀ w : TangentSpace (𝓡 6) (φy.symm (ψ z)),
      g.inner (φy.symm (ψ z))
        (∑ p : Fin 6, jacMat ψ z p i • mfderiv (𝓡 6) (𝓡 6) φy.symm (ψ z) (EuclideanSpace.single p (1 : ℝ))) w =
      ∑ p : Fin 6, jacMat ψ z p i *
        g.inner (φy.symm (ψ z)) (mfderiv (𝓡 6) (𝓡 6) φy.symm (ψ z) (EuclideanSpace.single p (1 : ℝ))) w := by
    intro w
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro p _
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hpt, hlin1]
  apply Finset.sum_congr rfl; intro p _
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [map_smul, smul_eq_mul]
  ring

end MO373437H2Proof

theorem OMA.solution : OMA.R_mo_373437_R2.H2 := by
  intro g x
  let φx := chartAt (Model 6) x
  let metric_x := chartMetric g x
  let F : Sphere6 → Matrix BivectorIndex BivectorIndex ℝ := fun y =>
    let u := φx y
    fun i j => MO373437H2Proof.curvatureLow metric_x u j.val.1 j.val.2 i.val.1 i.val.2
  refine ⟨F, ?_, ?_⟩
  · -- ContinuousAt F x
    have hx_mem : φx x ∈ φx.target := φx.map_source (mem_chart_source _ x)
    have hgx : ∀ a b, ContDiffAt ℝ ∞ (fun z => metric_x z a b) (φx x) :=
      fun a b => MO373437H2Proof.chartMetric_contDiffAt g x hx_mem a b
    have hdetx : (metric_x (φx x)).det ≠ 0 :=
      MO373437H2Proof.chartMetric_det_ne_zero g x hx_mem
    change ContinuousAt (fun y (i j : BivectorIndex) =>
      MO373437H2Proof.curvatureLow metric_x (φx y) j.val.1 j.val.2 i.val.1 i.val.2) x
    rw [continuousAt_pi]; intro i
    rw [continuousAt_pi]; intro j
    have hcont_u : ContinuousAt
        (fun u => MO373437H2Proof.curvatureLow metric_x u j.val.1 j.val.2 i.val.1 i.val.2) (φx x) :=
      (ContDiffAt.sum fun a _ =>
        (hgx a j.val.1).mul (MO373437H2Proof.contDiffAt_curvature hgx hdetx a i.val.1 i.val.2 j.val.2)).continuousAt
    have hφx_cont : ContinuousAt φx x :=
      φx.continuousOn.continuousAt (φx.open_source.mem_nhds (mem_chart_source _ x))
    exact hcont_u.comp hφx_cont
  · -- Local congruence on φx.source
    filter_upwards [φx.open_source.mem_nhds (mem_chart_source _ x)] with y hy
    obtain ⟨hψ_at, hdetJ, hpull⟩ := MO373437H2Proof.chartMetric_pullback g x y hy
    let φy := chartAt (Model 6) y
    let ψ : Model 6 → Model 6 := φy ∘ φx.symm
    let u := φx y
    have hu : u ∈ φx.target := φx.map_source hy
    have hψu : ψ u = φy y := by simp [ψ, u, φx.left_inv hy]
    have hv : ψ u ∈ φy.target := by rw [hψu]; exact φy.map_source (mem_chart_source _ y)
    have hgx : ∀ a b, ContDiffAt ℝ ∞ (fun z => chartMetric g x z a b) u :=
      fun a b => MO373437H2Proof.chartMetric_contDiffAt g x hu a b
    have hgy : ∀ a b, ContDiffAt ℝ ∞ (fun z => chartMetric g y z a b) (ψ u) :=
      fun a b => MO373437H2Proof.chartMetric_contDiffAt g y hv a b
    have hdety : (chartMetric g y (ψ u)).det ≠ 0 :=
      MO373437H2Proof.chartMetric_det_ne_zero g y hv
    have hsymy : ∀ᶠ w in 𝓝 (ψ u), ∀ p q, chartMetric g y w q p = chartMetric g y w p q :=
      Filter.Eventually.of_forall fun w p q => MO373437H2Proof.chartMetric_symm g y w p q
    obtain ⟨hunit, hcongr⟩ :=
      MO373437H2Proof.bivector_congr_of_pullback hgx hgy hψ_at hsymy hdety hdetJ hpull
    refine ⟨MO373437H2Proof.wedge2 (MO373437H2Proof.jacMat ψ u), hunit, ?_⟩
    have hR2 : (fun i j : BivectorIndex =>
        MO373437H2Proof.curvatureLow (chartMetric g y) (ψ u) j.val.1 j.val.2 i.val.1 i.val.2) =
        curvatureForm g y := by
      ext i j
      simp only [MO373437H2Proof.curvatureLow, curvatureForm, hψu, φy]
    rw [hR2] at hcongr
    exact hcongr
