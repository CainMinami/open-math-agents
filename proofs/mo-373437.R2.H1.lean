import OMAReductions.R_mo_373437_R2

namespace OMA_mo_373437_R2_H1

open OMA.S_mo_373437 Manifold Matrix Filter
open scoped Manifold ContDiff BigOperators Topology

private lemma coordDeriv_add {n : ℕ} (i : Fin n) {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDerivative i (fun y => f y + g y) x =
      coordinateDerivative i f x + coordinateDerivative i g x := by
  unfold coordinateDerivative
  rw [fderiv_fun_add hf hg]
  rfl

private lemma coordDeriv_sub {n : ℕ} (i : Fin n) {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDerivative i (fun y => f y - g y) x =
      coordinateDerivative i f x - coordinateDerivative i g x := by
  unfold coordinateDerivative
  rw [fderiv_fun_sub hf hg]
  rfl

private lemma coordDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) :
    coordinateDerivative i (fun y => c * f y) x = c * coordinateDerivative i f x := by
  unfold coordinateDerivative
  rw [fderiv_const_mul hf]
  rfl

private lemma coordDeriv_mul {n : ℕ} (i : Fin n) {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDerivative i (fun y => f y * g y) x =
      coordinateDerivative i f x * g x + f x * coordinateDerivative i g x := by
  unfold coordinateDerivative
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul, mul_comm, add_comm]

private lemma coordDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    {f : ι → Model n → ℝ} {x : Model n}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    coordinateDerivative i (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, coordinateDerivative i (f a) x := by
  unfold coordinateDerivative
  rw [fderiv_fun_sum hf]
  simp

private lemma coordDeriv_congr_nhds {n : ℕ} (i : Fin n) {f g : Model n → ℝ} {x : Model n}
    (h : f =ᶠ[𝓝 x] g) :
    coordinateDerivative i f x = coordinateDerivative i g x := by
  unfold coordinateDerivative
  rw [h.fderiv_eq]

private lemma coordDeriv_differentiableAt {n : ℕ} (i : Fin n) {f : Model n → ℝ} {x : Model n}
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => coordinateDerivative i f y) x := by
  unfold coordinateDerivative
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt one_ne_zero
  exact h2.clm_apply (differentiableAt_const _)

private lemma coordDeriv_comm {n : ℕ} (i j : Fin n) {f : Model n → ℝ} {x : Model n}
    (hf : ContDiffAt ℝ 2 f x) :
    coordinateDerivative i (fun y => coordinateDerivative j f y) x =
      coordinateDerivative j (fun y => coordinateDerivative i f y) x := by
  have hsymm := (hf.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt one_ne_zero
  have heq (u v : Model n) :
      fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
    have hclm : HasFDerivAt (fun y => fderiv ℝ f y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdiff.hasFDerivAt
    rw [hclm.fderiv]
    rfl
  unfold coordinateDerivative
  rw [heq, heq]
  exact hsymm

private noncomputable def christoffelLower {n : ℕ} (M : Model n → Matrix (Fin n) (Fin n) ℝ)
    (y : Model n) (c i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) *
    (coordinateDerivative i (fun z => M z j c) y +
      coordinateDerivative j (fun z => M z i c) y -
      coordinateDerivative c (fun z => M z i j) y)

private lemma christoffelLower_symm {n : ℕ} (M : Model n → Matrix (Fin n) (Fin n) ℝ)
    {x : Model n} (hsymm : ∀ᶠ y in 𝓝 x, (M y)ᵀ = M y) (c i j : Fin n) :
    christoffelLower M x c i j = christoffelLower M x c j i := by
  unfold christoffelLower
  have hij : (fun z => M z i j) =ᶠ[𝓝 x] (fun z => M z j i) :=
    hsymm.mono fun z hz => by
      have := congrFun (congrFun hz j) i
      simpa [Matrix.transpose_apply] using this
  rw [coordDeriv_congr_nhds c hij]
  ring

private lemma coordDeriv_eq_christoffelLower_add {n : ℕ} (M : Model n → Matrix (Fin n) (Fin n) ℝ)
    {x : Model n} (hsymm : ∀ᶠ y in 𝓝 x, (M y)ᵀ = M y) (i l a : Fin n) :
    coordinateDerivative i (fun z => M z l a) x =
      christoffelLower M x l i a + christoffelLower M x a i l := by
  unfold christoffelLower
  have hla : (fun z => M z a l) =ᶠ[𝓝 x] (fun z => M z l a) :=
    hsymm.mono fun z hz => by
      have := congrFun (congrFun hz l) a
      simpa [Matrix.transpose_apply] using this
  have hia : (fun z => M z i a) =ᶠ[𝓝 x] (fun z => M z a i) :=
    hsymm.mono fun z hz => by
      have := congrFun (congrFun hz a) i
      simpa [Matrix.transpose_apply] using this
  have hil : (fun z => M z i l) =ᶠ[𝓝 x] (fun z => M z l i) :=
    hsymm.mono fun z hz => by
      have := congrFun (congrFun hz l) i
      simpa [Matrix.transpose_apply] using this
  rw [coordDeriv_congr_nhds i hla, coordDeriv_congr_nhds a hil, coordDeriv_congr_nhds l hia]
  ring

private lemma sum_metric_mul_christoffel {n : ℕ} (M : Model n → Matrix (Fin n) (Fin n) ℝ)
    {y : Model n} (hu : IsUnit (M y).det) (c i j : Fin n) :
    ∑ a, M y c a * christoffel M y a i j = christoffelLower M y c i j := by
  unfold christoffel christoffelLower
  have hmul : M y * (M y)⁻¹ = 1 := Matrix.mul_nonsing_inv (M y) hu
  calc ∑ a, M y c a *
        ((1 / 2 : ℝ) * ∑ b, (M y)⁻¹ a b *
          (coordinateDerivative i (fun z => M z j b) y +
            coordinateDerivative j (fun z => M z i b) y -
            coordinateDerivative b (fun z => M z i j) y))
      = (1 / 2 : ℝ) * ∑ b, (∑ a, M y c a * (M y)⁻¹ a b) *
          (coordinateDerivative i (fun z => M z j b) y +
            coordinateDerivative j (fun z => M z i b) y -
            coordinateDerivative b (fun z => M z i j) y) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = (1 / 2 : ℝ) * ∑ b, (if c = b then (1 : ℝ) else 0) *
          (coordinateDerivative i (fun z => M z j b) y +
            coordinateDerivative j (fun z => M z i b) y -
            coordinateDerivative b (fun z => M z i j) y) := by
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        have hcb : (M y * (M y)⁻¹) c b = (1 : Matrix (Fin n) (Fin n) ℝ) c b :=
          congrFun (congrFun hmul c) b
        rw [Matrix.mul_apply, Matrix.one_apply] at hcb
        rw [hcb]
    _ = (1 / 2 : ℝ) *
          (coordinateDerivative i (fun z => M z j c) y +
            coordinateDerivative j (fun z => M z i c) y -
            coordinateDerivative c (fun z => M z i j) y) := by
        simp

private lemma differentiableAt_det {n m : ℕ}
    (A : Model n → Matrix (Fin m) (Fin m) ℝ) {x : Model n}
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) :
    DifferentiableAt ℝ (fun y => (A y).det) x := by
  have heq : (fun y => (A y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i, A y (σ i) i := by
    ext y
    rw [Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  have hprod : ∀ s : Finset (Fin m), DifferentiableAt ℝ (fun y => ∏ i ∈ s, A y (σ i) i) x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [differentiableAt_const]
    | cons a s ha ih =>
      simp_rw [Finset.prod_cons]
      exact (hdiff (σ a) a).fun_mul ih
  exact hprod Finset.univ

private lemma differentiableAt_matrix_inv_entry {n : ℕ}
    (M : Model n → Matrix (Fin n) (Fin n) ℝ) {x : Model n}
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x)
    (hu : IsUnit (M x).det) (a b : Fin n) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) x := by
  have hdet : DifferentiableAt ℝ (fun y => (M y).det) x := differentiableAt_det M hdiff
  have hdet_inv : DifferentiableAt ℝ (fun y => ((M y).det)⁻¹) x :=
    hdet.inv (isUnit_iff_ne_zero.mp hu)
  have hadj : DifferentiableAt ℝ (fun y => (M y).adjugate a b) x := by
    have heq : (fun y => (M y).adjugate a b) =
        fun y => ((M y).updateRow b (Pi.single a (1 : ℝ))).det := by
      ext y
      exact Matrix.adjugate_apply (M y) a b
    rw [heq]
    refine differentiableAt_det (fun y => (M y).updateRow b (Pi.single a (1 : ℝ))) fun i j => ?_
    by_cases hib : i = b
    · subst hib
      simp only [Matrix.updateRow_self]
      exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne hib]
      exact hdiff i j
  have heq : (fun y => (M y)⁻¹ a b) = fun y => ((M y).det)⁻¹ * (M y).adjugate a b := by
    ext y
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact hdet_inv.fun_mul hadj

private lemma differentiableAt_christoffel {n : ℕ}
    (M : Model n → Matrix (Fin n) (Fin n) ℝ) {x : Model n}
    (hsmooth : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x)
    (hu : IsUnit (M x).det) (a j k : Fin n) :
    DifferentiableAt ℝ (fun y => christoffel M y a j k) x := by
  have hdiff : ∀ r s, DifferentiableAt ℝ (fun y => M y r s) x :=
    fun r s => (hsmooth r s).differentiableAt two_ne_zero
  unfold christoffel
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun b _ => ?_
  refine DifferentiableAt.mul (differentiableAt_matrix_inv_entry M hdiff hu a b) ?_
  exact ((coordDeriv_differentiableAt j (hsmooth k b)).add
    (coordDeriv_differentiableAt k (hsmooth j b))).sub
    (coordDeriv_differentiableAt b (hsmooth j k))

private lemma lowered_curvature_formula {n : ℕ}
    (M : Model n → Matrix (Fin n) (Fin n) ℝ) {x : Model n}
    (hsmooth : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x)
    (hsymm : ∀ᶠ y in 𝓝 x, (M y)ᵀ = M y)
    (hu : ∀ᶠ y in 𝓝 x, IsUnit (M y).det)
    (i1 i2 j1 j2 : Fin n) :
    ∑ a, M x a j1 * curvature M x a i1 i2 j2 =
      (1 / 2 : ℝ) *
        (coordinateDerivative i1 (fun y => coordinateDerivative j2 (fun z => M z i2 j1) y) x +
         coordinateDerivative i2 (fun y => coordinateDerivative j1 (fun z => M z i1 j2) y) x -
         coordinateDerivative i1 (fun y => coordinateDerivative j1 (fun z => M z i2 j2) y) x -
         coordinateDerivative i2 (fun y => coordinateDerivative j2 (fun z => M z i1 j1) y) x) +
      (∑ a, ∑ b, (M x)⁻¹ a b * christoffelLower M x a i2 j1 * christoffelLower M x b i1 j2 -
       ∑ a, ∑ b, (M x)⁻¹ a b * christoffelLower M x a i1 j1 * christoffelLower M x b i2 j2) := by
  have hdiff : ∀ r s, DifferentiableAt ℝ (fun y => M y r s) x :=
    fun r s => (hsmooth r s).differentiableAt two_ne_zero
  have hux : IsUnit (M x).det := hu.self_of_nhds
  have hsymmx : (M x)ᵀ = M x := hsymm.self_of_nhds
  have hM_symm (r s : Fin n) : M x r s = M x s r := by
    have := congrFun (congrFun hsymmx s) r
    simpa [Matrix.transpose_apply] using this
  have hprod_deriv (u v w l : Fin n) :
      ∑ a, M x l a * coordinateDerivative u (fun y => christoffel M y a v w) x =
        coordinateDerivative u (fun y => christoffelLower M y l v w) x -
          ∑ a, christoffelLower M x l u a * christoffel M x a v w -
          ∑ a, christoffelLower M x a u l * christoffel M x a v w := by
    have hev : (fun y => ∑ a, M y l a * christoffel M y a v w) =ᶠ[𝓝 x]
        (fun y => christoffelLower M y l v w) :=
      hu.mono fun y hy => sum_metric_mul_christoffel M hy l v w
    have hsum_d : coordinateDerivative u (fun y => ∑ a, M y l a * christoffel M y a v w) x =
        ∑ a, (coordinateDerivative u (fun y => M y l a) x * christoffel M x a v w +
          M x l a * coordinateDerivative u (fun y => christoffel M y a v w) x) := by
      rw [coordDeriv_sum Finset.univ u fun a _ =>
        (hdiff l a).fun_mul (differentiableAt_christoffel M hsmooth hux a v w)]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact coordDeriv_mul u (hdiff l a) (differentiableAt_christoffel M hsmooth hux a v w)
    rw [coordDeriv_congr_nhds u hev] at hsum_d
    have hsplit : ∑ a, coordinateDerivative u (fun y => M y l a) x * christoffel M x a v w =
        ∑ a, christoffelLower M x l u a * christoffel M x a v w +
          ∑ a, christoffelLower M x a u l * christoffel M x a v w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [coordDeriv_eq_christoffelLower_add M hsymm u l a]
      ring
    rw [Finset.sum_add_distrib, hsplit] at hsum_d
    linarith
  have hcurv_expand :
      ∑ a, M x a j1 * curvature M x a i1 i2 j2 =
        (coordinateDerivative i1 (fun y => christoffelLower M y j1 i2 j2) x -
          coordinateDerivative i2 (fun y => christoffelLower M y j1 i1 j2) x) +
        (∑ a, christoffelLower M x a i2 j1 * christoffel M x a i1 j2 -
          ∑ a, christoffelLower M x a i1 j1 * christoffel M x a i2 j2) := by
    have h1 : ∑ a, M x a j1 * curvature M x a i1 i2 j2 =
        ∑ a, M x j1 a * coordinateDerivative i1 (fun y => christoffel M y a i2 j2) x -
        ∑ a, M x j1 a * coordinateDerivative i2 (fun y => christoffel M y a i1 j2) x +
        ∑ b, (∑ a, M x j1 a * christoffel M x a i1 b) * christoffel M x b i2 j2 -
        ∑ b, (∑ a, M x j1 a * christoffel M x a i2 b) * christoffel M x b i1 j2 := by
      have h0 : ∑ a, M x a j1 * curvature M x a i1 i2 j2 =
          ∑ a, M x j1 a * curvature M x a i1 i2 j2 :=
        Finset.sum_congr rfl fun a _ => by rw [hM_symm a j1]
      rw [h0]
      simp only [curvature, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun a b => M x j1 a * (christoffel M x a i1 b * christoffel M x b i2 j2))]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun a b => M x j1 a * (christoffel M x a i2 b * christoffel M x b i1 j2))]
      simp only [mul_assoc]
      ring
    rw [h1, hprod_deriv i1 i2 j2 j1, hprod_deriv i2 i1 j2 j1]
    simp_rw [sum_metric_mul_christoffel M hux j1 i1 _, sum_metric_mul_christoffel M hux j1 i2 _]
    ring
  have hlin :
      coordinateDerivative i1 (fun y => christoffelLower M y j1 i2 j2) x -
        coordinateDerivative i2 (fun y => christoffelLower M y j1 i1 j2) x =
      (1 / 2 : ℝ) *
        (coordinateDerivative i1 (fun y => coordinateDerivative j2 (fun z => M z i2 j1) y) x +
         coordinateDerivative i2 (fun y => coordinateDerivative j1 (fun z => M z i1 j2) y) x -
         coordinateDerivative i1 (fun y => coordinateDerivative j1 (fun z => M z i2 j2) y) x -
         coordinateDerivative i2 (fun y => coordinateDerivative j2 (fun z => M z i1 j1) y) x) := by
    unfold christoffelLower
    have hd (u r s : Fin n) := coordDeriv_differentiableAt u (hsmooth r s)
    rw [coordDeriv_const_mul i1 _ (((hd i2 j2 j1).fun_add (hd j2 i2 j1)).fun_sub (hd j1 i2 j2)),
      coordDeriv_sub i1 ((hd i2 j2 j1).fun_add (hd j2 i2 j1)) (hd j1 i2 j2),
      coordDeriv_add i1 (hd i2 j2 j1) (hd j2 i2 j1),
      coordDeriv_const_mul i2 _ (((hd i1 j2 j1).fun_add (hd j2 i1 j1)).fun_sub (hd j1 i1 j2)),
      coordDeriv_sub i2 ((hd i1 j2 j1).fun_add (hd j2 i1 j1)) (hd j1 i1 j2),
      coordDeriv_add i2 (hd i1 j2 j1) (hd j2 i1 j1),
      coordDeriv_comm i1 i2 (hsmooth j2 j1)]
    ring
  have hquad (u v r s : Fin n) :
      ∑ a, christoffelLower M x a u v * christoffel M x a r s =
        ∑ a, ∑ b, (M x)⁻¹ a b * christoffelLower M x a u v * christoffelLower M x b r s := by
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold christoffel christoffelLower
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hcurv_expand, hlin, hquad i2 j1 i1 j2, hquad i1 j1 i2 j2]

private lemma lowered_curvature_pair_symm {n : ℕ}
    (M : Model n → Matrix (Fin n) (Fin n) ℝ) {x : Model n}
    (hsmooth : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x)
    (hsymm : ∀ᶠ y in 𝓝 x, (M y)ᵀ = M y)
    (hu : ∀ᶠ y in 𝓝 x, IsUnit (M y).det)
    (i1 i2 j1 j2 : Fin n) :
    ∑ a, M x a j1 * curvature M x a i1 i2 j2 =
      ∑ a, M x a i1 * curvature M x a j1 j2 i2 := by
  rw [lowered_curvature_formula M hsmooth hsymm hu i1 i2 j1 j2,
      lowered_curvature_formula M hsmooth hsymm hu j1 j2 i1 i2]
  have hux : IsUnit (M x).det := hu.self_of_nhds
  have hsymmx : (M x)ᵀ = M x := hsymm.self_of_nhds
  have hinv_symm (a b : Fin n) : (M x)⁻¹ a b = (M x)⁻¹ b a := by
    have htr : ((M x)⁻¹)ᵀ = (M x)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hsymmx]
    have := congrFun (congrFun htr b) a
    simpa [Matrix.transpose_apply] using this
  have hM_ev (r s : Fin n) : (fun z => M z r s) =ᶠ[𝓝 x] (fun z => M z s r) :=
    hsymm.mono fun z hz => by
      have := congrFun (congrFun hz s) r
      simpa [Matrix.transpose_apply] using this
  have hdd (u v r s : Fin n) :
      coordinateDerivative u (fun y => coordinateDerivative v (fun z => M z r s) y) x =
        coordinateDerivative v (fun y => coordinateDerivative u (fun z => M z s r) y) x := by
    have h1 : (fun y => coordinateDerivative v (fun z => M z r s) y) =ᶠ[𝓝 x]
        (fun y => coordinateDerivative v (fun z => M z s r) y) := by
      filter_upwards [(eventually_eventually_nhds.mpr (hM_ev r s))] with y hy
      exact coordDeriv_congr_nhds v hy
    rw [coordDeriv_congr_nhds u h1, coordDeriv_comm u v (hsmooth s r)]
  congr 1
  · congr 1
    rw [hdd i1 j2 i2 j1, hdd i2 j1 i1 j2, hdd i1 j1 i2 j2, hdd i2 j2 i1 j1]
    ring
  · congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hinv_symm b a, christoffelLower_symm M hsymm b i2 j1,
        christoffelLower_symm M hsymm a i1 j2]
      ring
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [christoffelLower_symm M hsymm a i1 j1, christoffelLower_symm M hsymm b i2 j2]

private lemma chartMetric_symm (g : SmoothMetric 6 Sphere6) (p : Sphere6) (y : Model 6) :
    (chartMetric g p y)ᵀ = chartMetric g p y := by
  ext i j
  simp only [chartMetric]
  exact g.symm _ _ _

private lemma chartMetric_isUnit_det (g : SmoothMetric 6 Sphere6) (p : Sphere6)
    {y : Model 6} (hy : y ∈ (chartAt (Model 6) p).target) :
    IsUnit (chartMetric g p y).det := by
  set c := chartAt (Model 6) p
  set inv := c.symm
  have hinv_mem : inv y ∈ c.source := c.map_target hy
  have hinv_mdiff : MDifferentiableAt (𝓡 6) (𝓡 6) inv y :=
    ((contMDiffOn_chart_symm (I := 𝓡 6) (n := ∞) (x := p) y hy).contMDiffAt
      (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc_mdiff : MDifferentiableAt (𝓡 6) (𝓡 6) c (inv y) :=
    ((contMDiffOn_chart (I := 𝓡 6) (n := ∞) (x := p) (inv y) hinv_mem).contMDiffAt
      (c.open_source.mem_nhds hinv_mem)).mdifferentiableAt (by simp)
  have hcomp_ev : (c ∘ inv) =ᶠ[𝓝 y] id := by
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact c.right_inv hz
  have hcomp_deriv :
      (mfderiv (𝓡 6) (𝓡 6) c (inv y)).comp (mfderiv (𝓡 6) (𝓡 6) inv y) =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 6) y) := by
    rw [← mfderiv_comp y hc_mdiff hinv_mdiff, hcomp_ev.mfderiv_eq, mfderiv_id]
  have hD_inj : Function.Injective (mfderiv (𝓡 6) (𝓡 6) inv y) := by
    intro u v huv
    have h1 : (mfderiv (𝓡 6) (𝓡 6) c (inv y) ∘L mfderiv (𝓡 6) (𝓡 6) inv y) u =
        (mfderiv (𝓡 6) (𝓡 6) c (inv y) ∘L mfderiv (𝓡 6) (𝓡 6) inv y) v :=
      congrArg (mfderiv (𝓡 6) (𝓡 6) c (inv y)) huv
    rw [hcomp_deriv] at h1
    exact h1
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  set D := mfderiv (𝓡 6) (𝓡 6) inv y
  set w : Model 6 := ∑ j : Fin 6, v j • EuclideanSpace.single j (1 : ℝ)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    ext j
    have h0 : w.ofLp j = 0 := congrFun (congrArg WithLp.ofLp hw0) j
    have hwj : w.ofLp j = v j := by
      simp [w, Pi.single_apply]
    rw [← hwj, h0]
    rfl
  have hDw_ne : D w ≠ 0 := by
    intro h0
    exact hw_ne (hD_inj (h0.trans (map_zero D).symm))
  have hpos : 0 < g.inner (inv y) (D w) (D w) := g.pos (inv y) (D w) hDw_ne
  have hquad : g.inner (inv y) (D w) (D w) = v ⬝ᵥ (chartMetric g p y *ᵥ v) := by
    have hDw : D w = ∑ j : Fin 6, v j • D (EuclideanSpace.single j (1 : ℝ)) :=
      (map_sum D (fun j => v j • (EuclideanSpace.single j (1 : ℝ) : TangentSpace (𝓡 6) y))
        Finset.univ).trans (Finset.sum_congr rfl fun j _ => map_smul D (v j) _)
    rw [hDw, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, map_sum]
    simp only [dotProduct, Matrix.mulVec, chartMetric, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [D, inv]
    rw [g.symm]
    ring
  rw [hv_zero, dotProduct_zero] at hquad
  linarith

private lemma chartMetric_contDiffAt (g : SmoothMetric 6 Sphere6) (p : Sphere6)
    (i j : Fin 6) :
    ContDiffAt ℝ 2 (fun y => chartMetric g p y i j) ((chartAt (Model 6) p) p) := by
  set c := chartAt (Model 6) p
  set inv := c.symm
  set x := c p
  have hx : x ∈ c.target := c.map_source (mem_chart_source (Model 6) p)
  have hinv_on : ContMDiffOn (𝓡 6) (𝓡 6) ∞ inv c.target :=
    contMDiffOn_chart_symm (I := 𝓡 6) (n := ∞) (x := p)
  have htm : ContMDiffOn (𝓡 6).tangent (𝓡 6).tangent ∞
      (tangentMapWithin (𝓡 6) (𝓡 6) inv c.target)
      (Bundle.TotalSpace.proj ⁻¹' c.target) :=
    hinv_on.contMDiffOn_tangentMapWithin (by simp) c.open_target.uniqueMDiffOn
  have hvec (k : Fin 6) :
      ContMDiffAt (𝓡 6) (𝓡 6).tangent ∞
        (fun y => (⟨inv y, mfderiv (𝓡 6) (𝓡 6) inv y (EuclideanSpace.single k (1 : ℝ))⟩ :
          TangentBundle (𝓡 6) Sphere6)) x := by
    let e : Model 6 := EuclideanSpace.single k (1 : ℝ)
    let sec : Model 6 → TangentBundle (𝓡 6) (Model 6) := fun y => ⟨y, e⟩
    have hsec : ContMDiffAt (𝓡 6) (𝓡 6).tangent ∞ sec x :=
      (Bundle.contMDiffAt_section (IB := 𝓡 6) (E := TangentSpace (𝓡 6) (M := Model 6))
        (s := fun _ => e) x).mpr (by simpa using (contMDiffAt_const (I := 𝓡 6) (I' := 𝓘(ℝ, Model 6)) (c := e)))
    have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' c.target : Set (TangentBundle (𝓡 6) (Model 6))) :=
      c.open_target.preimage (FiberBundle.continuous_proj (Model 6) (TangentSpace (𝓡 6)))
    have hp₀ : sec x ∈ (Bundle.TotalSpace.proj ⁻¹' c.target : Set (TangentBundle (𝓡 6) (Model 6))) := hx
    have htm_at : ContMDiffAt (𝓡 6).tangent (𝓡 6).tangent ∞
        (tangentMapWithin (𝓡 6) (𝓡 6) inv c.target) (sec x) :=
      (htm (sec x) hp₀).contMDiffAt (hopen.mem_nhds hp₀)
    have hcomp := htm_at.comp x hsec
    have hev : (fun y => tangentMapWithin (𝓡 6) (𝓡 6) inv c.target (sec y)) =ᶠ[𝓝 x]
        (fun y => (⟨inv y, mfderiv (𝓡 6) (𝓡 6) inv y e⟩ : TangentBundle (𝓡 6) Sphere6)) := by
      filter_upwards [c.open_target.mem_nhds hx] with y hy
      change (⟨inv y, mfderivWithin (𝓡 6) (𝓡 6) inv c.target y e⟩ : TangentBundle (𝓡 6) Sphere6) = _
      rw [mfderivWithin_eq_mfderiv (c.open_target.uniqueMDiffWithinAt hy)
        ((hinv_on y hy).contMDiffAt (c.open_target.mem_nhds hy) |>.mdifferentiableAt (by simp))]
    exact hcomp.congr_of_eventuallyEq hev.symm
  have hinv_at : ContMDiffAt (𝓡 6) (𝓡 6) ∞ inv x :=
    (hinv_on x hx).contMDiffAt (c.open_target.mem_nhds hx)
  have hpair : ContMDiffAt (𝓡 6) ((𝓡 6).prod 𝓘(ℝ)) ∞
      (fun y => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial Sphere6 ℝ) (inv y)
        (chartMetric g p y i j)) x := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := Model 6) (F₂ := Model 6)
    · exact g.contMDiff.contMDiffAt.comp x hinv_at
    · exact hvec i
    · exact hvec j
  have hcmd : ContMDiffAt (𝓡 6) 𝓘(ℝ) ∞ (fun y => chartMetric g p y i j) x :=
    (Bundle.contMDiffAt_totalSpace.mp hpair).2
  exact (contMDiffAt_iff_contDiffAt.mp hcmd).of_le (WithTop.coe_le_coe.mpr le_top)

private lemma main_H1 : OMA.R_mo_373437_R2.H1 := by
  intro g p
  ext i j
  simp only [curvatureForm]
  set c := chartAt (Model 6) p
  set x := c p
  have hx : x ∈ c.target := c.map_source (mem_chart_source (Model 6) p)
  have hsmooth : ∀ r s, ContDiffAt ℝ 2 (fun y => chartMetric g p y r s) x :=
    fun r s => chartMetric_contDiffAt g p r s
  have hsymm : ∀ᶠ y in 𝓝 x, (chartMetric g p y)ᵀ = chartMetric g p y :=
    Eventually.of_forall (chartMetric_symm g p)
  have hu : ∀ᶠ y in 𝓝 x, IsUnit (chartMetric g p y).det :=
    Filter.eventually_of_mem (c.open_target.mem_nhds hx) fun y hy => chartMetric_isUnit_det g p hy
  exact lowered_curvature_pair_symm (chartMetric g p) hsmooth hsymm hu
    j.val.1 j.val.2 i.val.1 i.val.2

end OMA_mo_373437_R2_H1

theorem OMA.solution : OMA.R_mo_373437_R2.H1 :=
  OMA_mo_373437_R2_H1.main_H1
