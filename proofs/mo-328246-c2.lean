import OMAStatements.S_mo_328246_c2

open OMA.S_mo_328246_c2
open scoped ComplexOrder Matrix

namespace OMA.Proof_mo_328246_c2

noncomputable section

/-! ### Section 1: Wirtinger Calculus on `Fin n → ℂ` -/

lemma dHol_congr {n : ℕ} {j : Fin n} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (h : f =ᶠ[nhds z] g) : dHol j f z = dHol j g z := by
  simp only [dHol, h.fderiv_eq]

lemma dBar_congr {n : ℕ} {j : Fin n} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (h : f =ᶠ[nhds z] g) : dBar j f z = dBar j g z := by
  simp only [dBar, h.fderiv_eq]

lemma dHol_const {n : ℕ} (j : Fin n) (c : ℂ) (z : Fin n → ℂ) :
    dHol j (fun _ => c) z = 0 := by
  simp [dHol]

lemma dBar_const {n : ℕ} (j : Fin n) (c : ℂ) (z : Fin n → ℂ) :
    dBar j (fun _ => c) z = 0 := by
  simp [dBar]

lemma dHol_add {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dHol j (fun w => f w + g w) z = dHol j f z + dHol j g z := by
  have h : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z := fderiv_fun_add hf hg
  simp only [dHol, h, ContinuousLinearMap.coe_add', Pi.add_apply]
  ring

lemma dBar_add {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dBar j (fun w => f w + g w) z = dBar j f z + dBar j g z := by
  have h : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z := fderiv_fun_add hf hg
  simp only [dBar, h, ContinuousLinearMap.coe_add', Pi.add_apply]
  ring

lemma dHol_sub {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dHol j (fun w => f w - g w) z = dHol j f z - dHol j g z := by
  have h : fderiv ℝ (fun w => f w - g w) z = fderiv ℝ f z - fderiv ℝ g z := fderiv_fun_sub hf hg
  simp only [dHol, h, ContinuousLinearMap.coe_sub', Pi.sub_apply]
  ring

lemma dBar_sub {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dBar j (fun w => f w - g w) z = dBar j f z - dBar j g z := by
  have h : fderiv ℝ (fun w => f w - g w) z = fderiv ℝ f z - fderiv ℝ g z := fderiv_fun_sub hf hg
  simp only [dBar, h, ContinuousLinearMap.coe_sub', Pi.sub_apply]
  ring

lemma dHol_neg {n : ℕ} (j : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    dHol j (fun w => -f w) z = -dHol j f z := by
  have h : fderiv ℝ (fun w => -f w) z = -fderiv ℝ f z := fderiv_fun_neg
  simp only [dHol, h, ContinuousLinearMap.coe_neg', Pi.neg_apply]
  ring

lemma dBar_neg {n : ℕ} (j : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    dBar j (fun w => -f w) z = -dBar j f z := by
  have h : fderiv ℝ (fun w => -f w) z = -fderiv ℝ f z := fderiv_fun_neg
  simp only [dBar, h, ContinuousLinearMap.coe_neg', Pi.neg_apply]
  ring

lemma dHol_const_mul {n : ℕ} (j : Fin n) (c : ℂ) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    dHol j (fun w => c * f w) z = c * dHol j f z := by
  have h : fderiv ℝ (fun w => c * f w) z = c • fderiv ℝ f z := fderiv_const_mul hf c
  simp only [dHol, h, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  ring

lemma dBar_const_mul {n : ℕ} (j : Fin n) (c : ℂ) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    dBar j (fun w => c * f w) z = c * dBar j f z := by
  have h : fderiv ℝ (fun w => c * f w) z = c • fderiv ℝ f z := fderiv_const_mul hf c
  simp only [dBar, h, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  ring

lemma dHol_mul {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dHol j (fun w => f w * g w) z = dHol j f z * g z + f z * dHol j g z := by
  have h : fderiv ℝ (fun w => f w * g w) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    fderiv_fun_mul hf hg
  simp only [dHol, h, ContinuousLinearMap.coe_add', ContinuousLinearMap.coe_smul',
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma dBar_mul {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dBar j (fun w => f w * g w) z = dBar j f z * g z + f z * dBar j g z := by
  have h : fderiv ℝ (fun w => f w * g w) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    fderiv_fun_mul hf hg
  simp only [dBar, h, ContinuousLinearMap.coe_add', ContinuousLinearMap.coe_smul',
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma dHol_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (j : Fin n)
    {F : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    dHol j (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, dHol j (F i) z := by
  have h := fderiv_fun_sum hF
  simp only [dHol, h, ContinuousLinearMap.coe_sum', Finset.sum_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

lemma dBar_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (j : Fin n)
    {F : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    dBar j (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, dBar j (F i) z := by
  have h := fderiv_fun_sum hF
  simp only [dBar, h, ContinuousLinearMap.coe_sum', Finset.sum_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]

lemma fderiv_conj {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (v : Fin n → ℂ) :
    fderiv ℝ (fun w => starRingEnd ℂ (f w)) z v = starRingEnd ℂ (fderiv ℝ f z v) := by
  have hc : HasFDerivAt (fun w => Complex.conjCLE (f w))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt
  have heq : (fun w => starRingEnd ℂ (f w)) = (fun w => Complex.conjCLE (f w)) := rfl
  rw [heq, hc.fderiv]
  rfl

lemma star_dHol {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    starRingEnd ℂ (dHol j f z) = dBar j (fun w => starRingEnd ℂ (f w)) z := by
  simp only [dHol, dBar, map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I,
    fderiv_conj hf]
  ring

lemma star_dBar {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    starRingEnd ℂ (dBar j f z) = dHol j (fun w => starRingEnd ℂ (f w)) z := by
  simp only [dHol, dBar, map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_I,
    fderiv_conj hf]
  ring

lemma contDiffAt_fderiv_eval {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f z) (v : Fin n → ℂ) :
    ContDiffAt ℝ (m : ℕ) (fun w => fderiv ℝ f w v) z := by
  have h1 : ContDiffAt ℝ (m : ℕ) (fderiv ℝ f) z := by
    apply hf.fderiv_right
    exact_mod_cast le_rfl
  exact (ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp z h1

lemma contDiffAt_dHol {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f z) :
    ContDiffAt ℝ (m : ℕ) (dHol j f) z := by
  unfold dHol
  exact contDiffAt_const.mul
    ((contDiffAt_fderiv_eval hf _).sub (contDiffAt_const.mul (contDiffAt_fderiv_eval hf _)))

lemma contDiffAt_dBar {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f z) :
    ContDiffAt ℝ (m : ℕ) (dBar j f) z := by
  unfold dBar
  exact contDiffAt_const.mul
    ((contDiffAt_fderiv_eval hf _).add (contDiffAt_const.mul (contDiffAt_fderiv_eval hf _)))

lemma fderiv_eval_symm {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (u v : Fin n → ℂ) :
    fderiv ℝ (fun w => fderiv ℝ f w u) z v = fderiv ℝ (fun w => fderiv ℝ f w v) z u := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun w => fderiv ℝ f w u)
      ((fderiv ℝ f z).comp (0 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) +
        (fderiv ℝ (fderiv ℝ f) z).flip u) z :=
    hfd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have h2 : HasFDerivAt (fun w => fderiv ℝ f w v)
      ((fderiv ℝ f z).comp (0 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) +
        (fderiv ℝ (fderiv ℝ f) z).flip v) z :=
    hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  rw [h1.fderiv, h2.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  exact hsymm.eq v u

lemma dHol_dHol_comm {n : ℕ} (i j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    dHol i (dHol j f) z = dHol j (dHol i f) z := by
  have hd : ∀ v, DifferentiableAt ℝ (fun w => fderiv ℝ f w v) z := fun v =>
    (contDiffAt_fderiv_eval (m := 1) hf v).differentiableAt (by norm_num)
  have expand : ∀ a b, dHol a (dHol b f) z =
      ((1 : ℂ) / 4) * (
        fderiv ℝ (fun w => fderiv ℝ f w (Pi.single b 1)) z (Pi.single a 1)
        - Complex.I * fderiv ℝ (fun w => fderiv ℝ f w (Pi.single b Complex.I)) z (Pi.single a 1)
        - Complex.I * fderiv ℝ (fun w => fderiv ℝ f w (Pi.single b 1)) z (Pi.single a Complex.I)
        - fderiv ℝ (fun w => fderiv ℝ f w (Pi.single b Complex.I)) z (Pi.single a Complex.I)) := by
    intro a b
    change dHol a (fun w => ((1 : ℂ) / 2) *
      (fderiv ℝ f w (Pi.single b 1) - Complex.I * fderiv ℝ f w (Pi.single b Complex.I))) z = _
    rw [dHol_const_mul a ((1 : ℂ) / 2) ((hd _).fun_sub ((hd _).const_mul _))]
    rw [dHol_sub a (hd _) ((hd _).const_mul _)]
    rw [dHol_const_mul a Complex.I (hd _)]
    simp only [dHol]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 : ℂ) / 4) * fderiv ℝ (fun w => fderiv ℝ f w (Pi.single b Complex.I)) z
      (Pi.single a Complex.I) * hI
  rw [expand i j, expand j i]
  rw [fderiv_eval_symm hf (Pi.single j 1) (Pi.single i 1),
      fderiv_eval_symm hf (Pi.single j Complex.I) (Pi.single i 1),
      fderiv_eval_symm hf (Pi.single j 1) (Pi.single i Complex.I),
      fderiv_eval_symm hf (Pi.single j Complex.I) (Pi.single i Complex.I)]
  ring

lemma dHol_dBar_comm {n : ℕ} (i j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    dHol i (dBar j f) z = dBar j (dHol i f) z := by
  have hd : ∀ v, DifferentiableAt ℝ (fun w => fderiv ℝ f w v) z := fun v =>
    (contDiffAt_fderiv_eval (m := 1) hf v).differentiableAt (by norm_num)
  have hL : dHol i (dBar j f) z =
      ((1 : ℂ) / 4) * (
        fderiv ℝ (fun w => fderiv ℝ f w (Pi.single j 1)) z (Pi.single i 1)
        + Complex.I * fderiv ℝ (fun w => fderiv ℝ f w (Pi.single j Complex.I)) z (Pi.single i 1)
        - Complex.I * fderiv ℝ (fun w => fderiv ℝ f w (Pi.single j 1)) z (Pi.single i Complex.I)
        + fderiv ℝ (fun w => fderiv ℝ f w (Pi.single j Complex.I)) z (Pi.single i Complex.I)) := by
    change dHol i (fun w => ((1 : ℂ) / 2) *
      (fderiv ℝ f w (Pi.single j 1) + Complex.I * fderiv ℝ f w (Pi.single j Complex.I))) z = _
    rw [dHol_const_mul i ((1 : ℂ) / 2) ((hd _).fun_add ((hd _).const_mul _))]
    rw [dHol_add i (hd _) ((hd _).const_mul _)]
    rw [dHol_const_mul i Complex.I (hd _)]
    simp only [dHol]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((1 : ℂ) / 4) * fderiv ℝ (fun w => fderiv ℝ f w (Pi.single j Complex.I)) z
      (Pi.single i Complex.I) * hI
  have hR : dBar j (dHol i f) z =
      ((1 : ℂ) / 4) * (
        fderiv ℝ (fun w => fderiv ℝ f w (Pi.single i 1)) z (Pi.single j 1)
        - Complex.I * fderiv ℝ (fun w => fderiv ℝ f w (Pi.single i Complex.I)) z (Pi.single j 1)
        + Complex.I * fderiv ℝ (fun w => fderiv ℝ f w (Pi.single i 1)) z (Pi.single j Complex.I)
        + fderiv ℝ (fun w => fderiv ℝ f w (Pi.single i Complex.I)) z (Pi.single j Complex.I)) := by
    change dBar j (fun w => ((1 : ℂ) / 2) *
      (fderiv ℝ f w (Pi.single i 1) - Complex.I * fderiv ℝ f w (Pi.single i Complex.I))) z = _
    rw [dBar_const_mul j ((1 : ℂ) / 2) ((hd _).fun_sub ((hd _).const_mul _))]
    rw [dBar_sub j (hd _) ((hd _).const_mul _)]
    rw [dBar_const_mul j Complex.I (hd _)]
    simp only [dBar]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((1 : ℂ) / 4) * fderiv ℝ (fun w => fderiv ℝ f w (Pi.single i Complex.I)) z
      (Pi.single j Complex.I) * hI
  rw [hL, hR]
  rw [fderiv_eval_symm hf (Pi.single j 1) (Pi.single i 1),
      fderiv_eval_symm hf (Pi.single j Complex.I) (Pi.single i 1),
      fderiv_eval_symm hf (Pi.single j 1) (Pi.single i Complex.I),
      fderiv_eval_symm hf (Pi.single j Complex.I) (Pi.single i Complex.I)]
  ring

lemma dBar_dBar_comm {n : ℕ} (i j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    dBar i (dBar j f) z = dBar j (dBar i f) z := by
  have h1 : ContDiffAt ℝ 2 (fun w => starRingEnd ℂ (f w)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z hf
  have h2 := congrArg (starRingEnd ℂ) (dHol_dHol_comm i j h1)
  have hd_conj : ∀ k, (fun w => starRingEnd ℂ (dHol k (fun w' => starRingEnd ℂ (f w')) w))
      =ᶠ[nhds z] dBar k f := by
    intro k
    filter_upwards [hf.eventually (by simp)] with w hw
    have hdw : DifferentiableAt ℝ (fun w' => starRingEnd ℂ (f w')) w :=
      (Complex.conjCLE.contDiff.contDiffAt.comp w hw).differentiableAt (by norm_num)
    rw [star_dHol k hdw]
    simp
  have hd_i : DifferentiableAt ℝ (dHol j (fun w => starRingEnd ℂ (f w))) z :=
    (contDiffAt_dHol (m := 1) j h1).differentiableAt (by norm_num)
  have hd_j : DifferentiableAt ℝ (dHol i (fun w => starRingEnd ℂ (f w))) z :=
    (contDiffAt_dHol (m := 1) i h1).differentiableAt (by norm_num)
  rw [star_dHol i hd_i, star_dHol j hd_j] at h2
  rw [← dBar_congr (hd_conj j), ← dBar_congr (hd_conj i)]
  exact h2

lemma dHol_coord {n : ℕ} (i j : Fin n) (z : Fin n → ℂ) :
    dHol i (fun w => w j) z = if i = j then 1 else 0 := by
  have hf : fderiv ℝ (fun w : Fin n → ℂ => w j) z = ContinuousLinearMap.proj (R := ℝ) j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt.fderiv
  simp only [dHol, hf, ContinuousLinearMap.proj_apply]
  by_cases h : i = j
  · subst h; simp [Pi.single_eq_same]; norm_num
  · simp [h]

lemma dBar_coord {n : ℕ} (i j : Fin n) (z : Fin n → ℂ) :
    dBar i (fun w => w j) z = 0 := by
  have hf : fderiv ℝ (fun w : Fin n → ℂ => w j) z = ContinuousLinearMap.proj (R := ℝ) j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt.fderiv
  simp only [dBar, hf, ContinuousLinearMap.proj_apply]
  by_cases h : i = j
  · subst h; simp [Pi.single_eq_same]
  · simp [h]

lemma dHol_conj_coord {n : ℕ} (i j : Fin n) (z : Fin n → ℂ) :
    dHol i (fun w => starRingEnd ℂ (w j)) z = 0 := by
  have hd : DifferentiableAt ℝ (fun w : Fin n → ℂ => w j) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).differentiableAt
  rw [← star_dBar i hd, dBar_coord, map_zero]

lemma dBar_conj_coord {n : ℕ} (i j : Fin n) (z : Fin n → ℂ) :
    dBar i (fun w => starRingEnd ℂ (w j)) z = if i = j then 1 else 0 := by
  have hd : DifferentiableAt ℝ (fun w : Fin n → ℂ => w j) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).differentiableAt
  rw [← star_dHol i hd, dHol_coord]
  split_ifs <;> simp

lemma dHol_inv {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    dHol j (fun w => (f w)⁻¹) z = -(f z)⁻¹ ^ 2 * dHol j f z := by
  have hinv : DifferentiableAt ℝ (fun w => (f w)⁻¹) z := hf.inv hfz
  have hprod : (fun w => f w * (f w)⁻¹) =ᶠ[nhds z] (fun _ => (1 : ℂ)) := by
    filter_upwards [hf.continuousAt.eventually_ne hfz] with w hw
    exact mul_inv_cancel₀ hw
  have h0 : dHol j (fun w => f w * (f w)⁻¹) z = 0 := by
    rw [dHol_congr hprod, dHol_const]
  rw [dHol_mul j hf hinv] at h0
  have h1 : f z * dHol j (fun w => (f w)⁻¹) z = -(dHol j f z * (f z)⁻¹) := eq_neg_of_add_eq_zero_right h0
  calc dHol j (fun w => (f w)⁻¹) z
      = (f z)⁻¹ * (f z * dHol j (fun w => (f w)⁻¹) z) := by field_simp
    _ = (f z)⁻¹ * -(dHol j f z * (f z)⁻¹) := by rw [h1]
    _ = -(f z)⁻¹ ^ 2 * dHol j f z := by ring

lemma dBar_inv {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    dBar j (fun w => (f w)⁻¹) z = -(f z)⁻¹ ^ 2 * dBar j f z := by
  have hinv : DifferentiableAt ℝ (fun w => (f w)⁻¹) z := hf.inv hfz
  have hprod : (fun w => f w * (f w)⁻¹) =ᶠ[nhds z] (fun _ => (1 : ℂ)) := by
    filter_upwards [hf.continuousAt.eventually_ne hfz] with w hw
    exact mul_inv_cancel₀ hw
  have h0 : dBar j (fun w => f w * (f w)⁻¹) z = 0 := by
    rw [dBar_congr hprod, dBar_const]
  rw [dBar_mul j hf hinv] at h0
  have h1 : f z * dBar j (fun w => (f w)⁻¹) z = -(dBar j f z * (f z)⁻¹) := eq_neg_of_add_eq_zero_right h0
  calc dBar j (fun w => (f w)⁻¹) z
      = (f z)⁻¹ * (f z * dBar j (fun w => (f w)⁻¹) z) := by field_simp
    _ = (f z)⁻¹ * -(dBar j f z * (f z)⁻¹) := by rw [h1]
    _ = -(f z)⁻¹ ^ 2 * dBar j f z := by ring

lemma star_dHol_ofReal {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    starRingEnd ℂ (dHol j (fun w => (f w : ℂ)) z) = dBar j (fun w => (f w : ℂ)) z := by
  have hfc : DifferentiableAt ℝ (fun w => (f w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hf
  rw [star_dHol j hfc]
  simp

lemma star_dBar_ofReal {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    starRingEnd ℂ (dBar j (fun w => (f w : ℂ)) z) = dHol j (fun w => (f w : ℂ)) z := by
  have hfc : DifferentiableAt ℝ (fun w => (f w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hf
  rw [star_dBar j hfc]
  simp

/-! ### Section 2: Hermitian Positive-Definite Matrices and Simultaneous Diagonalization -/

lemma hermitian_quad_im_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (v : Fin n → ℂ) :
    (dotProduct (star v) (A.mulVec v)).im = 0 := by
  have hconj : starRingEnd ℂ (dotProduct (star v) (A.mulVec v)) = dotProduct (star v) (A.mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Finset.mul_sum, Pi.star_apply,
      Complex.star_def, starRingEnd_self_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : starRingEnd ℂ (A j i) = A i j := by
      have := congrFun (congrFun hA i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

lemma isPosDefHermitian_iff_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    IsPosDefHermitian A ↔ A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hpos⟩
    refine ⟨hH, fun v hv => ?_⟩
    rw [Complex.pos_iff]
    exact ⟨hpos v hv, (hermitian_quad_im_eq_zero hH v).symm⟩
  · rintro ⟨hH, hpos⟩
    refine ⟨hH, fun v hv => ?_⟩
    exact (Complex.pos_iff.mp (hpos hv)).1

lemma matrix_inv_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ = 1 := by
  rw [← Matrix.one_mul (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹, Matrix.mul_nonsing_inv 1 (by simp)]

lemma posDef_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsPosDefHermitian A) :
    A.det ≠ 0 := by
  have hP := isPosDefHermitian_iff_posDef.mp hA
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hP.isUnit).ne_zero

lemma posDef_mul_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsPosDefHermitian A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hA))

lemma posDef_inv_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsPosDefHermitian A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hA))

lemma posDef_inv_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsPosDefHermitian A) :
    A⁻¹.IsHermitian :=
  (isPosDefHermitian_iff_posDef.mp hA).inv.isHermitian

lemma isHermitian_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (i j : Fin n) :
    starRingEnd ℂ (A j i) = A i j := by
  have := congrFun (congrFun hA i) j
  simpa [Matrix.conjTranspose_apply] using this

/-- Simultaneous diagonalization of a Hermitian positive-definite matrix `g` and a Hermitian
matrix `h` in conjugated form matching Kähler index contractions. -/
lemma simultaneous_diag {n : ℕ} {g h : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsPosDefHermitian g) (hh : h.IsHermitian) :
    ∃ (P Q : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ k l, g k l = ∑ c : Fin n, Q c k * starRingEnd ℂ (Q c l)) ∧
      (∀ j i, g⁻¹ j i = ∑ a : Fin n, starRingEnd ℂ (P j a) * P i a) ∧
      (∀ k l, h k l = ∑ c : Fin n, (μ c : ℂ) * Q c k * starRingEnd ℂ (Q c l)) ∧
      (∀ j i, raiseRicci g⁻¹ h j i =
        ∑ a : Fin n, (μ a : ℂ) * starRingEnd ℂ (P j a) * P i a) ∧
      (∀ a : Fin n, ∃ v : Fin n → ℂ,
        (dotProduct (star v) (g.mulVec v)).re = 1 ∧
        (dotProduct (star v) (h.mulVec v)).re = μ a) := by
  have hgP := isPosDefHermitian_iff_posDef.mp hg
  have hgH := hg.1
  let U : Matrix (Fin n) (Fin n) ℂ := hgH.eigenvectorUnitary.1
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hgH.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hgH.eigenvectorUnitary.2
  let lam : Fin n → ℝ := hgH.eigenvalues
  have hlam : ∀ i, 0 < lam i := hgP.eigenvalues_pos
  have hg_spec : g = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have hs := hgH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    exact hs
  let Dsqrt : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ))
  have hDs_H : Dsqrtᴴ = Dsqrt := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Dsqrt]
    · simp [Dsqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hDi_H : Dinvᴴ = Dinv := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Dinv]
    · simp [Dinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hDs_sq : Dsqrt * Dsqrt = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    exact_mod_cast Real.mul_self_sqrt (le_of_lt (hlam i))
  have hDs_Di : Dsqrt * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact_mod_cast mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hlam i))
    · simp [hij]
  have hDi_Ds : Dinv * Dsqrt = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact_mod_cast inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hlam i))
    · simp [hij]
  let S : Matrix (Fin n) (Fin n) ℂ := U * Dsqrt * Uᴴ
  let Sinv : Matrix (Fin n) (Fin n) ℂ := U * Dinv * Uᴴ
  have hSH : Sᴴ = S := by
    simp [S, Matrix.conjTranspose_mul, hDs_H, Matrix.mul_assoc]
  have hSinvH : Sinvᴴ = Sinv := by
    simp [Sinv, Matrix.conjTranspose_mul, hDi_H, Matrix.mul_assoc]
  have hSS : S * S = g := by
    calc S * S = U * Dsqrt * (Uᴴ * U) * Dsqrt * Uᴴ := by simp [S, Matrix.mul_assoc]
      _ = U * (Dsqrt * Dsqrt) * Uᴴ := by rw [hU'U]; simp [Matrix.mul_assoc]
      _ = g := by rw [hDs_sq, hg_spec]
  have hSSinv : S * Sinv = 1 := by
    calc S * Sinv = U * Dsqrt * (Uᴴ * U) * Dinv * Uᴴ := by simp [S, Sinv, Matrix.mul_assoc]
      _ = U * (Dsqrt * Dinv) * Uᴴ := by rw [hU'U]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hDs_Di, Matrix.mul_one, hUU]
  have hSinvS : Sinv * S = 1 := by
    calc Sinv * S = U * Dinv * (Uᴴ * U) * Dsqrt * Uᴴ := by simp [S, Sinv, Matrix.mul_assoc]
      _ = U * (Dinv * Dsqrt) * Uᴴ := by rw [hU'U]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hDi_Ds, Matrix.mul_one, hUU]
  have hSinv_sq : Sinv * Sinv = g⁻¹ := by
    have hmul : g * (Sinv * Sinv) = 1 := by
      calc g * (Sinv * Sinv) = S * (S * Sinv) * Sinv := by rw [← hSS]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hSSinv, Matrix.mul_one, hSSinv]
    calc Sinv * Sinv = (g⁻¹ * g) * (Sinv * Sinv) := by rw [posDef_inv_mul hg, Matrix.one_mul]
      _ = g⁻¹ * (g * (Sinv * Sinv)) := by rw [Matrix.mul_assoc]
      _ = g⁻¹ := by rw [hmul, Matrix.mul_one]
  let Htilde : Matrix (Fin n) (Fin n) ℂ := Sinv * h * Sinv
  have hHtH : Htilde.IsHermitian := by
    show Htildeᴴ = Htilde
    simp [Htilde, Matrix.conjTranspose_mul, hSinvH, hh.eq, Matrix.mul_assoc]
  let V : Matrix (Fin n) (Fin n) ℂ := hHtH.eigenvectorUnitary.1
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHtH.eigenvectorUnitary.2
  have hV'V : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hHtH.eigenvectorUnitary.2
  let μ : Fin n → ℝ := hHtH.eigenvalues
  have hHt_spec : Htilde = V * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ := by
    have hs := hHtH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    exact hs
  let A : Matrix (Fin n) (Fin n) ℂ := Sinv * V
  let B : Matrix (Fin n) (Fin n) ℂ := Vᴴ * S
  have hAB : A * B = 1 := by
    calc A * B = Sinv * (V * Vᴴ) * S := by simp [A, B, Matrix.mul_assoc]
      _ = 1 := by rw [hVV, Matrix.mul_one, hSinvS]
  have hBA : B * A = 1 := by
    calc B * A = Vᴴ * (S * Sinv) * V := by simp [A, B, Matrix.mul_assoc]
      _ = 1 := by rw [hSSinv, Matrix.mul_one, hV'V]
  have hBHB : Bᴴ * B = g := by
    calc Bᴴ * B = S * (V * Vᴴ) * S := by simp [B, Matrix.conjTranspose_mul, hSH, Matrix.mul_assoc]
      _ = g := by rw [hVV, Matrix.mul_one, hSS]
  have hAAH : A * Aᴴ = g⁻¹ := by
    calc A * Aᴴ = Sinv * (V * Vᴴ) * Sinv := by simp [A, Matrix.conjTranspose_mul, hSinvH, Matrix.mul_assoc]
      _ = g⁻¹ := by rw [hVV, Matrix.mul_one, hSinv_sq]
  have hh_eq : h = Bᴴ * Matrix.diagonal (fun i => (μ i : ℂ)) * B := by
    calc h = (S * Sinv) * h * (Sinv * S) := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
      _ = S * Htilde * S := by simp [Htilde, Matrix.mul_assoc]
      _ = S * (V * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ) * S := by rw [hHt_spec]
      _ = Bᴴ * Matrix.diagonal (fun i => (μ i : ℂ)) * B := by
            simp [B, Matrix.conjTranspose_mul, hSH, Matrix.mul_assoc]
  have hraise_eq : raiseRicci g⁻¹ h = A * Matrix.diagonal (fun i => (μ i : ℂ)) * Aᴴ := by
    calc raiseRicci g⁻¹ h = (A * Aᴴ) * (Bᴴ * Matrix.diagonal (fun i => (μ i : ℂ)) * B) * (A * Aᴴ) := by
            rw [raiseRicci, hAAH, hh_eq]
      _ = A * (Aᴴ * Bᴴ) * Matrix.diagonal (fun i => (μ i : ℂ)) * (B * A) * Aᴴ := by
            simp [Matrix.mul_assoc]
      _ = A * Matrix.diagonal (fun i => (μ i : ℂ)) * Aᴴ := by
            have hABH : Aᴴ * Bᴴ = 1 := by
              rw [← Matrix.conjTranspose_mul, hBA, Matrix.conjTranspose_one]
            rw [hABH, hBA, Matrix.mul_one, Matrix.mul_one]
  refine ⟨A.map (starRingEnd ℂ), B.map (starRingEnd ℂ), μ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, hAB, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, hBA, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  · intro k l
    have hkl := congrFun (congrFun hBHB k) l
    rw [Matrix.mul_apply] at hkl
    rw [← hkl]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      starRingEnd_self_apply]
  · intro j i
    have hji := congrFun (congrFun hAAH j) i
    rw [Matrix.mul_apply] at hji
    rw [← hji]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      starRingEnd_self_apply]
  · intro k l
    rw [hh_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, starRingEnd_self_apply]
    ring
  · intro j i
    rw [hraise_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, starRingEnd_self_apply]
    ring
  · intro a
    have hABH : Aᴴ * Bᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hBA, Matrix.conjTranspose_one]
    have hvec : ∀ (M : Matrix (Fin n) (Fin n) ℂ),
        dotProduct (star (A.mulVec (Pi.single a 1))) (M.mulVec (A.mulVec (Pi.single a 1))) =
        (Aᴴ * M * A) a a := by
      intro M
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, Complex.star_def, map_sum, map_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    refine ⟨A.mulVec (Pi.single a 1), ?_, ?_⟩
    · rw [hvec g]
      have hAgA : Aᴴ * g * A = 1 := by
        calc Aᴴ * g * A = Aᴴ * (Bᴴ * B) * A := by rw [hBHB]
          _ = (Aᴴ * Bᴴ) * (B * A) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hABH, hBA, Matrix.mul_one]
      rw [hAgA]; simp
    · rw [hvec h]
      have hAhA : Aᴴ * h * A = Matrix.diagonal (fun i => (μ i : ℂ)) := by
        calc Aᴴ * h * A = Aᴴ * (Bᴴ * Matrix.diagonal (fun i => (μ i : ℂ)) * B) * A := by rw [hh_eq]
          _ = (Aᴴ * Bᴴ) * Matrix.diagonal (fun i => (μ i : ℂ)) * (B * A) := by simp [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (μ i : ℂ)) := by rw [hABH, hBA, Matrix.one_mul, Matrix.mul_one]
      rw [hAhA]; simp

lemma sum6_pull_out {n : ℕ}
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      ∑ a : Fin n, f a i j p q k l) =
    ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n,
      ∑ l : Fin n, f a i j p q k l := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_comm

lemma sum6_reorder {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, F i j p q k l) =
    ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n, F i j p q k l := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : ∀ j, (∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, F i j p q k l) =
      ∑ k : Fin n, ∑ q : Fin n, ∑ l : Fin n, F i j p q k l := fun j => Finset.sum_comm
  simp_rw [h1]
  exact Finset.sum_comm

lemma sum_factor_tensorInner {n : ℕ}
    (M1 M2 M3 P1 Q1 P2 Q2 P3 Q3 : Matrix (Fin n) (Fin n) ℂ) (w1 w2 w3 : Fin n → ℂ)
    (h1 : ∀ j i, M1 j i = ∑ a : Fin n, w1 a * Q1 j a * P1 i a)
    (h2 : ∀ q p, M2 q p = ∑ b : Fin n, w2 b * Q2 q b * P2 p b)
    (h3 : ∀ k l, M3 k l = ∑ c : Fin n, w3 c * P3 c k * Q3 c l)
    (A B : Tensor12 n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      M1 j i * M2 q p * M3 k l * A i p k * B j q l) =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (w1 a * w2 b * w3 c) *
      (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P1 i a * P2 p b * P3 c k * A i p k) *
      (∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n, Q1 j a * Q2 q b * Q3 c l * B j q l) := by
  have step1 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        M1 j i * M2 q p * M3 k l * A i p k * B j q l) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (w1 a * w2 b * w3 c) * (P1 i a * P2 p b * P3 c k * A i p k) *
            (Q1 j a * Q2 q b * Q3 c l * B j q l) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h1 j i, h2 q p, h3 k l]
    have hmul :
        (∑ a : Fin n, w1 a * Q1 j a * P1 i a) * (∑ b : Fin n, w2 b * Q2 q b * P2 p b) *
          (∑ c : Fin n, w3 c * P3 c k * Q3 c l) * A i p k * B j q l =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (w1 a * w2 b * w3 c) * (P1 i a * P2 p b * P3 c k * A i p k) *
            (Q1 j a * Q2 q b * Q3 c l * B j q l) := by
      have h12 : (∑ a : Fin n, w1 a * Q1 j a * P1 i a) * (∑ b : Fin n, w2 b * Q2 q b * P2 p b) =
          ∑ a : Fin n, ∑ b : Fin n, (w1 a * Q1 j a * P1 i a) * (w2 b * Q2 q b * P2 p b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      rw [h12, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    exact hmul
  rw [step1, sum6_pull_out]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum6_pull_out]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum6_pull_out]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum6_reorder]
  have hexp :
      (w1 a * w2 b * w3 c) *
        (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P1 i a * P2 p b * P3 c k * A i p k) *
        (∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n, Q1 j a * Q2 q b * Q3 c l * B j q l) =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n,
        (w1 a * w2 b * w3 c) * (P1 i a * P2 p b * P3 c k * A i p k) *
          (Q1 j a * Q2 q b * Q3 c l * B j q l) := by
    have hL : (w1 a * w2 b * w3 c) *
        (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P1 i a * P2 p b * P3 c k * A i p k) =
        ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          (w1 a * w2 b * w3 c) * (P1 i a * P2 p b * P3 c k * A i p k) := by
      simp only [Finset.mul_sum]
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum]
  exact hexp.symm

lemma tensorInner_add_right {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℂ) (A B₁ B₂ : Tensor12 n) :
    tensorInner g gInv A (fun j q l => B₁ j q l + B₂ j q l) =
      tensorInner g gInv A B₁ + tensorInner g gInv A B₂ := by
  unfold tensorInner
  simp only [map_add, mul_add, Finset.sum_add_distrib]

lemma tensorInner_sub_right {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℂ) (A B₁ B₂ : Tensor12 n) :
    tensorInner g gInv A (fun j q l => B₁ j q l - B₂ j q l) =
      tensorInner g gInv A B₁ - tensorInner g gInv A B₂ := by
  unfold tensorInner
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib]

lemma tensorInner_diag {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hgQ : ∀ k l, g k l = ∑ c : Fin n, Q c k * starRingEnd ℂ (Q c l))
    (hgP : ∀ j i, g⁻¹ j i = ∑ a : Fin n, starRingEnd ℂ (P j a) * P i a)
    (A B : Tensor12 n) :
    tensorInner g g⁻¹ A B =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P i a * P p b * Q c k * A i p k) *
        starRingEnd ℂ (∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n, P j a * P q b * Q c l * B j q l) := by
  have h := sum_factor_tensorInner g⁻¹ g⁻¹ g P (P.map (starRingEnd ℂ)) P (P.map (starRingEnd ℂ))
    Q (Q.map (starRingEnd ℂ)) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (by intro j i; simpa using hgP j i)
    (by intro q p; simpa using hgP q p)
    (by intro k l; simpa using hgQ k l)
    A (fun j q l => starRingEnd ℂ (B j q l))
  simpa [tensorInner, map_sum, map_mul] using h

lemma tensorInner_conj_symm {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsPosDefHermitian g) (A B : Tensor12 n) :
    starRingEnd ℂ (tensorInner g g⁻¹ A B) = tensorInner g g⁻¹ B A := by
  obtain ⟨P, Q, _, _, _, hgQ, hgP, _, _, _⟩ := simultaneous_diag hg (Matrix.isHermitian_zero)
  rw [tensorInner_diag hgQ hgP A B, tensorInner_diag hgQ hgP B A]
  simp only [map_sum, map_mul, starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => mul_comm _ _

lemma tensorInner_self_im_zero {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsPosDefHermitian g) (A : Tensor12 n) :
    (tensorInner g g⁻¹ A A).im = 0 :=
  Complex.conj_eq_iff_im.mp (tensorInner_conj_symm hg A A)

lemma tensorNormSq_nonneg {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsPosDefHermitian g) (A : Tensor12 n) :
    0 ≤ tensorNormSq g g⁻¹ A := by
  obtain ⟨P, Q, _, _, _, hgQ, hgP, _, _, _⟩ := simultaneous_diag hg (Matrix.isHermitian_zero)
  unfold tensorNormSq
  rw [tensorInner_diag hgQ hgP A A]
  simp only [Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  have hmul : ∀ w : ℂ, (w * starRingEnd ℂ w).re = Complex.normSq w := by
    intro w; rw [Complex.mul_conj]; simp
  rw [hmul]
  exact Complex.normSq_nonneg _

lemma tensorInner_young {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsPosDefHermitian g) (A B : Tensor12 n) :
    2 * (tensorInner g g⁻¹ A B).re ≥ -tensorNormSq g g⁻¹ A - tensorNormSq g g⁻¹ B := by
  obtain ⟨P, Q, _, _, _, hgQ, hgP, _, _, _⟩ := simultaneous_diag hg (Matrix.isHermitian_zero)
  unfold tensorNormSq
  rw [tensorInner_diag hgQ hgP A B, tensorInner_diag hgQ hgP A A, tensorInner_diag hgQ hgP B B]
  simp only [Complex.re_sum]
  have hterm : ∀ x y : ℂ, 0 ≤ (x * starRingEnd ℂ x).re + (y * starRingEnd ℂ y).re + 2 * (x * starRingEnd ℂ y).re := by
    intro x y
    have : (x * starRingEnd ℂ x).re + (y * starRingEnd ℂ y).re + 2 * (x * starRingEnd ℂ y).re =
        (x.re + y.re) ^ 2 + (x.im + y.im) ^ 2 := by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [this]; positivity
  have hsum : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      (((∑ i, ∑ p, ∑ k, P i a * P p b * Q c k * A i p k) *
          starRingEnd ℂ (∑ i, ∑ p, ∑ k, P i a * P p b * Q c k * A i p k)).re +
       ((∑ i, ∑ p, ∑ k, P i a * P p b * Q c k * B i p k) *
          starRingEnd ℂ (∑ i, ∑ p, ∑ k, P i a * P p b * Q c k * B i p k)).re +
       2 * ((∑ i, ∑ p, ∑ k, P i a * P p b * Q c k * A i p k) *
          starRingEnd ℂ (∑ i, ∑ p, ∑ k, P i a * P p b * Q c k * B i p k)).re) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => hterm _ _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

lemma ricciTerms_add {n : ℕ} (g gInv R₁ R₂ : Matrix (Fin n) (Fin n) ℂ) (Ψ : Tensor12 n) :
    ricciTerms g gInv (R₁ + R₂) Ψ = ricciTerms g gInv R₁ Ψ + ricciTerms g gInv R₂ Ψ := by
  unfold ricciTerms raiseRicci
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib, Complex.add_re, Complex.sub_re]
  ring

lemma ricciTerms_neg_g {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsPosDefHermitian g) (Ψ : Tensor12 n) :
    ricciTerms g g⁻¹ (-g) Ψ = -tensorNormSq g g⁻¹ Ψ := by
  have hmul : raiseRicci g⁻¹ (-g) = -g⁻¹ := by
    unfold raiseRicci
    rw [Matrix.mul_neg, Matrix.neg_mul, posDef_inv_mul hg, Matrix.one_mul]
  unfold ricciTerms tensorNormSq tensorInner
  rw [hmul]
  simp only [Matrix.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib,
    Complex.add_re, Complex.sub_re, Complex.neg_re]
  ring

lemma ricciTerms_bounded_ge {n : ℕ} {g h : Matrix (Fin n) (Fin n) ℂ} {Λ : ℝ}
    (hg : IsPosDefHermitian g) (hh : HermitianBounded g h Λ) (Ψ : Tensor12 n) :
    ricciTerms g g⁻¹ h Ψ ≥ -Λ * tensorNormSq g g⁻¹ Ψ := by
  obtain ⟨P, Q, μ, _, _, hgQ, hgP, hhQ, hhP, hv⟩ := simultaneous_diag hg hh.1
  have hμ : ∀ a, 0 ≤ μ a ∧ μ a ≤ Λ := by
    intro a
    obtain ⟨v, hvg, hvh⟩ := hv a
    have hb := hh.2 v
    rw [hvg, hvh, mul_one] at hb
    exact hb
  let Ψt : Fin n → Fin n → Fin n → ℂ :=
    fun a b c => ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P i a * P p b * Q c k * Ψ i p k
  have h1 := sum_factor_tensorInner (raiseRicci g⁻¹ h) g⁻¹ g
    P (P.map (starRingEnd ℂ)) P (P.map (starRingEnd ℂ)) Q (Q.map (starRingEnd ℂ))
    (fun a => (μ a : ℂ)) (fun _ => 1) (fun _ => 1)
    (by intro j i; simpa [mul_assoc] using hhP j i)
    (by intro q p; simpa using hgP q p)
    (by intro k l; simpa using hgQ k l)
    Ψ (fun j q l => starRingEnd ℂ (Ψ j q l))
  have h2 := sum_factor_tensorInner g⁻¹ (raiseRicci g⁻¹ h) g
    P (P.map (starRingEnd ℂ)) P (P.map (starRingEnd ℂ)) Q (Q.map (starRingEnd ℂ))
    (fun _ => 1) (fun b => (μ b : ℂ)) (fun _ => 1)
    (by intro j i; simpa using hgP j i)
    (by intro q p; simpa [mul_assoc] using hhP q p)
    (by intro k l; simpa using hgQ k l)
    Ψ (fun j q l => starRingEnd ℂ (Ψ j q l))
  have h3 := sum_factor_tensorInner g⁻¹ g⁻¹ h
    P (P.map (starRingEnd ℂ)) P (P.map (starRingEnd ℂ)) Q (Q.map (starRingEnd ℂ))
    (fun _ => 1) (fun _ => 1) (fun c => (μ c : ℂ))
    (by intro j i; simpa using hgP j i)
    (by intro q p; simpa using hgP q p)
    (by intro k l; simpa [mul_assoc] using hhQ k l)
    Ψ (fun j q l => starRingEnd ℂ (Ψ j q l))
  have hS : tensorNormSq g g⁻¹ Ψ =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Complex.normSq (Ψt a b c) := by
    unfold tensorNormSq
    rw [tensorInner_diag hgQ hgP Ψ Ψ]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    change (Ψt a b c * starRingEnd ℂ (Ψt a b c)).re = Complex.normSq (Ψt a b c)
    rw [Complex.mul_conj]; simp
  have hR : ricciTerms g g⁻¹ h Ψ =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (μ a + μ b - μ c) * Complex.normSq (Ψt a b c) := by
    unfold ricciTerms
    rw [h1, h2, h3]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    have hconj : ∀ w : ℂ, (∑ j, ∑ q, ∑ l,
        (P.map (starRingEnd ℂ)) j a * (P.map (starRingEnd ℂ)) q b *
          (Q.map (starRingEnd ℂ)) c l * starRingEnd ℂ (Ψ j q l)) = starRingEnd ℂ (Ψt a b c) := by
      intro _; simp [Ψt, map_sum, map_mul]
    simp only [one_mul, mul_one, hconj 0]
    change (((μ a : ℂ) * Ψt a b c * starRingEnd ℂ (Ψt a b c)).re +
            ((μ b : ℂ) * Ψt a b c * starRingEnd ℂ (Ψt a b c)).re -
            ((μ c : ℂ) * Ψt a b c * starRingEnd ℂ (Ψt a b c)).re) =
      (μ a + μ b - μ c) * Complex.normSq (Ψt a b c)
    have hre : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w * starRingEnd ℂ w).re = r * Complex.normSq w := by
      intro r w; rw [mul_assoc, Complex.mul_conj]; simp
    rw [hre, hre, hre]
    ring
  rw [hR, hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hcoeff : -Λ ≤ μ a + μ b - μ c := by linarith [(hμ a).1, (hμ b).1, (hμ c).2]
  exact mul_le_mul_of_nonneg_right hcoeff (Complex.normSq_nonneg _)

/-! ### Section 3: Kähler Differential Geometry Identities -/

lemma kahler_contDiffAt_g {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (i j : Fin n) :
    ContDiffAt ℝ 4 (fun w => g w i j) z :=
  (hg.2.1 i j).contDiffAt (hg.1.mem_nhds hz)

lemma kahler_contDiffAt_gInv {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (i j : Fin n) :
    ContDiffAt ℝ 4 (fun w => (g w)⁻¹ i j) z := by
  have hprod : ∀ (F : Fin n → (Fin n → ℂ) → ℂ),
      (∀ k, ContDiffAt ℝ 4 (F k) z) → ContDiffAt ℝ 4 (fun w => ∏ k : Fin n, F k w) z := by
    intro F hF
    refine Finset.prod_induction (p := fun G => ContDiffAt ℝ 4 G z)
      (f := F) (s := Finset.univ) (fun _ _ ha hb => ha.mul hb) contDiffAt_const
      (fun k _ => hF k) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp
  have hdet : ContDiffAt ℝ 4 (fun w => (g w).det) z := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    exact hprod (fun k w => g w (σ k) k) (fun k => kahler_contDiffAt_g hg hz (σ k) k)
  have hadj : ContDiffAt ℝ 4 (fun w => (g w).adjugate i j) z := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    refine hprod (fun k w => (g w).updateRow j (Pi.single i 1) (σ k) k) fun k => ?_
    by_cases hk : σ k = j
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
      exact kahler_contDiffAt_g hg hz (σ k) k
  have hinv_eq : (fun w => (g w)⁻¹ i j) = (fun w => (g w).det⁻¹ * (g w).adjugate i j) := by
    ext w
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet.inv (posDef_det_ne_zero (hg.2.2.1 z hz))).mul hadj

lemma kahler_contDiffAt_christoffel {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (i j k : Fin n) :
    ContDiffAt ℝ 3 (fun w => christoffel g w i j k) z := by
  unfold christoffel
  refine ContDiffAt.sum fun l _ => ?_
  have h1 : ContDiffAt ℝ 3 (fun w => (g w)⁻¹ l k) z :=
    (kahler_contDiffAt_gInv hg hz l k).of_le (by norm_num)
  have h2 : ContDiffAt ℝ 3 (dHol i (fun w => g w j l)) z :=
    contDiffAt_dHol (m := 3) i (kahler_contDiffAt_g hg hz j l)
  exact h1.mul h2

lemma kahler_contDiffAt_psi {n : ℕ} {U : Set (Fin n → ℂ)}
    {g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) (hgH : IsKahlerMetric U gHat)
    {z : Fin n → ℂ} (hz : z ∈ U) (i p k : Fin n) :
    ContDiffAt ℝ 3 (fun w => psiTensor g gHat w i p k) z :=
  (kahler_contDiffAt_christoffel hg hz i p k).sub (kahler_contDiffAt_christoffel hgH hz i p k)

lemma kahler_contDiffAt_riemann {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (i j p k : Fin n) :
    ContDiffAt ℝ 2 (fun w => riemannCurv g w i j p k) z := by
  unfold riemannCurv
  exact (contDiffAt_dBar (m := 2) j (kahler_contDiffAt_christoffel hg hz i p k)).neg

lemma kahler_contDiffAt_calabiS {n : ℕ} {U : Set (Fin n → ℂ)}
    {g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) (hgH : IsKahlerMetric U gHat)
    {z : Fin n → ℂ} (hz : z ∈ U) :
    ContDiffAt ℝ 3 (calabiS g gHat) z := by
  unfold calabiS tensorNormSq tensorInner
  refine Complex.reCLM.contDiff.contDiffAt.comp z ?_
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun p _ =>
    ContDiffAt.sum fun q _ => ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => ?_
  have h1 := (kahler_contDiffAt_gInv hg hz j i).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have h2 := (kahler_contDiffAt_gInv hg hz q p).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have h3 := (kahler_contDiffAt_g hg hz k l).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have h4 := kahler_contDiffAt_psi hg hgH hz i p k
  have h5 := Complex.conjCLE.contDiff.contDiffAt.comp z (kahler_contDiffAt_psi hg hgH hz j q l)
  exact (((h1.mul h2).mul h3).mul h4).mul h5

lemma christoffel_symm {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (i j k : Fin n) :
    christoffel g z i j k = christoffel g z j i k := by
  unfold christoffel
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hg.2.2.2 z hz i j l]

lemma kahler_dBar_symm {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (l i j : Fin n) :
    dBar l (fun w => g w i j) z = dBar j (fun w => g w i l) z := by
  have heq : ∀ a b, (fun w => starRingEnd ℂ (g w b a)) =ᶠ[nhds z] (fun w => g w a b) := by
    intro a b
    filter_upwards [hg.1.mem_nhds hz] with w hw
    exact isHermitian_entry (hg.2.2.1 w hw).1 a b
  have hd1 : DifferentiableAt ℝ (fun w => g w j i) z :=
    (kahler_contDiffAt_g hg hz j i).differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (fun w => g w l i) z :=
    (kahler_contDiffAt_g hg hz l i).differentiableAt (by norm_num)
  calc dBar l (fun w => g w i j) z
      = dBar l (fun w => starRingEnd ℂ (g w j i)) z := (dBar_congr (heq i j)).symm
    _ = starRingEnd ℂ (dHol l (fun w => g w j i) z) := (star_dHol l hd1).symm
    _ = starRingEnd ℂ (dHol j (fun w => g w l i) z) := by rw [hg.2.2.2 z hz l j i]
    _ = dBar j (fun w => starRingEnd ℂ (g w l i)) z := star_dHol j hd2
    _ = dBar j (fun w => g w i l) z := dBar_congr (heq i l)

lemma dHol_g_eq_christoffel {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (α k l : Fin n) :
    dHol α (fun w => g w k l) z = ∑ m : Fin n, christoffel g z α k m * g z m l := by
  unfold christoffel
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ r : Fin n, (∑ m : Fin n, (g z)⁻¹ r m * dHol α (fun w => g w k r) z * g z m l) =
      dHol α (fun w => g w k r) z * ((g z)⁻¹ * g z) r l := by
    intro r
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  simp_rw [this, posDef_inv_mul (hg.2.2.1 z hz), Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp

lemma dBar_g_eq_christoffel {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (β k l : Fin n) :
    dBar β (fun w => g w k l) z = ∑ m : Fin n, g z k m * starRingEnd ℂ (christoffel g z β l m) := by
  have heq : (fun w => starRingEnd ℂ (g w l k)) =ᶠ[nhds z] (fun w => g w k l) := by
    filter_upwards [hg.1.mem_nhds hz] with w hw
    exact isHermitian_entry (hg.2.2.1 w hw).1 k l
  have hd : DifferentiableAt ℝ (fun w => g w l k) z :=
    (kahler_contDiffAt_g hg hz l k).differentiableAt (by norm_num)
  rw [← dBar_congr heq, ← star_dHol β hd, dHol_g_eq_christoffel hg hz β l k, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, isHermitian_entry (hg.2.2.1 z hz).1 k m, mul_comm]

lemma dHol_gInv {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (α l k : Fin n) :
    dHol α (fun w => (g w)⁻¹ l k) z = -∑ m : Fin n, (g z)⁻¹ l m * christoffel g z α m k := by
  have h0 : ∀ r : Fin n,
      ∑ m : Fin n, (dHol α (fun w => (g w)⁻¹ l m) z * g z m r +
        (g z)⁻¹ l m * dHol α (fun w => g w m r) z) = 0 := by
    intro r
    have hprod : (fun w => ∑ m : Fin n, (g w)⁻¹ l m * g w m r) =ᶠ[nhds z]
        (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ) l r) := by
      filter_upwards [hg.1.mem_nhds hz] with w hw
      have := congrFun (congrFun (posDef_inv_mul (hg.2.2.1 w hw)) l) r
      simpa [Matrix.mul_apply] using this
    have hd1 : ∀ m, DifferentiableAt ℝ (fun w => (g w)⁻¹ l m) z := fun m =>
      (kahler_contDiffAt_gInv hg hz l m).differentiableAt (by norm_num)
    have hd2 : ∀ m, DifferentiableAt ℝ (fun w => g w m r) z := fun m =>
      (kahler_contDiffAt_g hg hz m r).differentiableAt (by norm_num)
    have hsum : dHol α (fun w => ∑ m : Fin n, (g w)⁻¹ l m * g w m r) z = 0 := by
      rw [dHol_congr hprod, dHol_const]
    rw [dHol_finset_sum _ α (fun m _ => (hd1 m).fun_mul (hd2 m))] at hsum
    simpa [dHol_mul α (hd1 _) (hd2 _)] using hsum
  have h1 : ∑ r : Fin n, (∑ m : Fin n, (dHol α (fun w => (g w)⁻¹ l m) z * g z m r +
      (g z)⁻¹ l m * dHol α (fun w => g w m r) z)) * (g z)⁻¹ r k = 0 := by
    simp [h0]
  simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib, Finset.sum_mul] at h1
  have hA : ∑ r : Fin n, ∑ m : Fin n, dHol α (fun w => (g w)⁻¹ l m) z * g z m r * (g z)⁻¹ r k =
      dHol α (fun w => (g w)⁻¹ l k) z := by
    rw [Finset.sum_comm]
    have : ∀ m, ∑ r : Fin n, dHol α (fun w => (g w)⁻¹ l m) z * g z m r * (g z)⁻¹ r k =
        dHol α (fun w => (g w)⁻¹ l m) z * (g z * (g z)⁻¹) m k := by
      intro m; rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [this, posDef_mul_inv (hg.2.2.1 z hz), Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simp
  have hB : ∑ r : Fin n, ∑ m : Fin n, (g z)⁻¹ l m * dHol α (fun w => g w m r) z * (g z)⁻¹ r k =
      ∑ m : Fin n, (g z)⁻¹ l m * christoffel g z α m k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold christoffel
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hA, hB] at h1
  exact eq_neg_of_add_eq_zero_left h1

lemma dBar_gInv {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (β l k : Fin n) :
    dBar β (fun w => (g w)⁻¹ l k) z =
      -∑ m : Fin n, (g z)⁻¹ m k * starRingEnd ℂ (christoffel g z β m l) := by
  have heq : (fun w => starRingEnd ℂ ((g w)⁻¹ k l)) =ᶠ[nhds z] (fun w => (g w)⁻¹ l k) := by
    filter_upwards [hg.1.mem_nhds hz] with w hw
    exact isHermitian_entry (posDef_inv_isHermitian (hg.2.2.1 w hw)) l k
  have hd : DifferentiableAt ℝ (fun w => (g w)⁻¹ k l) z :=
    (kahler_contDiffAt_gInv hg hz k l).differentiableAt (by norm_num)
  rw [← dBar_congr heq, ← star_dHol β hd, dHol_gInv hg hz β k l, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, isHermitian_entry (posDef_inv_isHermitian (hg.2.2.1 z hz)) m k]

lemma dBar_sum6 {n : ℕ} (β : Fin n) {z : Fin n → ℂ}
    (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → (Fin n → ℂ) → ℂ)
    (hF : ∀ i j p q k l, DifferentiableAt ℝ (F i j p q k l) z) :
    dBar β (fun w => ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      F i j p q k l w) z =
    ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      dBar β (F i j p q k l) z := by
  rw [dBar_finset_sum _ β (fun i _ => DifferentiableAt.fun_sum fun j _ =>
      DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
      DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => hF i j p q k l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dBar_finset_sum _ β (fun j _ => DifferentiableAt.fun_sum fun p _ =>
      DifferentiableAt.fun_sum fun q _ => DifferentiableAt.fun_sum fun k _ =>
      DifferentiableAt.fun_sum fun l _ => hF i j p q k l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dBar_finset_sum _ β (fun p _ => DifferentiableAt.fun_sum fun q _ =>
      DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => hF i j p q k l)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dBar_finset_sum _ β (fun q _ => DifferentiableAt.fun_sum fun k _ =>
      DifferentiableAt.fun_sum fun l _ => hF i j p q k l)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [dBar_finset_sum _ β (fun k _ => DifferentiableAt.fun_sum fun l _ => hF i j p q k l)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact dBar_finset_sum _ β (fun l _ => hF i j p q k l)

lemma sum6_add {n : ℕ} (F G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (F i j p q k l + G i j p q k l)) =
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, F i j p q k l) +
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, G i j p q k l) := by
  simp only [Finset.sum_add_distrib]

lemma sum6_neg {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (-F i j p q k l)) =
    -(∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, F i j p q k l) := by
  simp only [Finset.sum_neg_distrib]

lemma dBar_tensorInner_T1 {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U)
    (A B : Tensor12 n) (β : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      dBar β (fun w => (g w)⁻¹ j i) z * (g z)⁻¹ q p * g z k l * A i p k *
        starRingEnd ℂ (B j q l)) =
    -(∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A i p k *
        starRingEnd ℂ (∑ m : Fin n, christoffel g z β j m * B m q l)) := by
  have hpt1 : ∀ i j p q k l,
      dBar β (fun w => (g w)⁻¹ j i) z * (g z)⁻¹ q p * g z k l * A i p k *
        starRingEnd ℂ (B j q l) =
      -(∑ m : Fin n, (g z)⁻¹ m i * starRingEnd ℂ (christoffel g z β m j) * (g z)⁻¹ q p *
        g z k l * A i p k * starRingEnd ℂ (B j q l)) := by
    intro i j p q k l
    rw [dBar_gInv hg hz β j i]
    simp only [neg_mul, Finset.sum_mul]
  trans (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      -(∑ m : Fin n, (g z)⁻¹ m i * starRingEnd ℂ (christoffel g z β m j) * (g z)⁻¹ q p *
        g z k l * A i p k * starRingEnd ℂ (B j q l)))
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpt1 i j p q k l
  rw [sum6_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hswap : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ),
      (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n, F j m p q k l) =
      ∑ m : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n, F j m p q k l := by
    intro F
    have pull : ∀ j, (∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n, F j m p q k l) =
        ∑ m : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, F j m p q k l := by
      intro j; symm
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    simp_rw [pull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  calc (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
          (g z)⁻¹ m i * starRingEnd ℂ (christoffel g z β m j) * (g z)⁻¹ q p * g z k l *
            A i p k * starRingEnd ℂ (B j q l))
      = ∑ m : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n,
          (g z)⁻¹ m i * starRingEnd ℂ (christoffel g z β m j) * (g z)⁻¹ q p * g z k l *
            A i p k * starRingEnd ℂ (B j q l) := hswap _
    _ = ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
          (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A i p k *
            (starRingEnd ℂ (christoffel g z β j m) * starRingEnd ℂ (B m q l)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    _ = _ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun l _ => ?_
          simp only [map_sum, map_mul, Finset.mul_sum]

lemma dBar_tensorInner_T2 {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U)
    (A B : Tensor12 n) (β : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (g z)⁻¹ j i * dBar β (fun w => (g w)⁻¹ q p) z * g z k l * A i p k *
        starRingEnd ℂ (B j q l)) =
    -(∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A i p k *
        starRingEnd ℂ (∑ m : Fin n, christoffel g z β q m * B j m l)) := by
  have hpt2 : ∀ i j p q k l,
      (g z)⁻¹ j i * dBar β (fun w => (g w)⁻¹ q p) z * g z k l * A i p k *
        starRingEnd ℂ (B j q l) =
      -(∑ m : Fin n, (g z)⁻¹ j i * (g z)⁻¹ m p * starRingEnd ℂ (christoffel g z β m q) *
        g z k l * A i p k * starRingEnd ℂ (B j q l)) := by
    intro i j p q k l
    rw [dBar_gInv hg hz β q p]
    simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun m _ => by ring
  trans (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      -(∑ m : Fin n, (g z)⁻¹ j i * (g z)⁻¹ m p * starRingEnd ℂ (christoffel g z β m q) *
        g z k l * A i p k * starRingEnd ℂ (B j q l)))
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpt2 i j p q k l
  rw [sum6_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun p _ => ?_
  have hswap : ∀ (F : Fin n → Fin n → Fin n → Fin n → ℂ),
      (∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n, F q m k l) =
      ∑ m : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ q : Fin n, F q m k l := by
    intro F
    have pull : ∀ q, (∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n, F q m k l) =
        ∑ m : Fin n, ∑ k : Fin n, ∑ l : Fin n, F q m k l := by
      intro q; symm
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    simp_rw [pull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

lemma dBar_tensorInner_T3 {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U)
    (A B : Tensor12 n) (β : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (g z)⁻¹ j i * (g z)⁻¹ q p * dBar β (fun w => g w k l) z * A i p k *
        starRingEnd ℂ (B j q l)) =
    ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A i p k *
        starRingEnd ℂ (∑ m : Fin n, christoffel g z β m l * B j q m) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have expand : ∀ l,
      (g z)⁻¹ j i * (g z)⁻¹ q p * dBar β (fun w => g w k l) z * A i p k * starRingEnd ℂ (B j q l) =
      ∑ m : Fin n, (g z)⁻¹ j i * (g z)⁻¹ q p * g z k m * A i p k *
        (starRingEnd ℂ (christoffel g z β l m) * starRingEnd ℂ (B j q l)) := by
    intro l
    rw [dBar_g_eq_christoffel hg hz β k l]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [map_sum, map_mul, Finset.mul_sum]

/-- Covariant product rule for `∂_{β̄} ⟨A, B⟩_g`. -/
lemma dBar_tensorInner {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U)
    {A B : (Fin n → ℂ) → Tensor12 n}
    (hA : ∀ i p k, DifferentiableAt ℝ (fun w => A w i p k) z)
    (hB : ∀ j q l, DifferentiableAt ℝ (fun w => B w j q l) z)
    (β : Fin n) :
    dBar β (fun w => tensorInner (g w) (g w)⁻¹ (A w) (B w)) z =
      tensorInner (g z) (g z)⁻¹ (covBar12 A z β) (B z) +
      tensorInner (g z) (g z)⁻¹ (A z) (covHol12 g B z β) := by
  have hd_g : ∀ k l, DifferentiableAt ℝ (fun w => g w k l) z := fun k l =>
    (kahler_contDiffAt_g hg hz k l).differentiableAt (by norm_num)
  have hd_gi : ∀ j i, DifferentiableAt ℝ (fun w => (g w)⁻¹ j i) z := fun j i =>
    (kahler_contDiffAt_gInv hg hz j i).differentiableAt (by norm_num)
  have hd_Bs : ∀ j q l, DifferentiableAt ℝ (fun w => starRingEnd ℂ (B w j q l)) z := fun j q l =>
    Complex.conjCLE.differentiableAt.comp z (hB j q l)
  have hterm : ∀ i j p q k l,
      dBar β (fun w => (g w)⁻¹ j i * (g w)⁻¹ q p * g w k l * A w i p k *
        starRingEnd ℂ (B w j q l)) z =
      dBar β (fun w => (g w)⁻¹ j i) z * (g z)⁻¹ q p * g z k l * A z i p k * starRingEnd ℂ (B z j q l) +
      (g z)⁻¹ j i * dBar β (fun w => (g w)⁻¹ q p) z * g z k l * A z i p k * starRingEnd ℂ (B z j q l) +
      (g z)⁻¹ j i * (g z)⁻¹ q p * dBar β (fun w => g w k l) z * A z i p k * starRingEnd ℂ (B z j q l) +
      (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * dBar β (fun w => A w i p k) z * starRingEnd ℂ (B z j q l) +
      (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A z i p k * starRingEnd ℂ (dHol β (fun w => B w j q l) z) := by
    intro i j p q k l
    have h1 := hd_gi j i; have h2 := hd_gi q p; have h3 := hd_g k l
    have h4 := hA i p k; have h5 := hd_Bs j q l
    rw [dBar_mul β (((h1.fun_mul h2).fun_mul h3).fun_mul h4) h5]
    rw [dBar_mul β ((h1.fun_mul h2).fun_mul h3) h4]
    rw [dBar_mul β (h1.fun_mul h2) h3]
    rw [dBar_mul β h1 h2]
    rw [← star_dHol β (hB j q l)]
    ring
  unfold tensorInner
  have hdiff_l : ∀ i j p q k l, DifferentiableAt ℝ (fun w =>
      (g w)⁻¹ j i * (g w)⁻¹ q p * g w k l * A w i p k * starRingEnd ℂ (B w j q l)) z :=
    fun i j p q k l => ((((hd_gi j i).fun_mul (hd_gi q p)).fun_mul (hd_g k l)).fun_mul (hA i p k)).fun_mul (hd_Bs j q l)
  rw [dBar_sum6 β (fun i j p q k l w => (g w)⁻¹ j i * (g w)⁻¹ q p * g w k l * A w i p k *
    starRingEnd ℂ (B w j q l)) hdiff_l]
  trans (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (dBar β (fun w => (g w)⁻¹ j i) z * (g z)⁻¹ q p * g z k l * A z i p k * starRingEnd ℂ (B z j q l) +
       (g z)⁻¹ j i * dBar β (fun w => (g w)⁻¹ q p) z * g z k l * A z i p k * starRingEnd ℂ (B z j q l) +
       (g z)⁻¹ j i * (g z)⁻¹ q p * dBar β (fun w => g w k l) z * A z i p k * starRingEnd ℂ (B z j q l) +
       (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * dBar β (fun w => A w i p k) z * starRingEnd ℂ (B z j q l) +
       (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A z i p k * starRingEnd ℂ (dHol β (fun w => B w j q l) z)))
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hterm i j p q k l
  rw [sum6_add, sum6_add, sum6_add, sum6_add]
  rw [dBar_tensorInner_T1 hg hz (A z) (B z) β, dBar_tensorInner_T2 hg hz (A z) (B z) β,
      dBar_tensorInner_T3 hg hz (A z) (B z) β]
  have hBsum :
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A z i p k *
          starRingEnd ℂ (covHol12 g B z β j q l)) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A z i p k *
          starRingEnd ℂ (dHol β (fun w => B w j q l) z)) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A z i p k *
          starRingEnd ℂ (∑ m : Fin n, christoffel g z β m l * B z j q m)) -
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A z i p k *
          starRingEnd ℂ (∑ m : Fin n, christoffel g z β j m * B z m q l)) -
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * A z i p k *
          starRingEnd ℂ (∑ m : Fin n, christoffel g z β q m * B z j m l)) := by
    change tensorInner (g z) (g z)⁻¹ (A z) (covHol12 g B z β) =
      tensorInner (g z) (g z)⁻¹ (A z) (fun j q l => dHol β (fun w => B w j q l) z) +
      tensorInner (g z) (g z)⁻¹ (A z) (fun j q l => ∑ m : Fin n, christoffel g z β m l * B z j q m) -
      tensorInner (g z) (g z)⁻¹ (A z) (fun j q l => ∑ m : Fin n, christoffel g z β j m * B z m q l) -
      tensorInner (g z) (g z)⁻¹ (A z) (fun j q l => ∑ m : Fin n, christoffel g z β q m * B z j m l)
    have hfun : covHol12 g B z β = fun j q l =>
        ((dHol β (fun w => B w j q l) z + ∑ m : Fin n, christoffel g z β m l * B z j q m) -
          ∑ m : Fin n, christoffel g z β j m * B z m q l) -
          ∑ m : Fin n, christoffel g z β q m * B z j m l := rfl
    rw [hfun, tensorInner_sub_right, tensorInner_sub_right, tensorInner_add_right]
  rw [hBsum]
  simp only [covBar12]
  ring

/-- Covariant product rule for `∂_α ⟨A, B⟩_g`. -/
lemma dHol_tensorInner {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U)
    {A B : (Fin n → ℂ) → Tensor12 n}
    (hA : ∀ i p k, DifferentiableAt ℝ (fun w => A w i p k) z)
    (hB : ∀ j q l, DifferentiableAt ℝ (fun w => B w j q l) z)
    (α : Fin n) :
    dHol α (fun w => tensorInner (g w) (g w)⁻¹ (A w) (B w)) z =
      tensorInner (g z) (g z)⁻¹ (covHol12 g A z α) (B z) +
      tensorInner (g z) (g z)⁻¹ (A z) (covBar12 B z α) := by
  have hconj : (fun w => starRingEnd ℂ (tensorInner (g w) (g w)⁻¹ (B w) (A w))) =ᶠ[nhds z]
      (fun w => tensorInner (g w) (g w)⁻¹ (A w) (B w)) := by
    filter_upwards [hg.1.mem_nhds hz] with w hw
    exact tensorInner_conj_symm (hg.2.2.1 w hw) (B w) (A w)
  have hd_BA : DifferentiableAt ℝ (fun w => tensorInner (g w) (g w)⁻¹ (B w) (A w)) z := by
    unfold tensorInner
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
      DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => ?_
    have h1 := (kahler_contDiffAt_gInv hg hz j i).differentiableAt (by norm_num)
    have h2 := (kahler_contDiffAt_gInv hg hz q p).differentiableAt (by norm_num)
    have h3 := (kahler_contDiffAt_g hg hz k l).differentiableAt (by norm_num)
    have h4 := hB i p k
    have h5 := Complex.conjCLE.differentiableAt.comp z (hA j q l)
    exact (((h1.fun_mul h2).fun_mul h3).fun_mul h4).fun_mul h5
  rw [← dHol_congr hconj, ← star_dBar α hd_BA, dBar_tensorInner hg hz hB hA α, map_add]
  rw [tensorInner_conj_symm (hg.2.2.1 z hz), tensorInner_conj_symm (hg.2.2.1 z hz)]
  ring

/-- Ricci identity: commutator `[∇_α, ∇_{β̄}]` on a `C²` `(1,2)`-tensor field. -/
lemma ricci_comm_12 {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U)
    {T : (Fin n → ℂ) → Tensor12 n}
    (hT : ∀ i p k, ContDiffAt ℝ 2 (fun w => T w i p k) z)
    (α β i p k : Fin n) :
    covHol12 g (fun w => covBar12 T w β) z α i p k -
      covBar12 (fun w => covHol12 g T w α) z β i p k =
    ∑ m : Fin n, riemannCurv g z α β m k * T z i p m -
      ∑ m : Fin n, riemannCurv g z α β i m * T z m p k -
      ∑ m : Fin n, riemannCurv g z α β p m * T z i m k := by
  have hd_G : ∀ a b c, DifferentiableAt ℝ (fun w => christoffel g w a b c) z := fun a b c =>
    (kahler_contDiffAt_christoffel hg hz a b c).differentiableAt (by norm_num)
  have hd_T : ∀ a b c, DifferentiableAt ℝ (fun w => T w a b c) z := fun a b c =>
    (hT a b c).differentiableAt (by norm_num)
  have hd_dT : DifferentiableAt ℝ (dHol α (fun w => T w i p k)) z :=
    (contDiffAt_dHol (m := 1) α (hT i p k)).differentiableAt (by norm_num)
  have h1 : DifferentiableAt ℝ (fun w => ∑ m : Fin n, christoffel g w α m k * T w i p m) z :=
    DifferentiableAt.fun_sum fun m _ => (hd_G α m k).fun_mul (hd_T i p m)
  have h2 : DifferentiableAt ℝ (fun w => ∑ m : Fin n, christoffel g w α i m * T w m p k) z :=
    DifferentiableAt.fun_sum fun m _ => (hd_G α i m).fun_mul (hd_T m p k)
  have h3 : DifferentiableAt ℝ (fun w => ∑ m : Fin n, christoffel g w α p m * T w i m k) z :=
    DifferentiableAt.fun_sum fun m _ => (hd_G α p m).fun_mul (hd_T i m k)
  unfold covHol12 covBar12 riemannCurv
  rw [dBar_sub β ((hd_dT.fun_add h1).fun_sub h2) h3]
  rw [dBar_sub β (hd_dT.fun_add h1) h2]
  rw [dBar_add β hd_dT h1]
  rw [dBar_finset_sum _ β (fun m _ => (hd_G α m k).fun_mul (hd_T i p m))]
  rw [dBar_finset_sum _ β (fun m _ => (hd_G α i m).fun_mul (hd_T m p k))]
  rw [dBar_finset_sum _ β (fun m _ => (hd_G α p m).fun_mul (hd_T i m k))]
  simp_rw [dBar_mul β (hd_G _ _ _) (hd_T _ _ _), Finset.sum_add_distrib, neg_mul,
    Finset.sum_neg_distrib]
  rw [dHol_dBar_comm α β (hT i p k)]
  ring

/-- Lowered Kähler curvature formula `R_{i j̄ p q̄} = -∂_{j̄} ∂_i g_{p q̄} + g^{l̄ m} ∂_i g_{p l̄} ∂_{j̄} g_{m q̄}`. -/
lemma riemannCurv_lower_formula {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (i j p q : Fin n) :
    ∑ k : Fin n, riemannCurv g z i j p k * g z k q =
      -dBar j (dHol i (fun w => g w p q)) z +
        ∑ l : Fin n, ∑ m : Fin n, (g z)⁻¹ l m *
          dHol i (fun w => g w p l) z * dBar j (fun w => g w m q) z := by
  have hd_gi : ∀ l k, DifferentiableAt ℝ (fun w => (g w)⁻¹ l k) z := fun l k =>
    (kahler_contDiffAt_gInv hg hz l k).differentiableAt (by norm_num)
  have hd_dg : ∀ l, DifferentiableAt ℝ (dHol i (fun w => g w p l)) z := fun l =>
    (contDiffAt_dHol (m := 3) i (kahler_contDiffAt_g hg hz p l)).differentiableAt (by norm_num)
  have hR : ∀ k, riemannCurv g z i j p k =
      -∑ l : Fin n, (dBar j (fun w => (g w)⁻¹ l k) z * dHol i (fun w => g w p l) z +
        (g z)⁻¹ l k * dBar j (dHol i (fun w => g w p l)) z) := by
    intro k
    unfold riemannCurv christoffel
    rw [dBar_finset_sum _ j (fun l _ => (hd_gi l k).fun_mul (hd_dg l))]
    congr 1; refine Finset.sum_congr rfl fun l _ => dBar_mul j (hd_gi l k) (hd_dg l)
  have hRg : ∀ k, riemannCurv g z i j p k * g z k q =
      -(∑ l : Fin n, dBar j (fun w => (g w)⁻¹ l k) z * dHol i (fun w => g w p l) z * g z k q) +
      -(∑ l : Fin n, (g z)⁻¹ l k * dBar j (dHol i (fun w => g w p l)) z * g z k q) := by
    intro k
    rw [hR k, neg_mul, Finset.sum_mul]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, neg_add]
  simp_rw [hRg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hA : -(∑ k : Fin n, ∑ l : Fin n,
        (g z)⁻¹ l k * dBar j (dHol i (fun w => g w p l)) z * g z k q) =
      -dBar j (dHol i (fun w => g w p q)) z := by
    congr 1
    rw [Finset.sum_comm]
    have : ∀ l, ∑ k : Fin n, (g z)⁻¹ l k * dBar j (dHol i (fun w => g w p l)) z * g z k q =
        dBar j (dHol i (fun w => g w p l)) z * ((g z)⁻¹ * g z) l q := by
      intro l; rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [this, posDef_inv_mul (hg.2.2.1 z hz), Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hB : -(∑ k : Fin n, ∑ l : Fin n,
        dBar j (fun w => (g w)⁻¹ l k) z * dHol i (fun w => g w p l) z * g z k q) =
      ∑ l : Fin n, ∑ m : Fin n, (g z)⁻¹ l m *
        dHol i (fun w => g w p l) z * dBar j (fun w => g w m q) z := by
    simp_rw [dBar_gInv hg hz j, neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : ∀ k, (∑ m : Fin n, (g z)⁻¹ m k * starRingEnd ℂ (christoffel g z j m l)) *
        dHol i (fun w => g w p l) z * g z k q =
        ∑ m : Fin n, ((g z)⁻¹ m k * g z k q) *
          (starRingEnd ℂ (christoffel g z j m l) * dHol i (fun w => g w p l) z) := by
      intro k; simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [this]
    rw [Finset.sum_comm]
    have hinv : ∀ m, ∑ k : Fin n, (g z)⁻¹ m k * g z k q *
        (starRingEnd ℂ (christoffel g z j m l) * dHol i (fun w => g w p l) z) =
        ((g z)⁻¹ * g z) m q * (starRingEnd ℂ (christoffel g z j m l) * dHol i (fun w => g w p l) z) := by
      intro m; rw [Matrix.mul_apply, Finset.sum_mul]
    simp_rw [hinv, posDef_inv_mul (hg.2.2.1 z hz), Matrix.one_apply, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    -- Now expand starRingEnd ℂ (christoffel g z j q l)
    unfold christoffel
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, isHermitian_entry (posDef_inv_isHermitian (hg.2.2.1 z hz)) l m]
    have hbar : starRingEnd ℂ (dHol j (fun w => g w q m) z) = dBar j (fun w => g w m q) z := by
      have heq : (fun w => starRingEnd ℂ (g w q m)) =ᶠ[nhds z] (fun w => g w m q) := by
        filter_upwards [hg.1.mem_nhds hz] with w hw
        exact isHermitian_entry (hg.2.2.1 w hw).1 m q
      rw [star_dHol j ((kahler_contDiffAt_g hg hz q m).differentiableAt (by norm_num)),
        dBar_congr heq]
    rw [hbar]
    ring
  rw [hA, hB, add_comm]

lemma riemannCurv_lower_symm {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (i j p q : Fin n) :
    ∑ k : Fin n, riemannCurv g z i j p k * g z k q =
      ∑ k : Fin n, riemannCurv g z p q i k * g z k j := by
  rw [riemannCurv_lower_formula hg hz i j p q, riemannCurv_lower_formula hg hz p q i j]
  have h1 : dBar j (dHol i (fun w => g w p q)) z = dBar q (dHol p (fun w => g w i j)) z := by
    have heq1 : dHol i (fun w => g w p q) =ᶠ[nhds z] dHol p (fun w => g w i q) := by
      filter_upwards [hg.1.mem_nhds hz] with w hw
      exact hg.2.2.2 w hw i p q
    have heq2 : dBar j (fun w => g w i q) =ᶠ[nhds z] dBar q (fun w => g w i j) := by
      filter_upwards [hg.1.mem_nhds hz] with w hw
      exact kahler_dBar_symm hg hw j i q
    have hc1 : ContDiffAt ℝ 2 (fun w => g w i q) z :=
      (kahler_contDiffAt_g hg hz i q).of_le (by norm_num)
    have hc2 : ContDiffAt ℝ 2 (fun w => g w i j) z :=
      (kahler_contDiffAt_g hg hz i j).of_le (by norm_num)
    calc dBar j (dHol i (fun w => g w p q)) z
        = dBar j (dHol p (fun w => g w i q)) z := dBar_congr heq1
      _ = dHol p (dBar j (fun w => g w i q)) z := (dHol_dBar_comm p j hc1).symm
      _ = dHol p (dBar q (fun w => g w i j)) z := dHol_congr heq2
      _ = dBar q (dHol p (fun w => g w i j)) z := dHol_dBar_comm p q hc2
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  rw [hg.2.2.2 z hz i p l, kahler_dBar_symm hg hz j m q]

lemma riemannCurv_lower_conj {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (i j p q : Fin n) :
    starRingEnd ℂ (∑ k : Fin n, riemannCurv g z i j p k * g z k q) =
      ∑ k : Fin n, riemannCurv g z j i q k * g z k p := by
  rw [riemannCurv_lower_formula hg hz i j p q, riemannCurv_lower_formula hg hz j i q p]
  have heq_g : ∀ a b, (fun w => starRingEnd ℂ (g w a b)) =ᶠ[nhds z] (fun w => g w b a) := by
    intro a b
    filter_upwards [hg.1.mem_nhds hz] with w hw
    exact isHermitian_entry (hg.2.2.1 w hw).1 b a
  have h1 : starRingEnd ℂ (dBar j (dHol i (fun w => g w p q)) z) =
      dBar i (dHol j (fun w => g w q p)) z := by
    have hd : DifferentiableAt ℝ (dHol i (fun w => g w p q)) z :=
      (contDiffAt_dHol (m := 3) i (kahler_contDiffAt_g hg hz p q)).differentiableAt (by norm_num)
    have hst : (fun w => starRingEnd ℂ (dHol i (fun w' => g w' p q) w)) =ᶠ[nhds z]
        dBar i (fun w => g w q p) := by
      filter_upwards [hg.1.mem_nhds hz] with w hw
      rw [star_dHol i ((kahler_contDiffAt_g hg hw p q).differentiableAt (by norm_num))]
      exact dBar_congr (by filter_upwards [hg.1.mem_nhds hw] with w' hw'; exact isHermitian_entry (hg.2.2.1 w' hw').1 q p)
    rw [star_dBar j hd, dHol_congr hst, dHol_dBar_comm j i ((kahler_contDiffAt_g hg hz q p).of_le (by norm_num))]
  rw [map_add, map_neg, h1, map_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_mul, isHermitian_entry (posDef_inv_isHermitian (hg.2.2.1 z hz)) l m]
  rw [star_dHol i ((kahler_contDiffAt_g hg hz p m).differentiableAt (by norm_num)),
      dBar_congr (heq_g p m)]
  rw [star_dBar j ((kahler_contDiffAt_g hg hz l q).differentiableAt (by norm_num)),
      dHol_congr (heq_g l q)]
  ring

lemma ricciEndo_eq_contract {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (p k : Fin n) :
    ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α * riemannCurv g z α β p k = ricciEndo g z p k := by
  have h1 : ∀ α β, riemannCurv g z α β p k =
      ∑ q : Fin n, (∑ m : Fin n, riemannCurv g z α β p m * g z m q) * (g z)⁻¹ q k := by
    intro α β
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ m, ∑ q : Fin n, riemannCurv g z α β p m * g z m q * (g z)⁻¹ q k =
        riemannCurv g z α β p m * (g z * (g z)⁻¹) m k := by
      intro m; rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [this, posDef_mul_inv (hg.2.2.1 z hz), Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simp
  have hR_ric : ∀ q, ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
      (∑ m : Fin n, riemannCurv g z α β p m * g z m q) = ricciCurv g z p q := by
    intro q
    simp_rw [riemannCurv_lower_symm hg hz _ _ p q]
    have : ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
        (∑ m : Fin n, riemannCurv g z p q α m * g z m β) =
        ∑ α : Fin n, ∑ m : Fin n, riemannCurv g z p q α m * (g z * (g z)⁻¹) m α := by
      refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [this]
    simp_rw [posDef_mul_inv (hg.2.2.1 z hz), Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simp [ricciCurv]
  calc ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α * riemannCurv g z α β p k
      = ∑ α : Fin n, ∑ β : Fin n, ∑ q : Fin n,
          (g z)⁻¹ β α * (∑ m : Fin n, riemannCurv g z α β p m * g z m q) * (g z)⁻¹ q k := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            rw [h1 α β, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ q : Fin n, (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          (∑ m : Fin n, riemannCurv g z α β p m * g z m q)) * (g z)⁻¹ q k := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
    _ = ∑ q : Fin n, ricciCurv g z p q * (g z)⁻¹ q k := by
            refine Finset.sum_congr rfl fun q _ => by rw [hR_ric q]
    _ = ricciEndo g z p k := by rw [ricciEndo, Matrix.mul_apply]

lemma ricciCurv_isHermitian {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) :
    (ricciCurv g z).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Complex.star_def]
  have hR_ric : ∀ a b, ricciCurv g z a b =
      ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
        (∑ m : Fin n, riemannCurv g z α β a m * g z m b) := by
    intro a b
    simp_rw [riemannCurv_lower_symm hg hz _ _ a b]
    have : ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
        (∑ m : Fin n, riemannCurv g z a b α m * g z m β) =
        ∑ α : Fin n, ∑ m : Fin n, riemannCurv g z a b α m * (g z * (g z)⁻¹) m α := by
      refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [this]
    simp_rw [posDef_mul_inv (hg.2.2.1 z hz), Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simp [ricciCurv]
  rw [hR_ric j i, hR_ric i j, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_mul, isHermitian_entry (posDef_inv_isHermitian (hg.2.2.1 z hz)) α β,
    riemannCurv_lower_conj hg hz α β j i]

/-- Part 1(a): `Ψ_{ip}^k = g^{l̄ k} ∇̂_i g_{p l̄}`. -/
lemma psiTensor_eq_cov_g {n : ℕ} {U : Set (Fin n → ℂ)}
    {g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) {z : Fin n → ℂ} (hz : z ∈ U) (i p k : Fin n) :
    psiTensor g gHat z i p k =
      ∑ l : Fin n, (g z)⁻¹ l k *
        (dHol i (fun w => g w p l) z - ∑ m : Fin n, christoffel gHat z i p m * g z m l) := by
  unfold psiTensor
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ m, ∑ l : Fin n, (g z)⁻¹ l k * (christoffel gHat z i p m * g z m l) =
      christoffel gHat z i p m * (g z * (g z)⁻¹) m k := by
    intro m; rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [this, posDef_mul_inv (hg.2.2.1 z hz), Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Part 1(b): Full Calabi `C³` Bochner identity for `Δ_g S`. -/
lemma calabi_bochner {n : ℕ} {U : Set (Fin n → ℂ)}
    {g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) (hgH : IsKahlerMetric U gHat)
    {z : Fin n → ℂ} (hz : z ∈ U) :
    lapReal g (calabiS g gHat) z =
      2 * (tensorInner (g z) (g z)⁻¹
            (lapTensor12 g (psiTensor g gHat) z) (psiTensor g gHat z)).re
      + normBarGradPsiSq g gHat z
      + normGradPsiSq g gHat z
      + ricciTerms (g z) (g z)⁻¹ (ricciCurv g z) (psiTensor g gHat z) := by
  let Ψ := psiTensor g gHat
  have hΨ_c3 : ∀ w ∈ U, ∀ i p k, ContDiffAt ℝ 3 (fun w' => Ψ w' i p k) w :=
    fun w hw i p k => kahler_contDiffAt_psi hg hgH hw i p k
  have hΨ_c2 : ∀ i p k, ContDiffAt ℝ 2 (fun w' => Ψ w' i p k) z :=
    fun i p k => (hΨ_c3 z hz i p k).of_le (by norm_num)
  have hΨ_d : ∀ i p k, DifferentiableAt ℝ (fun w' => Ψ w' i p k) z :=
    fun i p k => (hΨ_c2 i p k).differentiableAt (by norm_num)
  have hbar_d : ∀ β i p k, DifferentiableAt ℝ (fun w => covBar12 Ψ w β i p k) z :=
    fun β i p k => (contDiffAt_dBar (m := 1) β (hΨ_c2 i p k)).differentiableAt (by norm_num)
  have hhol_d : ∀ β i p k, DifferentiableAt ℝ (fun w => covHol12 g Ψ w β i p k) z := by
    intro β i p k
    unfold covHol12
    have h1 := (contDiffAt_dHol (m := 1) β (hΨ_c2 i p k)).differentiableAt (by norm_num)
    have hG := fun a b c => (kahler_contDiffAt_christoffel hg hz a b c).differentiableAt (by norm_num)
    exact ((h1.fun_add (DifferentiableAt.fun_sum fun m _ => (hG β m k).fun_mul (hΨ_d i p m))).fun_sub
      (DifferentiableAt.fun_sum fun m _ => (hG β i m).fun_mul (hΨ_d m p k))).fun_sub
      (DifferentiableAt.fun_sum fun m _ => (hG β p m).fun_mul (hΨ_d i m k))
  -- (calabiS w : ℂ) = tensorInner (g w) (g w)⁻¹ (Ψ w) (Ψ w) on U
  have hS_eq : (fun w => (calabiS g gHat w : ℂ)) =ᶠ[nhds z]
      (fun w => tensorInner (g w) (g w)⁻¹ (Ψ w) (Ψ w)) := by
    filter_upwards [hg.1.mem_nhds hz] with w hw
    unfold calabiS tensorNormSq
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im, tensorInner_self_im_zero (hg.2.2.1 w hw)]
  -- dBar β S on a neighborhood of z
  have hdBar_S : ∀ β, dBar β (fun w => (calabiS g gHat w : ℂ)) =ᶠ[nhds z]
      (fun w => tensorInner (g w) (g w)⁻¹ (covBar12 Ψ w β) (Ψ w) +
                tensorInner (g w) (g w)⁻¹ (Ψ w) (covHol12 g Ψ w β)) := by
    intro β
    filter_upwards [hg.1.mem_nhds hz] with w hw
    have hS_eq_w : (fun w' => (calabiS g gHat w' : ℂ)) =ᶠ[nhds w]
        (fun w' => tensorInner (g w') (g w')⁻¹ (Ψ w') (Ψ w')) := by
      filter_upwards [hg.1.mem_nhds hw] with w' hw'
      unfold calabiS tensorNormSq
      apply Complex.ext
      · rfl
      · simp only [Complex.ofReal_im, tensorInner_self_im_zero (hg.2.2.1 w' hw')]
    rw [dBar_congr hS_eq_w]
    exact dBar_tensorInner hg hw
      (fun i p k => (hΨ_c3 w hw i p k).differentiableAt (by norm_num))
      (fun i p k => (hΨ_c3 w hw i p k).differentiableAt (by norm_num)) β
  -- Differentiability of the two summands in dBar β S at z
  have hd_inner : ∀ (A B : (Fin n → ℂ) → Tensor12 n),
      (∀ i p k, DifferentiableAt ℝ (fun w => A w i p k) z) →
      (∀ j q l, DifferentiableAt ℝ (fun w => B w j q l) z) →
      DifferentiableAt ℝ (fun w => tensorInner (g w) (g w)⁻¹ (A w) (B w)) z := by
    intro A B hA hB
    unfold tensorInner
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
      DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => ?_
    exact (((((kahler_contDiffAt_gInv hg hz j i).differentiableAt (by norm_num)).fun_mul
      ((kahler_contDiffAt_gInv hg hz q p).differentiableAt (by norm_num))).fun_mul
      ((kahler_contDiffAt_g hg hz k l).differentiableAt (by norm_num))).fun_mul
      (hA i p k)).fun_mul (Complex.conjCLE.differentiableAt.comp z (hB j q l))
  -- Expand dHol α (dBar β S) at z
  have hddS : ∀ α β,
      dHol α (dBar β (fun w => (calabiS g gHat w : ℂ))) z =
      tensorInner (g z) (g z)⁻¹ (covHol12 g (fun w => covBar12 Ψ w β) z α) (Ψ z) +
      tensorInner (g z) (g z)⁻¹ (covBar12 Ψ z β) (covBar12 Ψ z α) +
      tensorInner (g z) (g z)⁻¹ (covHol12 g Ψ z α) (covHol12 g Ψ z β) +
      tensorInner (g z) (g z)⁻¹ (Ψ z) (covBar12 (fun w => covHol12 g Ψ w β) z α) := by
    intro α β
    rw [dHol_congr (hdBar_S β)]
    rw [dHol_add α (hd_inner _ _ (hbar_d β) hΨ_d) (hd_inner _ _ hΨ_d (hhol_d β))]
    rw [dHol_tensorInner hg hz (hbar_d β) hΨ_d α, dHol_tensorInner hg hz hΨ_d (hhol_d β) α]
    ring
  -- Now substitute into lapReal and split into 4 sums
  unfold lapReal normBarGradPsiSq normGradPsiSq
  simp_rw [hddS, mul_add, Finset.sum_add_distrib]
  -- Term 1 equals tensorInner (lapTensor12 g Ψ z) (Ψ z)
  have hTerm1 :
      ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
        tensorInner (g z) (g z)⁻¹ (covHol12 g (fun w => covBar12 Ψ w β) z α) (Ψ z) =
      tensorInner (g z) (g z)⁻¹ (lapTensor12 g Ψ z) (Ψ z) := by
    unfold tensorInner lapTensor12
    symm
    have hexp : ∀ i j p q k l,
        (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l *
          (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α * covHol12 g (fun w => covBar12 Ψ w β) z α i p k) *
          starRingEnd ℂ (Ψ z j q l) =
        ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          ((g z)⁻¹ j i * (g z)⁻¹ q p * g z k l *
            covHol12 g (fun w => covBar12 Ψ w β) z α i p k * starRingEnd ℂ (Ψ z j q l)) := by
      intro i j p q k l
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    simp_rw [hexp]
    rw [sum6_pull_out]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [sum6_pull_out]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum]
  -- Term 4: apply ricci_comm_12 (with β holomorphic, α antiholomorphic!)
  have hTerm4 :
      (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
        tensorInner (g z) (g z)⁻¹ (Ψ z) (covBar12 (fun w => covHol12 g Ψ w β) z α)) =
      starRingEnd ℂ (tensorInner (g z) (g z)⁻¹ (lapTensor12 g Ψ z) (Ψ z)) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        raiseRicci (g z)⁻¹ (ricciCurv g z) j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
          starRingEnd ℂ (Ψ z j q l)) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (g z)⁻¹ j i * raiseRicci (g z)⁻¹ (ricciCurv g z) q p * g z k l * Ψ z i p k *
          starRingEnd ℂ (Ψ z j q l)) -
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (g z)⁻¹ j i * (g z)⁻¹ q p * ricciCurv g z k l * Ψ z i p k *
          starRingEnd ℂ (Ψ z j q l)) := by
    have hcomm : ∀ α β j q l,
        covBar12 (fun w => covHol12 g Ψ w β) z α j q l =
        covHol12 g (fun w => covBar12 Ψ w α) z β j q l -
          ∑ m : Fin n, riemannCurv g z β α m l * Ψ z j q m +
          ∑ m : Fin n, riemannCurv g z β α j m * Ψ z m q l +
          ∑ m : Fin n, riemannCurv g z β α q m * Ψ z j m l := by
      intro α β j q l
      have hc := ricci_comm_12 hg hz hΨ_c2 β α j q l
      linear_combination -hc
    have hstar_lap :
        starRingEnd ℂ (tensorInner (g z) (g z)⁻¹ (lapTensor12 g Ψ z) (Ψ z)) =
        ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          tensorInner (g z) (g z)⁻¹ (Ψ z) (covHol12 g (fun w => covBar12 Ψ w α) z β) := by
      rw [← hTerm1, map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, isHermitian_entry (posDef_inv_isHermitian (hg.2.2.1 z hz)) α β,
        tensorInner_conj_symm (hg.2.2.1 z hz)]
    -- Contract curvature terms using ricciEndo_eq_contract
    have hcontract_star : ∀ a b,
        ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α * starRingEnd ℂ (riemannCurv g z β α a b) =
        starRingEnd ℂ (ricciEndo g z a b) := by
      intro a b
      rw [← ricciEndo_eq_contract hg hz a b, map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, isHermitian_entry (posDef_inv_isHermitian (hg.2.2.1 z hz)) α β]
    have hRic_lower : ∀ k m,
        ∑ l : Fin n, g z k l * starRingEnd ℂ (ricciEndo g z m l) = ricciCurv g z k m := by
      intro k m
      have : ∀ l, starRingEnd ℂ (ricciEndo g z m l) =
          ∑ r : Fin n, (g z)⁻¹ l r * ricciCurv g z r m := by
        intro l
        rw [ricciEndo, Matrix.mul_apply, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, isHermitian_entry (ricciCurv_isHermitian hg hz) r m,
          isHermitian_entry (posDef_inv_isHermitian (hg.2.2.1 z hz)) l r, mul_comm]
      simp_rw [this, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hmul : ∀ r, ∑ l : Fin n, g z k l * ((g z)⁻¹ l r * ricciCurv g z r m) =
          (g z * (g z)⁻¹) k r * ricciCurv g z r m := by
        intro r; rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hmul, posDef_mul_inv (hg.2.2.1 z hz), Matrix.one_apply, ite_mul, one_mul, zero_mul]
      simp
    have hRic_raise : ∀ m i,
        ∑ j : Fin n, (g z)⁻¹ j i * starRingEnd ℂ (ricciEndo g z j m) =
        raiseRicci (g z)⁻¹ (ricciCurv g z) m i := by
      intro m i
      have : ∀ j, starRingEnd ℂ (ricciEndo g z j m) =
          ∑ r : Fin n, (g z)⁻¹ m r * ricciCurv g z r j := by
        intro j
        rw [ricciEndo, Matrix.mul_apply, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, isHermitian_entry (ricciCurv_isHermitian hg hz) r j,
          isHermitian_entry (posDef_inv_isHermitian (hg.2.2.1 z hz)) m r, mul_comm]
      unfold raiseRicci
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [this j, Matrix.mul_apply, mul_comm]
    -- Expand Term 4 using hcomm
    have hexpand4 :
        (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          tensorInner (g z) (g z)⁻¹ (Ψ z) (covBar12 (fun w => covHol12 g Ψ w β) z α)) =
        (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          tensorInner (g z) (g z)⁻¹ (Ψ z) (covHol12 g (fun w => covBar12 Ψ w α) z β)) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
            ∑ m : Fin n, starRingEnd ℂ (ricciEndo g z m l) * starRingEnd ℂ (Ψ z j q m)) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
            ∑ m : Fin n, starRingEnd ℂ (ricciEndo g z j m) * starRingEnd ℂ (Ψ z m q l)) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
            ∑ m : Fin n, starRingEnd ℂ (ricciEndo g z q m) * starRingEnd ℂ (Ψ z j m l)) := by
      -- Pull α, β inside the 6-fold sum and apply hcontract_star
      have hpull : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ),
          (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
            ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              F α β i j p q k l) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α * F α β i j p q k l := by
        intro F
        symm
        rw [sum6_pull_out]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sum6_pull_out]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp only [Finset.mul_sum]
      -- Split tensorInner using tensorInner_add_right / sub_right (avoids slow 8-deep simp_rw)
      have hsplit_inner : ∀ α β,
          tensorInner (g z) (g z)⁻¹ (Ψ z) (covBar12 (fun w => covHol12 g Ψ w β) z α) =
          tensorInner (g z) (g z)⁻¹ (Ψ z) (covHol12 g (fun w => covBar12 Ψ w α) z β) -
          tensorInner (g z) (g z)⁻¹ (Ψ z) (fun j q l => ∑ m : Fin n, riemannCurv g z β α m l * Ψ z j q m) +
          tensorInner (g z) (g z)⁻¹ (Ψ z) (fun j q l => ∑ m : Fin n, riemannCurv g z β α j m * Ψ z m q l) +
          tensorInner (g z) (g z)⁻¹ (Ψ z) (fun j q l => ∑ m : Fin n, riemannCurv g z β α q m * Ψ z j m l) := by
        intro α β
        have hfun : covBar12 (fun w => covHol12 g Ψ w β) z α =
            fun j q l =>
              ((covHol12 g (fun w => covBar12 Ψ w α) z β j q l -
                ∑ m : Fin n, riemannCurv g z β α m l * Ψ z j q m) +
                ∑ m : Fin n, riemannCurv g z β α j m * Ψ z m q l) +
                ∑ m : Fin n, riemannCurv g z β α q m * Ψ z j m l := by
          ext j q l; exact hcomm α β j q l
        rw [hfun, tensorInner_add_right, tensorInner_add_right, tensorInner_sub_right]
      simp_rw [hsplit_inner, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcontract_inner : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ)
          (C : Fin n → Fin n → Fin n → Fin n → ℂ)
          (hFC : ∀ j q l m, ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
            starRingEnd ℂ (F α β j q l m) = C j q l m),
          (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
            tensorInner (g z) (g z)⁻¹ (Ψ z) (fun j q l => ∑ m : Fin n, F α β j q l m)) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k * ∑ m : Fin n, C j q l m := by
        intro F C hFC
        unfold tensorInner
        rw [hpull]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        simp_rw [map_sum, Finset.mul_sum]
        conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← hFC j q l m, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [hcontract_inner
            (fun α β j q l m => riemannCurv g z β α m l * Ψ z j q m)
            (fun j q l m => starRingEnd ℂ (ricciEndo g z m l) * starRingEnd ℂ (Ψ z j q m))
            (fun j q l m => by
              rw [← hcontract_star m l, Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun β _ => by rw [map_mul]; ring),
          hcontract_inner
            (fun α β j q l m => riemannCurv g z β α j m * Ψ z m q l)
            (fun j q l m => starRingEnd ℂ (ricciEndo g z j m) * starRingEnd ℂ (Ψ z m q l))
            (fun j q l m => by
              rw [← hcontract_star j m, Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun β _ => by rw [map_mul]; ring),
          hcontract_inner
            (fun α β j q l m => riemannCurv g z β α q m * Ψ z j m l)
            (fun j q l m => starRingEnd ℂ (ricciEndo g z q m) * starRingEnd ℂ (Ψ z j m l))
            (fun j q l m => by
              rw [← hcontract_star q m, Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun β _ => by rw [map_mul]; ring)]
    -- Reindex the 3 Ricci sums using hRic_lower and hRic_raise
    have hS1 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
            ∑ m : Fin n, starRingEnd ℂ (ricciEndo g z m l) * starRingEnd ℂ (Ψ z j q m)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (g z)⁻¹ j i * (g z)⁻¹ q p * ricciCurv g z k l * Ψ z i p k *
            starRingEnd ℂ (Ψ z j q l) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun k _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← hRic_lower k m]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hS2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
            ∑ m : Fin n, starRingEnd ℂ (ricciEndo g z j m) * starRingEnd ℂ (Ψ z m q l)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          raiseRicci (g z)⁻¹ (ricciCurv g z) j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
            starRingEnd ℂ (Ψ z j q l) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum]
      have hpull : ∀ j, (∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
          (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
            (starRingEnd ℂ (ricciEndo g z j m) * starRingEnd ℂ (Ψ z m q l))) =
          ∑ m : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
              (starRingEnd ℂ (ricciEndo g z j m) * starRingEnd ℂ (Ψ z m q l)) := by
        intro j; symm
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      simp_rw [hpull]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hRic_raise m i]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hS3 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
            ∑ m : Fin n, starRingEnd ℂ (ricciEndo g z q m) * starRingEnd ℂ (Ψ z j m l)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (g z)⁻¹ j i * raiseRicci (g z)⁻¹ (ricciCurv g z) q p * g z k l * Ψ z i p k *
            starRingEnd ℂ (Ψ z j q l) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.mul_sum]
      have hpull : ∀ q, (∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
          (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
            (starRingEnd ℂ (ricciEndo g z q m) * starRingEnd ℂ (Ψ z j m l))) =
          ∑ m : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (g z)⁻¹ j i * (g z)⁻¹ q p * g z k l * Ψ z i p k *
              (starRingEnd ℂ (ricciEndo g z q m) * starRingEnd ℂ (Ψ z j m l)) := by
        intro q; symm
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      simp_rw [hpull]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hRic_raise m p]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hexpand4, ← hstar_lap, hS1, hS2, hS3]
    ring
  rw [hTerm1, hTerm4]
  unfold ricciTerms
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re]
  ring

/-- Kähler second Bianchi identity & rough Laplacian formula (Part 1c). -/
lemma lapTensor12_psi_eq {n : ℕ} {U : Set (Fin n → ℂ)}
    {g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) (hgH : IsKahlerMetric U gHat)
    {z : Fin n → ℂ} (hz : z ∈ U) (i p k : Fin n) :
    lapTensor12 g (psiTensor g gHat) z i p k =
      -covHolEndo g (ricciEndo g) z i p k +
        ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          covHol12 g (fun w i' p' k' => riemannCurv gHat w i' β p' k') z α i p k := by
  -- Step 1: ∂_α Γ_{ip}^k + ∑_m Γ_{α m}^k Γ_{ip}^m is symmetric in (α, i) on U
  have hG_symm : ∀ w ∈ U, ∀ α i' p' k',
      dHol α (fun w' => christoffel g w' i' p' k') w +
        ∑ m : Fin n, christoffel g w α m k' * christoffel g w i' p' m =
      dHol i' (fun w' => christoffel g w' α p' k') w +
        ∑ m : Fin n, christoffel g w i' m k' * christoffel g w α p' m := by
    intro w hw α i' p' k'
    have hform : ∀ a b,
        dHol a (fun w' => christoffel g w' b p' k') w +
          ∑ m : Fin n, christoffel g w a m k' * christoffel g w b p' m =
        ∑ l : Fin n, (g w)⁻¹ l k' * dHol a (dHol b (fun w' => g w' p' l)) w := by
      intro a b
      have hd1 : ∀ l, DifferentiableAt ℝ (fun w' => (g w')⁻¹ l k') w := fun l =>
        (kahler_contDiffAt_gInv hg hw l k').differentiableAt (by norm_num)
      have hd2 : ∀ l, DifferentiableAt ℝ (dHol b (fun w' => g w' p' l)) w := fun l =>
        (contDiffAt_dHol (m := 3) b (kahler_contDiffAt_g hg hw p' l)).differentiableAt (by norm_num)
      have hterm1 : dHol a (fun w' => christoffel g w' b p' k') w =
          (∑ l : Fin n, (-(∑ m : Fin n, (g w)⁻¹ l m * christoffel g w a m k')) *
            dHol b (fun w' => g w' p' l) w) +
          ∑ l : Fin n, (g w)⁻¹ l k' * dHol a (dHol b (fun w' => g w' p' l)) w := by
        change dHol a (fun w' => ∑ l : Fin n, (g w')⁻¹ l k' * dHol b (fun w'' => g w'' p' l) w') w = _
        rw [dHol_finset_sum _ a (fun l _ => (hd1 l).fun_mul (hd2 l))]
        simp_rw [dHol_mul a (hd1 _) (hd2 _), dHol_gInv hg hw a, Finset.sum_add_distrib]
      have hcancel :
          (∑ l : Fin n, (-(∑ m : Fin n, (g w)⁻¹ l m * christoffel g w a m k')) *
            dHol b (fun w' => g w' p' l) w) +
          (∑ m : Fin n, christoffel g w a m k' * christoffel g w b p' m) = 0 := by
        have hch : ∀ m, christoffel g w b p' m = ∑ l : Fin n, (g w)⁻¹ l m * dHol b (fun w' => g w' p' l) w :=
          fun _ => rfl
        simp_rw [hch, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have : (∑ m : Fin n, ∑ l : Fin n, (g w)⁻¹ l m * christoffel g w a m k' *
            dHol b (fun w' => g w' p' l) w) =
            ∑ m : Fin n, ∑ l : Fin n, christoffel g w a m k' *
              ((g w)⁻¹ l m * dHol b (fun w' => g w' p' l) w) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
        rw [this, neg_add_cancel]
      linear_combination hterm1 + hcancel
    rw [hform α i', hform i' α]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dHol_dHol_comm α i' ((kahler_contDiffAt_g hg hw p' l).of_le (by norm_num))]
  -- Step 2: Apply -dBar β to get Kähler second Bianchi identity
  have hBianchi : ∀ α β,
      covHol12 g (fun w i' p' k' => riemannCurv g w i' β p' k') z α i p k =
      dHol i (fun w => riemannCurv g w α β p k) z
        + ∑ m : Fin n, christoffel g z i m k * riemannCurv g z α β p m
        - ∑ m : Fin n, christoffel g z i α m * riemannCurv g z m β p k
        - ∑ m : Fin n, christoffel g z i p m * riemannCurv g z α β m k := by
    intro α β
    have heq : (fun w => dHol α (fun w' => christoffel g w' i p k) w +
          ∑ m : Fin n, christoffel g w α m k * christoffel g w i p m) =ᶠ[nhds z]
        (fun w => dHol i (fun w' => christoffel g w' α p k) w +
          ∑ m : Fin n, christoffel g w i m k * christoffel g w α p m) := by
      filter_upwards [hg.1.mem_nhds hz] with w hw
      exact hG_symm w hw α i p k
    have hd_G : ∀ a b c, DifferentiableAt ℝ (fun w => christoffel g w a b c) z := fun a b c =>
      (kahler_contDiffAt_christoffel hg hz a b c).differentiableAt (by norm_num)
    have hGc2 : ∀ a b c, ContDiffAt ℝ 2 (fun w => christoffel g w a b c) z := fun a b c =>
      (kahler_contDiffAt_christoffel hg hz a b c).of_le (by norm_num)
    have hdb := congrArg Neg.neg (dBar_congr (j := β) heq)
    have hexp_side : ∀ a b,
        -dBar β (fun w => dHol a (fun w' => christoffel g w' b p k) w +
          ∑ m : Fin n, christoffel g w a m k * christoffel g w b p m) z =
        dHol a (fun w => riemannCurv g w b β p k) z +
          ∑ m : Fin n, riemannCurv g z a β m k * christoffel g z b p m +
          ∑ m : Fin n, christoffel g z a m k * riemannCurv g z b β p m := by
      intro a b
      have hd1 : DifferentiableAt ℝ (dHol a (fun w' => christoffel g w' b p k)) z :=
        (contDiffAt_dHol (m := 1) a (hGc2 b p k)).differentiableAt (by norm_num)
      have hd2 : DifferentiableAt ℝ (fun w => ∑ m : Fin n, christoffel g w a m k * christoffel g w b p m) z :=
        DifferentiableAt.fun_sum fun m _ => (hd_G a m k).fun_mul (hd_G b p m)
      rw [dBar_add β hd1 hd2, dBar_finset_sum _ β (fun m _ => (hd_G a m k).fun_mul (hd_G b p m))]
      simp_rw [dBar_mul β (hd_G _ _ _) (hd_G _ _ _), Finset.sum_add_distrib]
      rw [← dHol_dBar_comm a β (hGc2 b p k)]
      have hneg_hol : -dHol a (dBar β (fun w' => christoffel g w' b p k)) z =
          dHol a (fun w => riemannCurv g w b β p k) z := by
        unfold riemannCurv; rw [dHol_neg]
      rw [← hneg_hol]
      unfold riemannCurv
      simp_rw [neg_mul, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hexp_side α i, hexp_side i α] at hdb
    unfold covHol12
    have hsym_ai : christoffel g z α i = christoffel g z i α := by
      ext m; exact christoffel_symm hg hz α i m
    have hsum_ai : (∑ m : Fin n, christoffel g z α i m * riemannCurv g z m β p k) =
        ∑ m : Fin n, christoffel g z i α m * riemannCurv g z m β p k :=
      Finset.sum_congr rfl fun m _ => by rw [christoffel_symm hg hz α i m]
    have hsum_p1 : (∑ m : Fin n, riemannCurv g z i β m k * christoffel g z α p m) =
        ∑ m : Fin n, christoffel g z α p m * riemannCurv g z i β m k :=
      Finset.sum_congr rfl fun m _ => mul_comm _ _
    have hsum_p2 : (∑ m : Fin n, riemannCurv g z α β m k * christoffel g z i p m) =
        ∑ m : Fin n, christoffel g z i p m * riemannCurv g z α β m k :=
      Finset.sum_congr rfl fun m _ => mul_comm _ _
    linear_combination hdb - hsum_ai + hsum_p1 - hsum_p2
  -- Step 3: Contract Bianchi with g^{β̄ α} to get covHolEndo g (ricciEndo g)
  have hcontract_R :
      ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
        covHol12 g (fun w i' p' k' => riemannCurv g w i' β p' k') z α i p k =
      covHolEndo g (ricciEndo g) z i p k := by
    simp_rw [hBianchi, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hd_gi : ∀ β α, DifferentiableAt ℝ (fun w => (g w)⁻¹ β α) z := fun β α =>
      (kahler_contDiffAt_gInv hg hz β α).differentiableAt (by norm_num)
    have hd_R : ∀ α β, DifferentiableAt ℝ (fun w => riemannCurv g w α β p k) z := fun α β =>
      (kahler_contDiffAt_riemann hg hz α β p k).differentiableAt (by norm_num)
    have hRic_dHol :
        dHol i (fun w => ricciEndo g w p k) z =
        (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α * dHol i (fun w => riemannCurv g w α β p k) z) -
        (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          ∑ m : Fin n, christoffel g z i α m * riemannCurv g z m β p k) := by
      have heq_ric : (fun w => ricciEndo g w p k) =ᶠ[nhds z]
          (fun w => ∑ α : Fin n, ∑ β : Fin n, (g w)⁻¹ β α * riemannCurv g w α β p k) := by
        filter_upwards [hg.1.mem_nhds hz] with w hw
        exact (ricciEndo_eq_contract hg hw p k).symm
      rw [dHol_congr heq_ric]
      rw [dHol_finset_sum _ i (fun α _ => DifferentiableAt.fun_sum fun β _ => (hd_gi β α).fun_mul (hd_R α β))]
      simp_rw [dHol_finset_sum _ i (fun β _ => (hd_gi β _).fun_mul (hd_R _ β))]
      simp_rw [dHol_mul i (hd_gi _ _) (hd_R _ _), Finset.sum_add_distrib]
      have hterm_gi :
          (∑ α : Fin n, ∑ β : Fin n, dHol i (fun w => (g w)⁻¹ β α) z * riemannCurv g z α β p k) =
          -(∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
            ∑ m : Fin n, christoffel g z i α m * riemannCurv g z m β p k) := by
        simp_rw [dHol_gInv hg hz i, neg_mul, Finset.sum_neg_distrib]
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        -- LHS: ∑ α β m, g⁻¹ β m * Γ i m α * R α β p k
        -- RHS: ∑ α β m, g⁻¹ β α * (Γ i α m * R m β p k)
        have hswap1 : ∀ (F : Fin n → Fin n → Fin n → ℂ),
            (∑ α : Fin n, ∑ β : Fin n, ∑ m : Fin n, F α β m) =
            ∑ m : Fin n, ∑ β : Fin n, ∑ α : Fin n, F α β m := by
          intro F
          conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        rw [hswap1]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun m _ => by ring
      rw [hterm_gi]; ring
    have hT2 :
        (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          ∑ m : Fin n, christoffel g z i m k * riemannCurv g z α β p m) =
        ∑ m : Fin n, christoffel g z i m k * ricciEndo g z p m := by
      simp_rw [Finset.mul_sum]
      conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← ricciEndo_eq_contract hg hz p m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    have hT4 :
        (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          ∑ m : Fin n, christoffel g z i p m * riemannCurv g z α β m k) =
        ∑ m : Fin n, christoffel g z i p m * ricciEndo g z m k := by
      simp_rw [Finset.mul_sum]
      conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← ricciEndo_eq_contract hg hz m k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    unfold covHolEndo
    linear_combination -hRic_dHol + hT2 - hT4
  -- Step 4: Combine with covBar12 (psiTensor g gHat) = -R + R̂
  unfold lapTensor12
  have hbar_psi : ∀ α β,
      covHol12 g (fun w => covBar12 (psiTensor g gHat) w β) z α i p k =
      -covHol12 g (fun w i' p' k' => riemannCurv g w i' β p' k') z α i p k +
        covHol12 g (fun w i' p' k' => riemannCurv gHat w i' β p' k') z α i p k := by
    intro α β
    have heq_bar : ∀ i' p' k', (fun w => covBar12 (psiTensor g gHat) w β i' p' k') =ᶠ[nhds z]
        (fun w => -riemannCurv g w i' β p' k' + riemannCurv gHat w i' β p' k') := by
      intro i' p' k'
      filter_upwards [hg.1.mem_nhds hz] with w hw
      unfold covBar12 psiTensor riemannCurv
      rw [dBar_sub β ((kahler_contDiffAt_christoffel hg hw i' p' k').differentiableAt (by norm_num))
        ((kahler_contDiffAt_christoffel hgH hw i' p' k').differentiableAt (by norm_num))]
      ring
    unfold covHol12
    rw [dHol_congr (heq_bar i p k)]
    rw [dHol_add α ((kahler_contDiffAt_riemann hg hz i β p k).differentiableAt (by norm_num)).fun_neg
      ((kahler_contDiffAt_riemann hgH hz i β p k).differentiableAt (by norm_num))]
    rw [dHol_neg]
    have hpt : ∀ i' p' k', covBar12 (psiTensor g gHat) z β i' p' k' =
        -riemannCurv g z i' β p' k' + riemannCurv gHat z i' β p' k' :=
      fun i' p' k' => (heq_bar i' p' k').eq_of_nhds
    simp_rw [hpt, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  simp_rw [hbar_psi, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hcontract_R]

lemma covHolEndo_smul_one {n : ℕ} {U : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (lam : ℂ) (z : Fin n → ℂ) (i p k : Fin n) :
    covHolEndo g (fun _ => lam • (1 : Matrix (Fin n) (Fin n) ℂ)) z i p k = 0 := by
  unfold covHolEndo
  rw [dHol_const]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-! ### Section 4: Kato Inequality & Cutoff Bound (Part 3) -/

lemma sum_bilinear_P {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    (∑ α : Fin n, ∑ β : Fin n, (∑ r : Fin n, starRingEnd ℂ (P β r) * P α r) *
      x α * starRingEnd ℂ (y β)) =
    ∑ r : Fin n, (∑ α : Fin n, P α r * x α) * starRingEnd ℂ (∑ β : Fin n, P β r * y β) := by
  symm
  have h1 : ∀ r, (∑ α : Fin n, P α r * x α) * starRingEnd ℂ (∑ β : Fin n, P β r * y β) =
      ∑ α : Fin n, ∑ β : Fin n, (starRingEnd ℂ (P β r) * P α r) * x α * starRingEnd ℂ (y β) := by
    intro r
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by rw [map_mul]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Finset.sum_mul]

lemma gradNormSq_diag {n : ℕ} {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    {P : Matrix (Fin n) (Fin n) ℂ}
    (hgP : ∀ j i, (g z)⁻¹ j i = ∑ a : Fin n, starRingEnd ℂ (P j a) * P i a)
    {f : (Fin n → ℂ) → ℝ} (hf : DifferentiableAt ℝ f z) :
    gradNormSq g f z =
      ∑ r : Fin n, Complex.normSq (∑ α : Fin n, P α r * dHol α (fun w => (f w : ℂ)) z) := by
  unfold gradNormSq
  have hsum : (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
      dHol α (fun w => (f w : ℂ)) z * dBar β (fun w => (f w : ℂ)) z) =
      ∑ r : Fin n, (∑ α : Fin n, P α r * dHol α (fun w => (f w : ℂ)) z) *
        starRingEnd ℂ (∑ β : Fin n, P β r * dHol β (fun w => (f w : ℂ)) z) := by
    simp_rw [hgP, ← star_dHol_ofReal _ hf]
    exact sum_bilinear_P P (fun α => dHol α (fun w => (f w : ℂ)) z)
      (fun β => dHol β (fun w => (f w : ℂ)) z)
  rw [hsum]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.mul_conj]; simp

lemma gradNormSq_nonneg {n : ℕ} {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    (hg : IsPosDefHermitian (g z)) {f : (Fin n → ℂ) → ℝ} (hf : DifferentiableAt ℝ f z) :
    0 ≤ gradNormSq g f z := by
  obtain ⟨P, _, _, _, _, _, hgP, _, _, _⟩ := simultaneous_diag hg Matrix.isHermitian_zero
  rw [gradNormSq_diag hgP hf]
  exact Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _

lemma sum_quad_tensor_P {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (X : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ α : Fin n, ∑ β : Fin n, (∑ r : Fin n, starRingEnd ℂ (P β r) * P α r) *
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, X α a b c * starRingEnd ℂ (X β a b c)) =
    ∑ r : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      (∑ α : Fin n, P α r * X α a b c) * starRingEnd ℂ (∑ β : Fin n, P β r * X β a b c) := by
  have pull_abc : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℂ),
      (∑ α : Fin n, ∑ β : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F α β a b c) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ α : Fin n, ∑ β : Fin n, F α β a b c := by
    intro F
    have p1 : ∀ α, (∑ β : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F α β a b c) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ β : Fin n, F α β a b c := by
      intro α
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    simp_rw [p1]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have h1 : (∑ α : Fin n, ∑ β : Fin n, (∑ r : Fin n, starRingEnd ℂ (P β r) * P α r) *
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, X α a b c * starRingEnd ℂ (X β a b c)) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ r : Fin n,
        (∑ α : Fin n, P α r * X α a b c) * starRingEnd ℂ (∑ β : Fin n, P β r * X β a b c) := by
    have hexp : ∀ α β, (∑ r : Fin n, starRingEnd ℂ (P β r) * P α r) *
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, X α a b c * starRingEnd ℂ (X β a b c)) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (∑ r : Fin n, starRingEnd ℂ (P β r) * P α r) * X α a b c * starRingEnd ℂ (X β a b c) := by
      intro α β
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hexp]
    rw [pull_abc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => sum_bilinear_P P (fun α => X α a b c) (fun β => X β a b c)
  rw [h1]
  symm
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm

lemma normGradPsiSq_diag {n : ℕ} {g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hgQ : ∀ k l, g z k l = ∑ c : Fin n, Q c k * starRingEnd ℂ (Q c l))
    (hgP : ∀ j i, (g z)⁻¹ j i = ∑ a : Fin n, starRingEnd ℂ (P j a) * P i a) :
    normGradPsiSq g gHat z =
      ∑ r : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        Complex.normSq (∑ α : Fin n, P α r *
          ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            P i a * P p b * Q c k * covHol12 g (psiTensor g gHat) z α i p k) := by
  unfold normGradPsiSq
  simp_rw [tensorInner_diag hgQ hgP, hgP]
  rw [sum_quad_tensor_P P (fun α a b c => ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
    P i a * P p b * Q c k * covHol12 g (psiTensor g gHat) z α i p k)]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.mul_conj]; simp

lemma normBarGradPsiSq_diag {n : ℕ} {g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hgQ : ∀ k l, g z k l = ∑ c : Fin n, Q c k * starRingEnd ℂ (Q c l))
    (hgP : ∀ j i, (g z)⁻¹ j i = ∑ a : Fin n, starRingEnd ℂ (P j a) * P i a) :
    normBarGradPsiSq g gHat z =
      ∑ r : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        Complex.normSq (∑ α : Fin n, starRingEnd ℂ (P α r) *
          ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            P i a * P p b * Q c k * covBar12 (psiTensor g gHat) z α i p k) := by
  unfold normBarGradPsiSq
  simp_rw [tensorInner_diag hgQ hgP, hgP]
  have hswap : (∑ α : Fin n, ∑ β : Fin n, (∑ r : Fin n, starRingEnd ℂ (P β r) * P α r) *
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P i a * P p b * Q c k * covBar12 (psiTensor g gHat) z β i p k) *
        starRingEnd ℂ (∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n, P j a * P q b * Q c l * covBar12 (psiTensor g gHat) z α j q l)) =
      ∑ β : Fin n, ∑ α : Fin n,
        (∑ r : Fin n, starRingEnd ℂ ((P.map (starRingEnd ℂ)) α r) * (P.map (starRingEnd ℂ)) β r) *
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P i a * P p b * Q c k * covBar12 (psiTensor g gHat) z β i p k) *
          starRingEnd ℂ (∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n, P j a * P q b * Q c l * covBar12 (psiTensor g gHat) z α j q l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.map_apply, starRingEnd_self_apply]
    ring
  rw [hswap]
  rw [sum_quad_tensor_P (P.map (starRingEnd ℂ)) (fun β a b c => ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
    P i a * P p b * Q c k * covBar12 (psiTensor g gHat) z β i p k)]
  simp only [Matrix.map_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.mul_conj]; simp

lemma kato_inequality {n : ℕ} {U : Set (Fin n → ℂ)}
    {g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerMetric U g) (hgH : IsKahlerMetric U gHat)
    {z : Fin n → ℂ} (hz : z ∈ U) :
    gradNormSq g (calabiS g gHat) z ≤
      2 * calabiS g gHat z * (normGradPsiSq g gHat z + normBarGradPsiSq g gHat z) := by
  let Ψ := psiTensor g gHat
  have hΨ_d : ∀ i p k, DifferentiableAt ℝ (fun w => Ψ w i p k) z := fun i p k =>
    (kahler_contDiffAt_psi hg hgH hz i p k).differentiableAt (by norm_num)
  have hS_c : (fun w => (calabiS g gHat w : ℂ)) =ᶠ[nhds z]
      (fun w => tensorInner (g w) (g w)⁻¹ (Ψ w) (Ψ w)) := by
    filter_upwards [hg.1.mem_nhds hz] with w hw
    unfold calabiS tensorNormSq
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im, tensorInner_self_im_zero (hg.2.2.1 w hw)]
  have hdHol_S : ∀ α, dHol α (fun w => (calabiS g gHat w : ℂ)) z =
      tensorInner (g z) (g z)⁻¹ (covHol12 g Ψ z α) (Ψ z) +
      tensorInner (g z) (g z)⁻¹ (Ψ z) (covBar12 Ψ z α) := fun α => by
    rw [dHol_congr hS_c]
    exact dHol_tensorInner hg hz hΨ_d hΨ_d α
  obtain ⟨P, Q, _, _, _, hgQ, hgP, _, _, _⟩ := simultaneous_diag (hg.2.2.1 z hz) Matrix.isHermitian_zero
  let Ψt : Fin n → Fin n → Fin n → ℂ :=
    fun a b c => ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P i a * P p b * Q c k * Ψ z i p k
  let DΨ : Fin n → Fin n → Fin n → Fin n → ℂ := fun r a b c =>
    ∑ α : Fin n, P α r * (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
      P i a * P p b * Q c k * covHol12 g Ψ z α i p k)
  let BΨ : Fin n → Fin n → Fin n → Fin n → ℂ := fun r a b c =>
    ∑ α : Fin n, starRingEnd ℂ (P α r) * (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
      P i a * P p b * Q c k * covBar12 Ψ z α i p k)
  have hS_norm : calabiS g gHat z =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Complex.normSq (Ψt a b c) := by
    unfold calabiS tensorNormSq
    rw [tensorInner_diag hgQ hgP]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    change (Ψt a b c * starRingEnd ℂ (Ψt a b c)).re = Complex.normSq (Ψt a b c)
    rw [Complex.mul_conj]; simp
  have hGrad_norm : normGradPsiSq g gHat z =
      ∑ r : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Complex.normSq (DΨ r a b c) :=
    normGradPsiSq_diag hgQ hgP
  have hBarGrad_norm : normBarGradPsiSq g gHat z =
      ∑ r : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Complex.normSq (BΨ r a b c) :=
    normBarGradPsiSq_diag hgQ hgP
  let u : Fin n → ℂ := fun r =>
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, DΨ r a b c * starRingEnd ℂ (Ψt a b c)
  let v : Fin n → ℂ := fun r =>
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Ψt a b c * starRingEnd ℂ (BΨ r a b c)
  have hcoeff : ∀ r, ∑ α : Fin n, P α r * dHol α (fun w => (calabiS g gHat w : ℂ)) z = u r + v r := by
    intro r
    simp_rw [hdHol_S, mul_add, Finset.sum_add_distrib, tensorInner_diag hgQ hgP]
    congr 1
    · simp only [u, DΨ, Ψt]
      have hpull : ∀ α, P α r *
          (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P i a * P p b * Q c k * covHol12 g Ψ z α i p k) *
            starRingEnd ℂ (∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n, P j a * P q b * Q c l * Ψ z j q l)) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            P α r * (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P i a * P p b * Q c k * covHol12 g Ψ z α i p k) *
            starRingEnd ℂ (∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n, P j a * P q b * Q c l * Ψ z j q l) := by
        intro α
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hpull]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      exact (Finset.sum_mul _ _ _).symm
    · simp only [v, BΨ, Ψt]
      have hpull : ∀ α, P α r *
          (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P i a * P p b * Q c k * Ψ z i p k) *
            starRingEnd ℂ (∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n, P j a * P q b * Q c l * covBar12 Ψ z α j q l)) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, P i a * P p b * Q c k * Ψ z i p k) *
            (P α r * starRingEnd ℂ (∑ j : Fin n, ∑ q : Fin n, ∑ l : Fin n, P j a * P q b * Q c l * covBar12 Ψ z α j q l)) := by
        intro α
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hpull]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      simp only [map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum]
  have hgrad_S : gradNormSq g (calabiS g gHat) z = ∑ r : Fin n, Complex.normSq (u r + v r) := by
    rw [gradNormSq_diag hgP ((kahler_contDiffAt_calabiS hg hgH hz).differentiableAt (by norm_num))]
    exact Finset.sum_congr rfl fun r _ => by rw [hcoeff r]
  have hCS : ∀ (X Y : Fin n → Fin n → Fin n → ℂ),
      Complex.normSq (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, X a b c * starRingEnd ℂ (Y a b c)) ≤
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Complex.normSq (X a b c)) *
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Complex.normSq (Y a b c)) := by
    intro X Y
    let s := (Finset.univ : Finset (Fin n × Fin n × Fin n))
    let f : Fin n × Fin n × Fin n → ℝ := fun t => ‖X t.1 t.2.1 t.2.2‖
    let g' : Fin n × Fin n × Fin n → ℝ := fun t => ‖Y t.1 t.2.1 t.2.2‖
    have hsum_eq : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, X a b c * starRingEnd ℂ (Y a b c)) =
        ∑ t ∈ s, X t.1 t.2.1 t.2.2 * starRingEnd ℂ (Y t.1 t.2.1 t.2.2) := by
      simp [s, Fintype.sum_prod_type]
    have hX_eq : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Complex.normSq (X a b c)) =
        ∑ t ∈ s, (f t) ^ 2 := by
      simp [s, f, Fintype.sum_prod_type, Complex.normSq_eq_norm_sq]
    have hY_eq : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Complex.normSq (Y a b c)) =
        ∑ t ∈ s, (g' t) ^ 2 := by
      simp [s, g', Fintype.sum_prod_type, Complex.normSq_eq_norm_sq]
    rw [hsum_eq, hX_eq, hY_eq, Complex.normSq_eq_norm_sq]
    have htri : ‖∑ t ∈ s, X t.1 t.2.1 t.2.2 * starRingEnd ℂ (Y t.1 t.2.1 t.2.2)‖ ≤
        ∑ t ∈ s, f t * g' t := by
      calc ‖∑ t ∈ s, X t.1 t.2.1 t.2.2 * starRingEnd ℂ (Y t.1 t.2.1 t.2.2)‖
          ≤ ∑ t ∈ s, ‖X t.1 t.2.1 t.2.2 * starRingEnd ℂ (Y t.1 t.2.1 t.2.2)‖ := norm_sum_le _ _
        _ = ∑ t ∈ s, f t * g' t := by
              refine Finset.sum_congr rfl fun t _ => by simp [f, g']
    calc ‖∑ t ∈ s, X t.1 t.2.1 t.2.2 * starRingEnd ℂ (Y t.1 t.2.1 t.2.2)‖ ^ 2
        ≤ (∑ t ∈ s, f t * g' t) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ t ∈ s, (f t) ^ 2) * (∑ t ∈ s, (g' t) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq s f g'
  rw [hgrad_S, hS_norm, hGrad_norm, hBarGrad_norm]
  calc ∑ r : Fin n, Complex.normSq (u r + v r)
      ≤ ∑ r : Fin n, (2 * Complex.normSq (u r) + 2 * Complex.normSq (v r)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
          nlinarith [sq_nonneg ((u r).re - (v r).re), sq_nonneg ((u r).im - (v r).im)]
    _ ≤ ∑ r : Fin n, (2 * ((∑ a, ∑ b, ∑ c, Complex.normSq (DΨ r a b c)) *
            (∑ a, ∑ b, ∑ c, Complex.normSq (Ψt a b c))) +
          2 * ((∑ a, ∑ b, ∑ c, Complex.normSq (Ψt a b c)) *
            (∑ a, ∑ b, ∑ c, Complex.normSq (BΨ r a b c)))) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hu := hCS (DΨ r) Ψt
          have hv := hCS Ψt (BΨ r)
          linarith
    _ = 2 * (∑ a, ∑ b, ∑ c, Complex.normSq (Ψt a b c)) *
          ((∑ r, ∑ a, ∑ b, ∑ c, Complex.normSq (DΨ r a b c)) +
           (∑ r, ∑ a, ∑ b, ∑ c, Complex.normSq (BΨ r a b c))) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          ring

lemma cutoff_estimate {n : ℕ} {U : Set (Fin n → ℂ)}
    {g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {ρ : (Fin n → ℂ) → ℝ} {C R : ℝ}
    (hg : IsKahlerMetric U g) (hgH : IsKahlerMetric U gHat)
    (hRic : ∀ w ∈ U, ricciCurv g w = 0)
    (hFlat : ∀ w ∈ U, ∀ i j p k, riemannCurv gHat w i j p k = 0)
    (hρ : ContDiffOn ℝ 2 ρ U) (hC : 0 ≤ C) (hR : 0 < R)
    {z : Fin n → ℂ} (hz : z ∈ U)
    (hgrad : gradNormSq g ρ z ≤ C * R⁻¹ ^ 2)
    (hlap : lapReal g (fun w => (ρ w) ^ 2) z ≥ -C * R⁻¹ ^ 2) :
    lapReal g (fun w => (ρ w) ^ 2 * calabiS g gHat w) z ≥
      -(9 * C) * R⁻¹ ^ 2 * calabiS g gHat z := by
  let S := calabiS g gHat
  have hS_c2 : ContDiffAt ℝ 2 S z := (kahler_contDiffAt_calabiS hg hgH hz).of_le (by norm_num)
  have hρ_c2 : ContDiffAt ℝ 2 ρ z := hρ.contDiffAt (hg.1.mem_nhds hz)
  have hu_c2 : ContDiffAt ℝ 2 (fun w => (ρ w) ^ 2) z := hρ_c2.pow 2
  have hS_c2C : ContDiffAt ℝ 2 (fun w => (S w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hS_c2
  have hu_c2C : ContDiffAt ℝ 2 (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hu_c2
  have hρ_d : DifferentiableAt ℝ ρ z := hρ_c2.differentiableAt (by norm_num)
  have hS_d : DifferentiableAt ℝ S z := hS_c2.differentiableAt (by norm_num)
  have hu_d : DifferentiableAt ℝ (fun w => (ρ w) ^ 2) z := hu_c2.differentiableAt (by norm_num)
  have hρ_dC : DifferentiableAt ℝ (fun w => (ρ w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hρ_d
  have hS_dC : DifferentiableAt ℝ (fun w => (S w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hS_d
  have hu_dC : DifferentiableAt ℝ (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hu_d
  -- Step 1: Product rule for lapReal g (ρ^2 * S)
  let cross : ℝ := (∑ α : Fin n, ∑ β : Fin n,
    (g z)⁻¹ β α * dHol α (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z *
      dBar β (fun w => (S w : ℂ)) z).re
  have hprod_lap :
      lapReal g (fun w => (ρ w) ^ 2 * S w) z =
      (ρ z) ^ 2 * lapReal g S z + S z * lapReal g (fun w => (ρ w) ^ 2) z + 2 * cross := by
    have hdBar_prod : ∀ β,
        dBar β (fun w => (((ρ w) ^ 2 * S w : ℝ) : ℂ)) =ᶠ[nhds z]
        (fun w => dBar β (fun w' => (((ρ w') ^ 2 : ℝ) : ℂ)) w * (S w : ℂ) +
                  (((ρ w) ^ 2 : ℝ) : ℂ) * dBar β (fun w' => (S w' : ℂ)) w) := by
      intro β
      filter_upwards [hu_c2C.eventually (by simp), hS_c2C.eventually (by simp)] with w hwu hwS
      have hcast : (fun w' => (((ρ w') ^ 2 * S w' : ℝ) : ℂ)) =
          (fun w' => (((ρ w') ^ 2 : ℝ) : ℂ) * (S w' : ℂ)) := by ext w'; simp
      rw [hcast]
      exact dBar_mul β (hwu.differentiableAt (by norm_num)) (hwS.differentiableAt (by norm_num))
    have hdd : ∀ α β,
        dHol α (dBar β (fun w => (((ρ w) ^ 2 * S w : ℝ) : ℂ))) z =
        dHol α (dBar β (fun w => (((ρ w) ^ 2 : ℝ) : ℂ))) z * (S z : ℂ) +
        dBar β (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z * dHol α (fun w => (S w : ℂ)) z +
        dHol α (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z * dBar β (fun w => (S w : ℂ)) z +
        (((ρ z) ^ 2 : ℝ) : ℂ) * dHol α (dBar β (fun w => (S w : ℂ))) z := by
      intro α β
      have hd_bu : DifferentiableAt ℝ (dBar β (fun w => (((ρ w) ^ 2 : ℝ) : ℂ))) z :=
        (contDiffAt_dBar (m := 1) β hu_c2C).differentiableAt (by norm_num)
      have hd_bS : DifferentiableAt ℝ (dBar β (fun w => (S w : ℂ))) z :=
        (contDiffAt_dBar (m := 1) β hS_c2C).differentiableAt (by norm_num)
      rw [dHol_congr (hdBar_prod β),
        dHol_add α (hd_bu.fun_mul hS_dC) (hu_dC.fun_mul hd_bS),
        dHol_mul α hd_bu hS_dC, dHol_mul α hu_dC hd_bS]
      ring
    have hcross_conj :
        (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          dBar β (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z * dHol α (fun w => (S w : ℂ)) z) =
        starRingEnd ℂ (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          dHol α (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z * dBar β (fun w => (S w : ℂ)) z) := by
      rw [map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, map_mul, isHermitian_entry (posDef_inv_isHermitian (hg.2.2.1 z hz)) α β,
        star_dHol_ofReal α hu_d, star_dBar_ofReal β hS_d]
    unfold lapReal
    simp_rw [hdd, mul_add, Finset.sum_add_distrib]
    have hfac1 : (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
        (dHol α (dBar β (fun w => (((ρ w) ^ 2 : ℝ) : ℂ))) z * (S z : ℂ))) =
        (S z : ℂ) * (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          dHol α (dBar β (fun w => (((ρ w) ^ 2 : ℝ) : ℂ))) z) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hfac2 : (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
        ((((ρ z) ^ 2 : ℝ) : ℂ) * dHol α (dBar β (fun w => (S w : ℂ))) z)) =
        (((ρ z) ^ 2 : ℝ) : ℂ) * (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          dHol α (dBar β (fun w => (S w : ℂ))) z) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hfac3 : (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
        (dBar β (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z * dHol α (fun w => (S w : ℂ)) z)) =
        starRingEnd ℂ (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          dHol α (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z * dBar β (fun w => (S w : ℂ)) z) := by
      rw [← hcross_conj]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hfac4 : (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
        (dHol α (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z * dBar β (fun w => (S w : ℂ)) z)) =
        ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          dHol α (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z * dBar β (fun w => (S w : ℂ)) z :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [hfac1, hfac2, hfac3, hfac4]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.conj_re]
    change _ = (ρ z) ^ 2 * _ + S z * _ + 2 * cross
    dsimp only [cross]
    ring
  -- Step 2: Bound cross^2 using Cauchy-Schwarz + Kato inequality
  have hcross_sq : cross ^ 2 ≤
      4 * (ρ z) ^ 2 * gradNormSq g ρ z * gradNormSq g S z := by
    have hd_rho2 : ∀ α, dHol α (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z =
        2 * (ρ z : ℂ) * dHol α (fun w => (ρ w : ℂ)) z := by
      intro α
      have : (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) = (fun w => (ρ w : ℂ) * (ρ w : ℂ)) := by
        ext w; push_cast; ring
      rw [this, dHol_mul α hρ_dC hρ_dC]; ring
    obtain ⟨P, _, _, _, _, _, hgP, _, _, _⟩ := simultaneous_diag (hg.2.2.1 z hz) Matrix.isHermitian_zero
    let a : Fin n → ℂ := fun r => ∑ α : Fin n, P α r * dHol α (fun w => (ρ w : ℂ)) z
    let b : Fin n → ℂ := fun r => ∑ β : Fin n, P β r * dHol β (fun w => (S w : ℂ)) z
    have ha : gradNormSq g ρ z = ∑ r : Fin n, ‖a r‖ ^ 2 := by
      rw [gradNormSq_diag hgP hρ_d]
      exact Finset.sum_congr rfl fun r _ => Complex.normSq_eq_norm_sq _
    have hb : gradNormSq g S z = ∑ r : Fin n, ‖b r‖ ^ 2 := by
      rw [gradNormSq_diag hgP hS_d]
      exact Finset.sum_congr rfl fun r _ => Complex.normSq_eq_norm_sq _
    have hcr : cross = 2 * ρ z * (∑ r : Fin n, a r * starRingEnd ℂ (b r)).re := by
      dsimp only [cross]
      have : (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
          dHol α (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z * dBar β (fun w => (S w : ℂ)) z) =
          ((2 * ρ z : ℝ) : ℂ) * ∑ r : Fin n, a r * starRingEnd ℂ (b r) := by
        have hfac : (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
            dHol α (fun w => (((ρ w) ^ 2 : ℝ) : ℂ)) z * dBar β (fun w => (S w : ℂ)) z) =
            ((2 * ρ z : ℝ) : ℂ) * ∑ α : Fin n, ∑ β : Fin n,
              (∑ r : Fin n, starRingEnd ℂ (P β r) * P α r) *
                dHol α (fun w => (ρ w : ℂ)) z * starRingEnd ℂ (dHol β (fun w => (S w : ℂ)) z) := by
          simp_rw [hd_rho2, ← star_dHol_ofReal _ hS_d, hgP, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by push_cast; ring
        rw [hfac, sum_bilinear_P]
      rw [this]; simp
    rw [hcr, ha, hb]
    have hre_le : ((∑ r : Fin n, a r * starRingEnd ℂ (b r)).re) ^ 2 ≤
        (∑ r : Fin n, ‖a r‖ ^ 2) * (∑ r : Fin n, ‖b r‖ ^ 2) := by
      calc ((∑ r : Fin n, a r * starRingEnd ℂ (b r)).re) ^ 2
          = |((∑ r : Fin n, a r * starRingEnd ℂ (b r)).re)| ^ 2 := (sq_abs _).symm
        _ ≤ ‖∑ r : Fin n, a r * starRingEnd ℂ (b r)‖ ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
        _ ≤ (∑ r : Fin n, ‖a r‖ * ‖b r‖) ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              calc ‖∑ r : Fin n, a r * starRingEnd ℂ (b r)‖
                  ≤ ∑ r : Fin n, ‖a r * starRingEnd ℂ (b r)‖ := norm_sum_le _ _
                _ = ∑ r : Fin n, ‖a r‖ * ‖b r‖ := Finset.sum_congr rfl fun r _ => by simp
        _ ≤ (∑ r : Fin n, ‖a r‖ ^ 2) * (∑ r : Fin n, ‖b r‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => ‖a r‖) (fun r => ‖b r‖)
    calc (2 * ρ z * (∑ r : Fin n, a r * starRingEnd ℂ (b r)).re) ^ 2
        = 4 * (ρ z) ^ 2 * ((∑ r : Fin n, a r * starRingEnd ℂ (b r)).re) ^ 2 := by ring
      _ ≤ 4 * (ρ z) ^ 2 * ((∑ r : Fin n, ‖a r‖ ^ 2) * (∑ r : Fin n, ‖b r‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hre_le (by positivity)
      _ = 4 * (ρ z) ^ 2 * (∑ r : Fin n, ‖a r‖ ^ 2) * (∑ r : Fin n, ‖b r‖ ^ 2) := by ring
  -- Step 3: Compute lapReal g S z = |∇̄ Ψ|^2 + |∇ Ψ|^2
  have hlapS : lapReal g S z = normBarGradPsiSq g gHat z + normGradPsiSq g gHat z := by
    have hboch := calabi_bochner hg hgH hz
    have hlapPsi : ∀ i p k, lapTensor12 g (psiTensor g gHat) z i p k = 0 := by
      intro i p k
      rw [lapTensor12_psi_eq hg hgH hz i p k]
      have h1 : covHolEndo g (ricciEndo g) z i p k = 0 := by
        have heq : (fun w => ricciEndo g w p k) =ᶠ[nhds z] (fun _ => (0 : ℂ)) := by
          filter_upwards [hg.1.mem_nhds hz] with w hw
          simp [ricciEndo, hRic w hw]
        unfold covHolEndo
        rw [dHol_congr heq, dHol_const]
        simp [ricciEndo, hRic z hz]
      have h2 : ∀ α β, covHol12 g (fun w i' p' k' => riemannCurv gHat w i' β p' k') z α i p k = 0 := by
        intro α β
        have heq : (fun w => riemannCurv gHat w i β p k) =ᶠ[nhds z] (fun _ => (0 : ℂ)) := by
          filter_upwards [hg.1.mem_nhds hz] with w hw
          exact hFlat w hw i β p k
        unfold covHol12
        rw [dHol_congr heq, dHol_const]
        simp [hFlat z hz]
      simp [h1, h2]
    have hinner0 : tensorInner (g z) (g z)⁻¹ (lapTensor12 g (psiTensor g gHat) z) (psiTensor g gHat z) = 0 := by
      unfold tensorInner; simp [hlapPsi]
    have hric0 : ricciTerms (g z) (g z)⁻¹ (ricciCurv g z) (psiTensor g gHat z) = 0 := by
      unfold ricciTerms raiseRicci; simp [hRic z hz]
    rw [hboch, hinner0, hric0]; simp
  -- Step 4: Combine via AM-GM / nlinarith
  have hkato := kato_inequality hg hgH hz
  have hS_nn : 0 ≤ S z := tensorNormSq_nonneg (hg.2.2.1 z hz) _
  have hgrad_nn : 0 ≤ gradNormSq g ρ z := gradNormSq_nonneg (hg.2.2.1 z hz) hρ_d
  have hcross_bound : cross ^ 2 ≤ 8 * (ρ z) ^ 2 * gradNormSq g ρ z * S z *
      (normGradPsiSq g gHat z + normBarGradPsiSq g gHat z) := by
    have hmul : 4 * (ρ z) ^ 2 * gradNormSq g ρ z ≥ 0 := by positivity
    calc cross ^ 2 ≤ 4 * (ρ z) ^ 2 * gradNormSq g ρ z * gradNormSq g S z := hcross_sq
      _ ≤ 4 * (ρ z) ^ 2 * gradNormSq g ρ z *
            (2 * S z * (normGradPsiSq g gHat z + normBarGradPsiSq g gHat z)) :=
          mul_le_mul_of_nonneg_left hkato hmul
      _ = 8 * (ρ z) ^ 2 * gradNormSq g ρ z * S z *
            (normGradPsiSq g gHat z + normBarGradPsiSq g gHat z) := by ring
  have hG_nn : 0 ≤ normGradPsiSq g gHat z + normBarGradPsiSq g gHat z := by
    obtain ⟨P, Q, _, _, _, hgQ, hgP, _, _, _⟩ := simultaneous_diag (hg.2.2.1 z hz) Matrix.isHermitian_zero
    have hA : 0 ≤ normGradPsiSq g gHat z := by
      rw [normGradPsiSq_diag hgQ hgP]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hB : 0 ≤ normBarGradPsiSq g gHat z := by
      rw [normBarGradPsiSq_diag hgQ hgP]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith
  have hY : (ρ z) ^ 2 * (normGradPsiSq g gHat z + normBarGradPsiSq g gHat z) +
      8 * gradNormSq g ρ z * S z + 2 * cross ≥ 0 := by
    let X := (ρ z) ^ 2 * (normGradPsiSq g gHat z + normBarGradPsiSq g gHat z)
    let Y := 8 * gradNormSq g ρ z * S z
    have hX0 : 0 ≤ X := mul_nonneg (sq_nonneg _) hG_nn
    have hY0 : 0 ≤ Y := by positivity
    have hXY : 4 * cross ^ 2 ≤ 4 * X * Y := by
      have : X * Y = 8 * (ρ z) ^ 2 * gradNormSq g ρ z * S z *
          (normGradPsiSq g gHat z + normBarGradPsiSq g gHat z) := by
        dsimp only [X, Y]; ring
      linarith
    nlinarith [sq_nonneg (X - Y), sq_nonneg (X + Y + 2 * cross)]
  have h1 : S z * lapReal g (fun w => (ρ w) ^ 2) z ≥ -(C * R⁻¹ ^ 2) * S z := by
    nlinarith
  have h2 : 8 * gradNormSq g ρ z * S z ≤ 8 * (C * R⁻¹ ^ 2) * S z := by
    nlinarith
  rw [hprod_lap, hlapS]
  linarith

/-! ### Section 5: Explicit Counterexamples (Part 2 & Part 5) -/

/-- Part 2: Explicit smooth Kähler metrics on `ℂ¹` (`g = 1` flat, `gHat = (1 + |z|²)⁻²` Fubini-Study)
showing that Q1 fails when the reference metric `gHat` is not flat. -/
lemma part2_nonflat_counterexample :
    ∃ (g gHat : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ) (z₀ : Fin 1 → ℂ),
      IsKahlerMetric Set.univ g ∧
      IsKahlerMetric Set.univ gHat ∧
      (∀ z, ricciCurv g z = 0) ∧
      2 * (tensorInner (g z₀) (g z₀)⁻¹
            (lapTensor12 g (psiTensor g gHat) z₀) (psiTensor g gHat z₀)).re ≠ 0 := by
  let denom : (Fin 1 → ℂ) → ℂ := fun z => 1 + z 0 * starRingEnd ℂ (z 0)
  have hdenom_re : ∀ z, (denom z).re = 1 + Complex.normSq (z 0) := by
    intro z
    simp only [denom, Complex.add_re, Complex.one_re, Complex.mul_conj, Complex.ofReal_re]
  have hdenom_im : ∀ z, (denom z).im = 0 := by
    intro z
    simp only [denom, Complex.add_im, Complex.one_im, Complex.mul_conj, Complex.ofReal_im, add_zero]
  have hdenom_pos : ∀ z, 0 < (denom z).re := fun z => by
    rw [hdenom_re]; linarith [Complex.normSq_nonneg (z 0)]
  have hdenom_ne : ∀ z, denom z ≠ 0 := fun z h => by
    have := hdenom_pos z; rw [h] at this; simp at this
  have hdenom_conj : ∀ z, starRingEnd ℂ (denom z) = denom z := fun z =>
    Complex.conj_eq_iff_im.mpr (hdenom_im z)
  have hcoord_cd : ContDiff ℝ 4 (fun z : Fin 1 → ℂ => z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).contDiff
  have hconj_cd : ContDiff ℝ 4 (fun z : Fin 1 → ℂ => starRingEnd ℂ (z 0)) :=
    Complex.conjCLE.contDiff.comp hcoord_cd
  have hdenom_cd : ContDiff ℝ 4 denom :=
    contDiff_const.add (hcoord_cd.mul hconj_cd)
  let g : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1
  let gHat : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ := fun z =>
    Matrix.of fun _ _ => ((denom z) ^ 2)⁻¹
  have hg_kahler : IsKahlerMetric Set.univ g := by
    refine ⟨isOpen_univ, fun i j => contDiffOn_const, fun z _ => ?_, fun z _ k i j => ?_⟩
    · refine ⟨Matrix.isHermitian_one, fun v hv => ?_⟩
      have hv0 : v 0 ≠ 0 := fun h => hv (by ext i; fin_cases i; exact h)
      simp only [g, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.star_apply,
        Complex.star_def]
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.mpr hv0
    · fin_cases k; fin_cases i; rfl
  have hgHat_kahler : IsKahlerMetric Set.univ gHat := by
    refine ⟨isOpen_univ, fun i j => ?_, fun z _ => ?_, fun z _ k i j => ?_⟩
    · have hcd : ContDiff ℝ 4 (fun z : Fin 1 → ℂ => ((denom z) ^ 2)⁻¹) :=
        (hdenom_cd.pow 2).inv (fun z => pow_ne_zero 2 (hdenom_ne z))
      exact hcd.contDiffOn
    · refine ⟨?_, fun v hv => ?_⟩
      · ext i j; fin_cases i; fin_cases j
        simp only [gHat, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
          map_inv₀, map_pow, hdenom_conj]
      · have hv0 : v 0 ≠ 0 := fun h => hv (by ext i; fin_cases i; exact h)
        simp only [gHat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
          Pi.star_apply, Complex.star_def]
        have hpos_d : (0 : ℝ) < ((denom z).re ^ 2)⁻¹ := inv_pos.mpr (pow_pos (hdenom_pos z) 2)
        have hd_real : denom z = ((denom z).re : ℂ) := by
          apply Complex.ext <;> simp [hdenom_im z]
        have hval : (starRingEnd ℂ (v 0) * (((denom z) ^ 2)⁻¹ * v 0)).re =
            ((denom z).re ^ 2)⁻¹ * Complex.normSq (v 0) := by
          rw [hd_real]
          have : starRingEnd ℂ (v 0) * ((((denom z).re : ℂ) ^ 2)⁻¹ * v 0) =
              ((((denom z).re ^ 2)⁻¹ : ℝ) : ℂ) * (v 0 * starRingEnd ℂ (v 0)) := by
            push_cast; ring
          rw [this, Complex.mul_conj, Complex.mul_re]
          simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        rw [hval]
        exact mul_pos hpos_d (Complex.normSq_pos.mpr hv0)
    · fin_cases k; fin_cases i; rfl
  have hg_christ : ∀ z i j k, christoffel g z i j k = 0 := by
    intro z i j k
    unfold christoffel
    simp only [g, dHol_const, mul_zero, Finset.sum_const_zero]
  have hg_ric : ∀ z, ricciCurv g z = 0 := by
    intro z; ext i j
    simp only [ricciCurv, Matrix.of_apply, Matrix.zero_apply, riemannCurv, hg_christ,
      dBar_const, neg_zero, Finset.sum_const_zero]
  -- Compute gHat⁻¹ and christoffel gHat
  have hgHat_inv : ∀ z, (gHat z)⁻¹ 0 0 = (denom z) ^ 2 := by
    intro z
    have hmul := congrFun (congrFun (posDef_mul_inv (hgHat_kahler.2.2.1 z (Set.mem_univ z))) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, gHat, Matrix.of_apply,
      Matrix.one_apply_eq] at hmul
    calc (gHat z)⁻¹ 0 0 = (denom z) ^ 2 * (((denom z) ^ 2)⁻¹ * (gHat z)⁻¹ 0 0) := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (hdenom_ne z)), one_mul]
      _ = (denom z) ^ 2 := by rw [hmul, mul_one]
  have hd_denom_hol : ∀ z, dHol 0 denom z = starRingEnd ℂ (z 0) := by
    intro z
    have h1 := hcoord_cd.differentiable (by norm_num) z
    have h2 := hconj_cd.differentiable (by norm_num) z
    simp only [denom]
    rw [dHol_add 0 (differentiableAt_const _) (h1.fun_mul h2), dHol_const, zero_add,
      dHol_mul 0 h1 h2, dHol_coord, dHol_conj_coord]
    simp
  have hd_denom_bar : ∀ z, dBar 0 denom z = z 0 := by
    intro z
    have h1 := hcoord_cd.differentiable (by norm_num) z
    have h2 := hconj_cd.differentiable (by norm_num) z
    simp only [denom]
    rw [dBar_add 0 (differentiableAt_const _) (h1.fun_mul h2), dBar_const, zero_add,
      dBar_mul 0 h1 h2, dBar_coord, dBar_conj_coord]
    simp
  have hpsi_val : ∀ z, psiTensor g gHat z 0 0 0 = 2 * starRingEnd ℂ (z 0) * (denom z)⁻¹ := by
    intro z
    unfold psiTensor
    rw [hg_christ z 0 0 0, zero_sub]
    unfold christoffel
    rw [Fin.sum_univ_one, hgHat_inv z]
    have hd_sq : dHol 0 (fun w => (denom w) ^ 2) z = 2 * denom z * starRingEnd ℂ (z 0) := by
      have hsq : (fun w => (denom w) ^ 2) = (fun w => denom w * denom w) := by ext w; ring
      rw [hsq, dHol_mul 0 (hdenom_cd.differentiable (by norm_num) z)
        (hdenom_cd.differentiable (by norm_num) z), hd_denom_hol]
      ring
    have hgh : (fun w => gHat w 0 0) = (fun w => ((denom w) ^ 2)⁻¹) := rfl
    rw [hgh, dHol_inv 0 ((hdenom_cd.pow 2).differentiable (by norm_num) z)
      (pow_ne_zero 2 (hdenom_ne z)), hd_sq]
    have hne := hdenom_ne z
    field_simp
  have hbar_psi : ∀ z, covBar12 (psiTensor g gHat) z 0 0 0 0 = 2 * ((denom z) ^ 2)⁻¹ := by
    intro z
    unfold covBar12
    have heq : (fun w => psiTensor g gHat w 0 0 0) =
        (fun w => 2 * (starRingEnd ℂ (w 0) * (denom w)⁻¹)) := by
      ext w; rw [hpsi_val w]; ring
    rw [heq]
    have h1 := hconj_cd.differentiable (by norm_num) z
    have h2 : DifferentiableAt ℝ (fun w => (denom w)⁻¹) z :=
      (hdenom_cd.differentiable (by norm_num) z).fun_inv (hdenom_ne z)
    rw [dBar_const_mul 0 2 (h1.fun_mul h2), dBar_mul 0 h1 h2, dBar_conj_coord,
      dBar_inv 0 (hdenom_cd.differentiable (by norm_num) z) (hdenom_ne z), hd_denom_bar]
    simp only [↓reduceIte, one_mul]
    have hden : denom z = 1 + z 0 * starRingEnd ℂ (z 0) := rfl
    have hne := hdenom_ne z
    field_simp
    rw [hden]; ring
  have hlap_psi : ∀ z, lapTensor12 g (psiTensor g gHat) z 0 0 0 =
      -4 * starRingEnd ℂ (z 0) * ((denom z) ^ 3)⁻¹ := by
    intro z
    unfold lapTensor12
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have hg1 : (g z)⁻¹ 0 0 = 1 := by simp only [g, matrix_inv_one, Matrix.one_apply_eq]
    rw [hg1, one_mul]
    unfold covHol12
    simp only [hg_christ, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
    have heq : (fun w => covBar12 (psiTensor g gHat) w 0 0 0 0) =
        (fun w => 2 * ((denom w) ^ 2)⁻¹) := by ext w; exact hbar_psi w
    rw [heq, dHol_const_mul 0 2 (((hdenom_cd.pow 2).differentiable (by norm_num) z).fun_inv
      (pow_ne_zero 2 (hdenom_ne z))),
      dHol_inv 0 ((hdenom_cd.pow 2).differentiable (by norm_num) z) (pow_ne_zero 2 (hdenom_ne z))]
    have hd_sq : dHol 0 (fun w => (denom w) ^ 2) z = 2 * denom z * starRingEnd ℂ (z 0) := by
      have hsq : (fun w => (denom w) ^ 2) = (fun w => denom w * denom w) := by ext w; ring
      rw [hsq, dHol_mul 0 (hdenom_cd.differentiable (by norm_num) z)
        (hdenom_cd.differentiable (by norm_num) z), hd_denom_hol]
      ring
    rw [hd_sq]
    have hne := hdenom_ne z
    field_simp
    ring
  refine ⟨g, gHat, (fun _ => (1 : ℂ)), hg_kahler, hgHat_kahler, hg_ric, ?_⟩
  unfold tensorInner
  simp only [Fin.sum_univ_one, g, matrix_inv_one, Matrix.one_apply_eq, one_mul, hlap_psi, hpsi_val]
  have hden1 : denom (fun _ => 1) = 2 := by simp [denom]; norm_num
  rw [hden1]
  norm_num

/-- Part 5: Explicit smooth Kähler metrics on an open neighborhood of `0 ∈ ℂⁿ` (`n ≥ 2`) showing
sharpness of the upper bound `h ≤ Λ g` in Q2. -/
lemma part5_q2_sharpness (n : ℕ) (hn : 2 ≤ n) (C₁ : ℝ) :
    ∃ (U : Set (Fin n → ℂ)) (g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ),
      (0 : Fin n → ℂ) ∈ U ∧
      IsKahlerMetric U g ∧
      IsKahlerMetric U gHat ∧
      (∀ w ∈ U, ∀ i j p k, riemannCurv gHat w i j p k = 0) ∧
      IsPosDefHermitian (ricciCurv g 0 + g 0) ∧
      0 < calabiS g gHat 0 ∧
      ricciTerms (g 0) (g 0)⁻¹ (ricciCurv g 0) (psiTensor g gHat 0) <
        -C₁ * calabiS g gHat 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hi10 : i1 ≠ i0 := hi01.symm
  let M : ℝ := max (C₁ + 3) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_gt : C₁ + 2 < M := by linarith [le_max_left (C₁ + 3) 1]
  let U : Set (Fin n → ℂ) := {z | ‖z i0‖ < 1 / 2 ∧ M * ‖z i1‖ ^ 2 < 1 / 2}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : Fin n → ℂ | ‖z i0‖ < 1 / 2} :=
      isOpen_lt ((continuous_apply i0).norm) continuous_const
    have h2 : IsOpen {z : Fin n → ℂ | M * ‖z i1‖ ^ 2 < 1 / 2} :=
      isOpen_lt (continuous_const.mul (((continuous_apply i1).norm).pow 2)) continuous_const
    exact h1.inter h2
  have h0U : (0 : Fin n → ℂ) ∈ U := by
    simp only [U, Set.mem_setOf_eq, Pi.zero_apply, norm_zero]
    norm_num
  -- Metric g(z): 2×2 Kähler block on (i0, i1) and identity elsewhere
  let g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun z =>
    Matrix.of fun a b =>
      if a = i0 ∧ b = i1 then z i0
      else if a = i1 ∧ b = i0 then starRingEnd ℂ (z i0)
      else if a = i1 ∧ b = i1 then 1 - (M : ℂ) * z i1 * starRingEnd ℂ (z i1)
      else if a = b then 1 else 0
  let gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun _ => 1
  let Δ : (Fin n → ℂ) → ℂ := fun z =>
    1 - (M : ℂ) * z i1 * starRingEnd ℂ (z i1) - z i0 * starRingEnd ℂ (z i0)
  have hΔ_re : ∀ z, (Δ z).re = 1 - M * ‖z i1‖ ^ 2 - ‖z i0‖ ^ 2 := by
    intro z
    simp only [Δ, Complex.sub_re, Complex.one_re, mul_assoc, Complex.mul_conj,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.normSq_eq_norm_sq]
  have hΔ_im : ∀ z, (Δ z).im = 0 := by
    intro z
    simp only [Δ, Complex.sub_im, Complex.one_im, mul_assoc, Complex.mul_conj,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      Complex.ofReal_im, add_zero, sub_zero]
  have hΔ_pos : ∀ z ∈ U, 0 < (Δ z).re := by
    intro z hz
    rw [hΔ_re]
    have h0 : ‖z i0‖ ^ 2 < 1 / 4 := by
      have := hz.1; nlinarith [norm_nonneg (z i0)]
    linarith [hz.2]
  have hΔ_ne : ∀ z ∈ U, Δ z ≠ 0 := fun z hz h => by
    have := hΔ_pos z hz; rw [h] at this; simp at this
  have hcoord_cd : ∀ k : Fin n, ContDiff ℝ 4 (fun z : Fin n → ℂ => z k) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k).contDiff
  have hconj_cd : ∀ k : Fin n, ContDiff ℝ 4 (fun z : Fin n → ℂ => starRingEnd ℂ (z k)) := fun k =>
    Complex.conjCLE.contDiff.comp (hcoord_cd k)
  have hΔ_cd : ContDiff ℝ 4 Δ :=
    (contDiff_const.sub ((contDiff_const.mul (hcoord_cd i1)).mul (hconj_cd i1))).sub
      ((hcoord_cd i0).mul (hconj_cd i0))
  have hg_kahler : IsKahlerMetric U g := by
    refine ⟨hU_open, fun a b => ?_, fun z hz => ?_, fun z _ k a b => ?_⟩
    · simp only [g, Matrix.of_apply]
      split_ifs
      · exact (hcoord_cd i0).contDiffOn
      · exact (hconj_cd i0).contDiffOn
      · exact (contDiff_const.sub ((contDiff_const.mul (hcoord_cd i1)).mul (hconj_cd i1))).contDiffOn
      · exact contDiffOn_const
      · exact contDiffOn_const
    · refine ⟨?_, fun v hv => ?_⟩
      · ext a b
        simp only [g, Matrix.conjTranspose_apply, Matrix.of_apply]
        by_cases ha0 : a = i0 <;> by_cases hb0 : b = i0 <;>
        by_cases ha1 : a = i1 <;> by_cases hb1 : b = i1 <;>
        simp [ha0, hb0, ha1, hb1, hi01, hi10, eq_comm]
        ring
      · -- Compute v* g(z) v explicitly
        have hquad : (dotProduct (star v) ((g z).mulVec v)).re =
            ‖v i0 + z i0 * v i1‖ ^ 2 + (Δ z).re * ‖v i1‖ ^ 2 +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ j ≠ i1), ‖v j‖ ^ 2 := by
          -- Split the double sum into (i0,i0), (i0,i1), (i1,i0), (i1,i1), and j ∉ {i0, i1}
          have hmv : ∀ a, (g z).mulVec v a =
              if a = i0 then v i0 + z i0 * v i1
              else if a = i1 then starRingEnd ℂ (z i0) * v i0 + (1 - (M : ℂ) * z i1 * starRingEnd ℂ (z i1)) * v i1
              else v a := by
            intro a
            simp only [Matrix.mulVec, dotProduct, g, Matrix.of_apply]
            by_cases ha0 : a = i0
            · subst ha0
              simp only [↓reduceIte, true_and, hi01, false_and]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi10, Finset.mem_univ i1⟩)]
              have hrest : ∑ b ∈ (Finset.univ.erase i0).erase i1,
                  (if b = i1 then z i0 else if i0 = b then 1 else 0) * v b = 0 := by
                refine Finset.sum_eq_zero fun b hb => ?_
                have h1 := (Finset.mem_erase.mp hb).1
                have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
                simp [h1, Ne.symm h2]
              simp only [hi01, ↓reduceIte, one_mul, hrest, add_zero]
            · by_cases ha1 : a = i1
              · subst ha1
                simp only [ha0, ↓reduceIte, false_and, true_and]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi10, Finset.mem_univ i1⟩)]
                have hrest : ∑ b ∈ (Finset.univ.erase i0).erase i1,
                    (if b = i0 then starRingEnd ℂ (z i0)
                     else if b = i1 then 1 - (M : ℂ) * z i1 * starRingEnd ℂ (z i1)
                     else if i1 = b then 1 else 0) * v b = 0 := by
                  refine Finset.sum_eq_zero fun b hb => ?_
                  have h1 := (Finset.mem_erase.mp hb).1
                  have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
                  simp [h1, h2, Ne.symm h1]
                simp only [↓reduceIte, hi10, hrest, add_zero]
              · simp only [ha0, ha1, ↓reduceIte, false_and, ite_mul, one_mul, zero_mul,
                  Finset.sum_ite_eq, Finset.mem_univ]
          have hdot : dotProduct (star v) ((g z).mulVec v) =
              starRingEnd ℂ (v i0) * (v i0 + z i0 * v i1) +
              starRingEnd ℂ (v i1) * (starRingEnd ℂ (z i0) * v i0 +
                (1 - (M : ℂ) * z i1 * starRingEnd ℂ (z i1)) * v i1) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ j ≠ i1),
                starRingEnd ℂ (v j) * v j := by
            unfold dotProduct
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi10, Finset.mem_univ i1⟩)]
            simp only [Pi.star_apply, Complex.star_def, hmv, ↓reduceIte, hi10]
            have hfilt : (Finset.univ.erase i0).erase i1 =
                Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ j ≠ i1) := by
              ext j; simp [and_comm]
            rw [hfilt, add_assoc]
            congr 2
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' := (Finset.mem_filter.mp hj).2
            simp [hmv j, hj'.1, hj'.2]
          rw [hdot]
          simp only [Complex.add_re, Complex.re_sum]
          have h2block :
              (starRingEnd ℂ (v i0) * (v i0 + z i0 * v i1)).re +
              (starRingEnd ℂ (v i1) * (starRingEnd ℂ (z i0) * v i0 +
                (1 - (M : ℂ) * z i1 * starRingEnd ℂ (z i1)) * v i1)).re =
              ‖v i0 + z i0 * v i1‖ ^ 2 + (Δ z).re * ‖v i1‖ ^ 2 := by
            rw [hΔ_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
            simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
              Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
              Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
            ring
          have htail : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ j ≠ i1),
              (starRingEnd ℂ (v j) * v j).re) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ j ≠ i1), ‖v j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          rw [htail]; linarith
        rw [hquad]
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ j ≠ i1), ‖v j‖ ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg _
        have hΔp := hΔ_pos z hz
        by_contra hle
        push_neg at hle
        have h1 : ‖v i0 + z i0 * v i1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v i0 + z i0 * v i1‖, sq_nonneg ‖v i1‖]
        have h2 : (Δ z).re * ‖v i1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v i0 + z i0 * v i1‖, sq_nonneg ‖v i1‖]
        have h3 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ j ≠ i1), ‖v j‖ ^ 2 = 0 := by
          nlinarith [sq_nonneg ‖v i0 + z i0 * v i1‖, sq_nonneg ‖v i1‖]
        have hv1 : v i1 = 0 := by
          have : ‖v i1‖ ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt hΔp)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        have hv0 : v i0 = 0 := by
          have : v i0 + z i0 * v i1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
          rw [hv1, mul_zero, add_zero] at this; exact this
        apply hv
        ext j
        by_cases hj0 : j = i0
        · rw [hj0, hv0]; rfl
        · by_cases hj1 : j = i1
          · rw [hj1, hv1]; rfl
          · have hjmem : j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ j ≠ i1) := by
              simp [hj0, hj1]
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h3 j hjmem
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    · -- Kähler condition: ∂_k g_{a b} = ∂_a g_{k b}
      have hdHol_g : ∀ c a' b', dHol c (fun w => g w a' b') z =
          if c = i0 ∧ a' = i0 ∧ b' = i1 then 1
          else if c = i1 ∧ a' = i1 ∧ b' = i1 then -(M : ℂ) * starRingEnd ℂ (z i1)
          else 0 := by
        intro c a' b'
        by_cases h1 : a' = i0 ∧ b' = i1
        · rcases h1 with ⟨rfl, rfl⟩
          have hfn : (fun w => g w i0 i1) = (fun w => w i0) := by ext w; simp [g]
          rw [hfn, dHol_coord]
          by_cases hc : c = i0
          · simp [hc, hi01]
          · simp [hc, hi01]
        · by_cases h2 : a' = i1 ∧ b' = i0
          · rcases h2 with ⟨rfl, rfl⟩
            have hfn : (fun w => g w i1 i0) = (fun w => starRingEnd ℂ (w i0)) := by
              ext w; simp [g, hi10]
            rw [hfn, dHol_conj_coord]
            simp [hi10, hi01]
          · by_cases h3 : a' = i1 ∧ b' = i1
            · rcases h3 with ⟨rfl, rfl⟩
              have hfn : (fun w => g w i1 i1) =
                  (fun w => 1 - (M : ℂ) * w i1 * starRingEnd ℂ (w i1)) := by
                ext w; simp [g, hi10]
              rw [hfn]
              have hd1 := (hcoord_cd i1).differentiable (by norm_num) z
              have hd2 := (hconj_cd i1).differentiable (by norm_num) z
              rw [dHol_sub c (differentiableAt_const _) ((hd1.const_mul _).fun_mul hd2), dHol_const,
                zero_sub, dHol_mul c (hd1.const_mul _) hd2, dHol_const_mul c _ hd1,
                dHol_coord, dHol_conj_coord]
              by_cases hc : c = i1
              · simp [hc, hi10]
              · simp [hc, hi10]
            · have hfn : (fun w => g w a' b') = (fun _ => if a' = b' then (1 : ℂ) else 0) := by
                ext w; simp [g, h1, h2, h3]
              rw [hfn, dHol_const]
              have h1' : ¬(c = i0 ∧ a' = i0 ∧ b' = i1) := fun h => h1 ⟨h.2.1, h.2.2⟩
              have h3' : ¬(c = i1 ∧ a' = i1 ∧ b' = i1) := fun h => h3 ⟨h.2.1, h.2.2⟩
              simp [h1', h3']
      rw [hdHol_g k a b, hdHol_g a k b]
      by_cases hk0 : k = i0 <;> by_cases ha0 : a = i0 <;>
      by_cases hk1 : k = i1 <;> by_cases ha1 : a = i1 <;>
      simp [hk0, ha0, hk1, ha1]
  have hgHat_kahler : IsKahlerMetric U gHat := by
    refine ⟨hU_open, fun i j => contDiffOn_const, fun z _ => ?_, fun z _ k i j => by simp [gHat, dHol_const]⟩
    refine ⟨Matrix.isHermitian_one, fun v hv => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
    simp only [gHat, Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    have hterm : ∀ k, (starRingEnd ℂ (v k) * v k).re = Complex.normSq (v k) := fun k => by
      rw [mul_comm, Complex.mul_conj]; simp
    simp_rw [hterm]
    exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg _) ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩
  have hgHat_christ : ∀ w i j k, christoffel gHat w i j k = 0 := fun w i j k => by
    unfold christoffel; simp [gHat, dHol_const]
  have hgHat_flat : ∀ w ∈ U, ∀ i j p k, riemannCurv gHat w i j p k = 0 := fun w _ i j p k => by
    unfold riemannCurv; simp [hgHat_christ, dBar_const]
  -- Explicit formula for (g z)⁻¹ on U
  let gInvExpl : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun z =>
    Matrix.of fun a b =>
      if a = i0 ∧ b = i0 then (1 - (M : ℂ) * z i1 * starRingEnd ℂ (z i1)) * (Δ z)⁻¹
      else if a = i0 ∧ b = i1 then -(z i0) * (Δ z)⁻¹
      else if a = i1 ∧ b = i0 then -(starRingEnd ℂ (z i0)) * (Δ z)⁻¹
      else if a = i1 ∧ b = i1 then (Δ z)⁻¹
      else if a = b then 1 else 0
  have hgInv_eq : ∀ z ∈ U, (g z)⁻¹ = gInvExpl z := by
    intro z hz
    have hmul : g z * gInvExpl z = 1 := by
      ext a b
      rw [Matrix.mul_apply]
      have hne := hΔ_ne z hz
      have hΔdef : Δ z = 1 - (M : ℂ) * z i1 * starRingEnd ℂ (z i1) - z i0 * starRingEnd ℂ (z i0) := rfl
      by_cases ha0 : a = i0
      · subst ha0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi10, Finset.mem_univ i1⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, g z i0 x * gInvExpl z x b = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have h1 := (Finset.mem_erase.mp hx).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [g, h1, h2, Ne.symm h2, hi01]
        rw [hrest, add_zero]
        by_cases hb0 : b = i0
        · subst hb0
          simp [g, gInvExpl, hi01, hi10]
          field_simp; rw [hΔdef]; ring
        · by_cases hb1 : b = i1
          · subst hb1
            simp only [g, gInvExpl, Matrix.of_apply, hi01, hi10, ↓reduceIte, and_self,
              and_false, false_and, Matrix.one_apply_ne hi01]
            ring
          · simp [g, gInvExpl, hi01, hi10, hb0, hb1, Ne.symm hb0, Ne.symm hb1]
      · by_cases ha1 : a = i1
        · subst ha1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi10, Finset.mem_univ i1⟩)]
          have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, g z i1 x * gInvExpl z x b = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have h1 := (Finset.mem_erase.mp hx).1
            have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [g, h1, h2, Ne.symm h1, hi10]
          rw [hrest, add_zero]
          by_cases hb0 : b = i0
          · subst hb0
            simp only [g, gInvExpl, Matrix.of_apply, hi01, hi10, ↓reduceIte, and_self,
              and_false, false_and, Matrix.one_apply_ne hi10]
            ring
          · by_cases hb1 : b = i1
            · subst hb1
              simp [g, gInvExpl, hi01, hi10]
              field_simp; rw [hΔdef]; ring
            · simp [g, gInvExpl, hi01, hi10, hb0, hb1, Ne.symm hb0, Ne.symm hb1]
        · have hterm : ∀ x, g z a x * gInvExpl z x b = if x = a then gInvExpl z a b else 0 := by
            intro x
            by_cases hxa : x = a
            · subst hxa; simp [g, ha0, ha1]
            · simp [g, ha0, ha1, hxa, Ne.symm hxa]
          simp_rw [hterm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hab : a = b
          · subst hab; simp [gInvExpl, ha0, ha1]
          · simp [gInvExpl, ha0, ha1, hab]
    calc (g z)⁻¹ = (g z)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (g z)⁻¹ * (g z * gInvExpl z) := by rw [hmul]
      _ = ((g z)⁻¹ * g z) * gInvExpl z := (Matrix.mul_assoc _ _ _).symm
      _ = gInvExpl z := by rw [posDef_inv_mul (hg_kahler.2.2.1 z hz), Matrix.one_mul]
  -- Explicit formula for christoffel g on U
  have hdHol_g : ∀ w c a' b', dHol c (fun w' => g w' a' b') w =
      if c = i0 ∧ a' = i0 ∧ b' = i1 then 1
      else if c = i1 ∧ a' = i1 ∧ b' = i1 then -(M : ℂ) * starRingEnd ℂ (w i1)
      else 0 := by
    intro w c a' b'
    by_cases h1 : a' = i0 ∧ b' = i1
    · rcases h1 with ⟨rfl, rfl⟩
      have hfn : (fun w' => g w' i0 i1) = (fun w' => w' i0) := by ext w'; simp [g]
      rw [hfn, dHol_coord]
      by_cases hc : c = i0 <;> simp [hc, hi01]
    · by_cases h2 : a' = i1 ∧ b' = i0
      · rcases h2 with ⟨rfl, rfl⟩
        have hfn : (fun w' => g w' i1 i0) = (fun w' => starRingEnd ℂ (w' i0)) := by
          ext w'; simp [g, hi10]
        rw [hfn, dHol_conj_coord]
        simp [hi10, hi01]
      · by_cases h3 : a' = i1 ∧ b' = i1
        · rcases h3 with ⟨rfl, rfl⟩
          have hfn : (fun w' => g w' i1 i1) =
              (fun w' => 1 - (M : ℂ) * w' i1 * starRingEnd ℂ (w' i1)) := by
            ext w'; simp [g, hi10]
          rw [hfn]
          have hd1 := (hcoord_cd i1).differentiable (by norm_num) w
          have hd2 := (hconj_cd i1).differentiable (by norm_num) w
          rw [dHol_sub c (differentiableAt_const _) ((hd1.const_mul _).fun_mul hd2), dHol_const,
            zero_sub, dHol_mul c (hd1.const_mul _) hd2, dHol_const_mul c _ hd1,
            dHol_coord, dHol_conj_coord]
          by_cases hc : c = i1 <;> simp [hc, hi10]
        · have hfn : (fun w' => g w' a' b') = (fun _ => if a' = b' then (1 : ℂ) else 0) := by
            ext w'; simp [g, h1, h2, h3]
          rw [hfn, dHol_const]
          have h1' : ¬(c = i0 ∧ a' = i0 ∧ b' = i1) := fun h => h1 ⟨h.2.1, h.2.2⟩
          have h3' : ¬(c = i1 ∧ a' = i1 ∧ b' = i1) := fun h => h3 ⟨h.2.1, h.2.2⟩
          simp [h1', h3']
  have hchrist_g : ∀ w ∈ U, ∀ a b c, christoffel g w a b c =
      if a = i0 ∧ b = i0 then gInvExpl w i1 c
      else if a = i1 ∧ b = i1 then -(M : ℂ) * starRingEnd ℂ (w i1) * gInvExpl w i1 c
      else 0 := by
    intro w hw a b c
    unfold christoffel
    rw [hgInv_eq w hw]
    simp_rw [hdHol_g w]
    by_cases h0 : a = i0 ∧ b = i0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [true_and, ↓reduceIte, hi01, false_and, mul_ite, mul_one, mul_zero]
      simp
    · by_cases h1 : a = i1 ∧ b = i1
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [true_and, ↓reduceIte, hi10, false_and, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ]
        ring
      · have hzero : ∀ l, (gInvExpl w l c *
            (if a = i0 ∧ b = i0 ∧ l = i1 then (1 : ℂ)
             else if a = i1 ∧ b = i1 ∧ l = i1 then -(M : ℂ) * starRingEnd ℂ (w i1) else 0)) = 0 := by
          intro l
          have h0' : ¬(a = i0 ∧ b = i0 ∧ l = i1) := fun h => h0 ⟨h.1, h.2.1⟩
          have h1' : ¬(a = i1 ∧ b = i1 ∧ l = i1) := fun h => h1 ⟨h.1, h.2.1⟩
          simp [h0', h1']
        simp only [h0, h1, ↓reduceIte, hzero, Finset.sum_const_zero]
  -- Evaluate g 0, psiTensor g gHat 0, and ricciCurv g 0
  have hg0 : g 0 = 1 := by
    ext a b
    simp only [g, Matrix.of_apply, Pi.zero_apply, map_zero, mul_zero, sub_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have h1 : ¬(a = i0 ∧ a = i1) := fun h => hi01 (h.1.symm.trans h.2)
      have h2 : ¬(a = i1 ∧ a = i0) := fun h => hi01 (h.2.symm.trans h.1)
      simp [h1, h2]
    · have h3 : ¬(a = i1 ∧ b = i1) := fun h => hab (h.1.trans h.2.symm)
      simp [hab, h3]
  have hΔ0 : Δ 0 = 1 := by simp [Δ]
  have hdBar_Δ0 : ∀ j, dBar j Δ 0 = 0 := by
    intro j
    have hd0 := (hcoord_cd i0).differentiable (by norm_num) 0
    have hd0c := (hconj_cd i0).differentiable (by norm_num) 0
    have hd1 := (hcoord_cd i1).differentiable (by norm_num) 0
    have hd1c := (hconj_cd i1).differentiable (by norm_num) 0
    simp only [Δ]
    rw [dBar_sub j ((differentiableAt_const _).fun_sub ((hd1.const_mul _).fun_mul hd1c)) (hd0.fun_mul hd0c),
      dBar_sub j (differentiableAt_const _) ((hd1.const_mul _).fun_mul hd1c),
      dBar_const, dBar_mul j (hd1.const_mul _) hd1c, dBar_const_mul j _ hd1,
      dBar_mul j hd0 hd0c, dBar_coord, dBar_coord]
    simp
  have hric0 : ∀ a b, ricciCurv g 0 a b =
      if a = i0 ∧ b = i0 then 1
      else if a = i1 ∧ b = i1 then (M : ℂ)
      else 0 := by
    intro a b
    unfold ricciCurv riemannCurv
    simp only [Matrix.of_apply]
    have htrace : (fun w => ∑ k : Fin n, christoffel g w a k k) =ᶠ[nhds 0]
        (fun w => if a = i0 then -(starRingEnd ℂ (w i0)) * (Δ w)⁻¹
                  else if a = i1 then -(M : ℂ) * starRingEnd ℂ (w i1) * (Δ w)⁻¹
                  else 0) := by
      filter_upwards [hU_open.mem_nhds h0U] with w hw
      simp_rw [hchrist_g w hw]
      by_cases ha0 : a = i0
      · subst ha0
        simp only [true_and, ↓reduceIte, hi01, false_and]
        simp [gInvExpl, hi10]
      · by_cases ha1 : a = i1
        · subst ha1
          simp only [ha0, ↓reduceIte, false_and, true_and]
          simp [gInvExpl, hi10]
        · simp [ha0, ha1]
    have hsum_dBar : (∑ k : Fin n, -dBar b (fun w => christoffel g w a k k) 0) =
        -dBar b (fun w => ∑ k : Fin n, christoffel g w a k k) 0 := by
      rw [dBar_finset_sum _ b (fun k _ => (kahler_contDiffAt_christoffel hg_kahler h0U a k k).differentiableAt (by norm_num))]
      rw [Finset.sum_neg_distrib]
    rw [hsum_dBar, dBar_congr htrace]
    have hdΔinv : dBar b (fun w => (Δ w)⁻¹) 0 = 0 := by
      rw [dBar_inv b (hΔ_cd.differentiable (by norm_num) 0) (hΔ_ne 0 h0U), hdBar_Δ0 b, mul_zero]
    have hdΔinv_diff : DifferentiableAt ℝ (fun w => (Δ w)⁻¹) 0 :=
      (hΔ_cd.differentiable (by norm_num) 0).fun_inv (hΔ_ne 0 h0U)
    by_cases ha0 : a = i0
    · subst ha0
      simp only [↓reduceIte, true_and, hi01, false_and]
      have hd0c := (hconj_cd i0).differentiable (by norm_num) 0
      rw [dBar_mul b hd0c.fun_neg hdΔinv_diff, dBar_neg, dBar_conj_coord, hdΔinv, hΔ0]
      by_cases hb0 : b = i0 <;> simp [hb0]
    · by_cases ha1 : a = i1
      · subst ha1
        simp only [ha0, ↓reduceIte, false_and, true_and]
        have hd1c := (hconj_cd i1).differentiable (by norm_num) 0
        rw [dBar_mul b (hd1c.const_mul (-(M : ℂ))) hdΔinv_diff, dBar_const_mul b _ hd1c,
          dBar_conj_coord, hdΔinv, hΔ0]
        by_cases hb1 : b = i1 <;> simp [hb1]
      · simp [ha0, ha1, dBar_const]
  have hpsi0 : ∀ a b c, psiTensor g gHat 0 a b c =
      if a = i0 ∧ b = i0 ∧ c = i1 then 1 else 0 := by
    intro a b c
    unfold psiTensor
    rw [hgHat_christ 0 a b c, sub_zero, hchrist_g 0 h0U a b c]
    by_cases ha0 : a = i0 <;> by_cases hb0 : b = i0 <;> by_cases hc1 : c = i1 <;>
    simp [ha0, hb0, hc1, hi01, hi10, gInvExpl, hΔ0, Ne.symm]
  -- Check all conclusions at z = 0
  refine ⟨U, g, gHat, h0U, hg_kahler, hgHat_kahler, hgHat_flat, ?_, ?_, ?_⟩
  · -- IsPosDefHermitian (ricciCurv g 0 + g 0)
    have hdiag : ricciCurv g 0 + g 0 = Matrix.diagonal (fun a =>
        if a = i0 then (2 : ℂ) else if a = i1 then ((1 + M : ℝ) : ℂ) else 1) := by
      ext a b
      rw [Matrix.add_apply, hric0 a b, hg0]
      by_cases hab : a = b
      · subst hab
        by_cases ha0 : a = i0
        · subst ha0; simp; norm_num
        · by_cases ha1 : a = i1
          · subst ha1; simp [hi10]; ring
          · simp [ha0, ha1]
      · simp only [Matrix.one_apply_ne hab, add_zero, Matrix.diagonal_apply_ne _ hab]
        by_cases ha0 : a = i0
        · subst ha0; simp [Ne.symm hab, hi01]
        · by_cases ha1 : a = i1
          · subst ha1; simp [ha0, Ne.symm hab]
          · simp [ha0, ha1]
    rw [hdiag]
    refine ⟨?_, fun v hv => ?_⟩
    · ext a b
      by_cases hab : a = b
      · subst hab
        by_cases ha0 : a = i0
        · subst ha0; simp
        · by_cases ha1 : a = i1
          · subst ha1; simp [hi10]
          · simp [ha0, ha1]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hab,
          Matrix.diagonal_apply_ne _ (Ne.symm hab)]
    · obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
      simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      have hterm : ∀ k, (starRingEnd ℂ (v k) *
          ((if k = i0 then (2 : ℂ) else if k = i1 then ((1 + M : ℝ) : ℂ) else 1) * v k)).re =
          (if k = i0 then (2 : ℝ) else if k = i1 then 1 + M else 1) * Complex.normSq (v k) := by
        intro k
        by_cases hk0 : k = i0
        · subst hk0; simp only [↓reduceIte]
          have : starRingEnd ℂ (v i0) * (2 * v i0) = (2 : ℂ) * (v i0 * starRingEnd ℂ (v i0)) := by ring
          rw [this, Complex.mul_conj]; simp
        · by_cases hk1 : k = i1
          · subst hk1; simp only [hi10, ↓reduceIte]
            have : starRingEnd ℂ (v i1) * (((1 + M : ℝ) : ℂ) * v i1) =
                ((1 + M : ℝ) : ℂ) * (v i1 * starRingEnd ℂ (v i1)) := by ring
            rw [this, Complex.mul_conj]; simp
          · simp only [hk0, hk1, ↓reduceIte, one_mul]
            rw [mul_comm, Complex.mul_conj]; simp
      simp_rw [hterm]
      refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · refine mul_nonneg ?_ (Complex.normSq_nonneg _)
        split_ifs <;> linarith
      · refine mul_pos ?_ (Complex.normSq_pos.mpr hj)
        split_ifs <;> linarith
  · -- calabiS g gHat 0 = 1 > 0
    have hcollapse : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ),
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          F i j p q k l * (if i = i0 ∧ p = i0 ∧ k = i1 then (1 : ℂ) else 0) *
            starRingEnd ℂ (if j = i0 ∧ q = i0 ∧ l = i1 then (1 : ℂ) else 0)) =
        F i0 i0 i0 i0 i1 i1 := by
      intro F
      have hstep : ∀ i j p q k l,
          F i j p q k l * (if i = i0 ∧ p = i0 ∧ k = i1 then (1 : ℂ) else 0) *
            starRingEnd ℂ (if j = i0 ∧ q = i0 ∧ l = i1 then (1 : ℂ) else 0) =
          if l = i1 then if k = i1 then if q = i0 then if p = i0 then if j = i0 then
            if i = i0 then F i0 i0 i0 i0 i1 i1 else 0 else 0 else 0 else 0 else 0 else 0 := by
        intro i j p q k l
        by_cases hi : i = i0 <;> by_cases hj : j = i0 <;> by_cases hp : p = i0 <;>
        by_cases hq : q = i0 <;> by_cases hk : k = i1 <;> by_cases hl : l = i1 <;>
        simp [hi, hj, hp, hq, hk, hl]
      simp_rw [hstep]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hS0 : calabiS g gHat 0 = 1 := by
      unfold calabiS tensorNormSq tensorInner
      simp only [hg0, matrix_inv_one, hpsi0]
      rw [hcollapse (fun i j p q k l => (1 : Matrix (Fin n) (Fin n) ℂ) j i *
        (1 : Matrix (Fin n) (Fin n) ℂ) q p * (1 : Matrix (Fin n) (Fin n) ℂ) k l)]
      simp only [Matrix.one_apply_eq, mul_one, Complex.one_re]
    rw [hS0]; norm_num
  · -- ricciTerms = 2 - M < -C₁ * 1
    have hcollapse : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ),
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          F i j p q k l * (if i = i0 ∧ p = i0 ∧ k = i1 then (1 : ℂ) else 0) *
            starRingEnd ℂ (if j = i0 ∧ q = i0 ∧ l = i1 then (1 : ℂ) else 0)) =
        F i0 i0 i0 i0 i1 i1 := by
      intro F
      have hstep : ∀ i j p q k l,
          F i j p q k l * (if i = i0 ∧ p = i0 ∧ k = i1 then (1 : ℂ) else 0) *
            starRingEnd ℂ (if j = i0 ∧ q = i0 ∧ l = i1 then (1 : ℂ) else 0) =
          if l = i1 then if k = i1 then if q = i0 then if p = i0 then if j = i0 then
            if i = i0 then F i0 i0 i0 i0 i1 i1 else 0 else 0 else 0 else 0 else 0 else 0 := by
        intro i j p q k l
        by_cases hi : i = i0 <;> by_cases hj : j = i0 <;> by_cases hp : p = i0 <;>
        by_cases hq : q = i0 <;> by_cases hk : k = i1 <;> by_cases hl : l = i1 <;>
        simp [hi, hj, hp, hq, hk, hl]
      simp_rw [hstep]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hS0 : calabiS g gHat 0 = 1 := by
      unfold calabiS tensorNormSq tensorInner
      simp only [hg0, matrix_inv_one, hpsi0]
      rw [hcollapse (fun i j p q k l => (1 : Matrix (Fin n) (Fin n) ℂ) j i *
        (1 : Matrix (Fin n) (Fin n) ℂ) q p * (1 : Matrix (Fin n) (Fin n) ℂ) k l)]
      simp only [Matrix.one_apply_eq, mul_one, Complex.one_re]
    have hRT0 : ricciTerms (g 0) (g 0)⁻¹ (ricciCurv g 0) (psiTensor g gHat 0) = 2 - M := by
      unfold ricciTerms raiseRicci
      simp only [hg0, matrix_inv_one, Matrix.one_mul, Matrix.mul_one, hpsi0]
      rw [hcollapse (fun i j p q k l => ricciCurv g 0 j i * (1 : Matrix (Fin n) (Fin n) ℂ) q p * (1 : Matrix (Fin n) (Fin n) ℂ) k l)]
      rw [hcollapse (fun i j p q k l => (1 : Matrix (Fin n) (Fin n) ℂ) j i * ricciCurv g 0 q p * (1 : Matrix (Fin n) (Fin n) ℂ) k l)]
      rw [hcollapse (fun i j p q k l => (1 : Matrix (Fin n) (Fin n) ℂ) j i * (1 : Matrix (Fin n) (Fin n) ℂ) q p * ricciCurv g 0 k l)]
      simp only [hric0, Matrix.one_apply_eq, mul_one, one_mul, ↓reduceIte, hi10, and_self]
      simp; ring
    rw [hRT0, hS0]; linarith

end

end OMA.Proof_mo_328246_c2

open OMA.S_mo_328246_c2 OMA.Proof_mo_328246_c2

theorem OMA.solution : type_of% @OMA.S_mo_328246_c2.main := by
  refine ⟨?_, part2_nonflat_counterexample, ?_, ?_, part5_q2_sharpness⟩
  · -- Part 1
    intro n U g gHat hg hgH z hz
    refine ⟨fun i p k => psiTensor_eq_cov_g hg hz i p k,
            calabi_bochner hg hgH hz,
            fun i p k => lapTensor12_psi_eq hg hgH hz i p k,
            ?_, ?_⟩
    · rintro ⟨lam, hKE⟩ hFlat
      have hlap0 : ∀ i p k, lapTensor12 g (psiTensor g gHat) z i p k = 0 := by
        intro i p k
        rw [lapTensor12_psi_eq hg hgH hz i p k]
        have h1 : covHolEndo g (ricciEndo g) z i p k = 0 := by
          have heq : ∀ a b, (fun w => ricciEndo g w a b) =ᶠ[nhds z]
              (fun _ => (lam • (1 : Matrix (Fin n) (Fin n) ℂ)) a b) := by
            intro a b
            filter_upwards [hg.1.mem_nhds hz] with w hw
            have hre : ricciEndo g w = lam • (1 : Matrix (Fin n) (Fin n) ℂ) := by
              rw [ricciEndo, hKE w hw, Matrix.smul_mul, posDef_mul_inv (hg.2.2.1 w hw)]
            rw [hre]
          unfold covHolEndo
          rw [dHol_congr (heq p k)]
          have hpt : ∀ a b, ricciEndo g z a b = (lam • (1 : Matrix (Fin n) (Fin n) ℂ)) a b :=
            fun a b => (heq a b).eq_of_nhds
          simp_rw [hpt]
          exact covHolEndo_smul_one (g := g) (U := U) lam z i p k
        have h2 : ∀ α β, covHol12 g (fun w i' p' k' => riemannCurv gHat w i' β p' k') z α i p k = 0 := by
          intro α β
          have heq : (fun w => riemannCurv gHat w i β p k) =ᶠ[nhds z] (fun _ => (0 : ℂ)) := by
            filter_upwards [hg.1.mem_nhds hz] with w hw
            exact hFlat w hw i β p k
          unfold covHol12
          rw [dHol_congr heq, dHol_const]
          simp [hFlat z hz]
        simp [h1, h2]
      refine ⟨hlap0, ?_⟩
      have hinner : tensorInner (g z) (g z)⁻¹ (lapTensor12 g (psiTensor g gHat) z)
          (psiTensor g gHat z) = 0 := by
        unfold tensorInner; simp [hlap0]
      rw [hinner]; simp
    · intro hRic hFlat
      have hboch := calabi_bochner hg hgH hz
      have hlap0 : ∀ i p k, lapTensor12 g (psiTensor g gHat) z i p k = 0 := by
        intro i p k
        rw [lapTensor12_psi_eq hg hgH hz i p k]
        have h1 : covHolEndo g (ricciEndo g) z i p k = 0 := by
          have heq : (fun w => ricciEndo g w p k) =ᶠ[nhds z] (fun _ => (0 : ℂ)) := by
            filter_upwards [hg.1.mem_nhds hz] with w hw
            simp [ricciEndo, hRic w hw]
          unfold covHolEndo
          rw [dHol_congr heq, dHol_const]
          simp [ricciEndo, hRic z hz]
        have h2 : ∀ α β, covHol12 g (fun w i' p' k' => riemannCurv gHat w i' β p' k') z α i p k = 0 := by
          intro α β
          have heq : (fun w => riemannCurv gHat w i β p k) =ᶠ[nhds z] (fun _ => (0 : ℂ)) := by
            filter_upwards [hg.1.mem_nhds hz] with w hw
            exact hFlat w hw i β p k
          unfold covHol12
          rw [dHol_congr heq, dHol_const]
          simp [hFlat z hz]
        simp [h1, h2]
      have hinner : tensorInner (g z) (g z)⁻¹ (lapTensor12 g (psiTensor g gHat) z)
          (psiTensor g gHat z) = 0 := by
        unfold tensorInner; simp [hlap0]
      have hric0 : ricciTerms (g z) (g z)⁻¹ (ricciCurv g z) (psiTensor g gHat z) = 0 := by
        unfold ricciTerms raiseRicci; simp [hRic z hz]
      rw [hboch, hinner, hric0]; simp
  · -- Part 3
    intro n U g gHat ρ C R hg hgH hRic hFlat hρ hC hR z hz hgrad hlap
    exact cutoff_estimate hg hgH hRic hFlat hρ hC hR hz hgrad hlap
  · -- Part 4
    intro n U g gHat h Λ hg hgH hFlat hRic z hz
    have hlap_eq : ∀ i p k,
        lapTensor12 g (psiTensor g gHat) z i p k =
          -covHolEndo g (fun w => h w * (g w)⁻¹) z i p k := by
      intro i p k
      rw [lapTensor12_psi_eq hg hgH hz i p k]
      have h2 : ∀ α β, covHol12 g (fun w i' p' k' => riemannCurv gHat w i' β p' k') z α i p k = 0 := by
        intro α β
        have heq : (fun w => riemannCurv gHat w i β p k) =ᶠ[nhds z] (fun _ => (0 : ℂ)) := by
          filter_upwards [hg.1.mem_nhds hz] with w hw
          exact hFlat w hw i β p k
        unfold covHol12
        rw [dHol_congr heq, dHol_const]
        simp [hFlat z hz]
      simp only [h2, mul_zero, Finset.sum_const_zero, add_zero]
      congr 1
      have heq_endo : ∀ a b, (fun w => ricciEndo g w a b) =ᶠ[nhds z]
          (fun w => (-((1 : Matrix (Fin n) (Fin n) ℂ)) + h w * (g w)⁻¹) a b) := by
        intro a b
        filter_upwards [hg.1.mem_nhds hz] with w hw
        have hr : ricciEndo g w = -(1 : Matrix (Fin n) (Fin n) ℂ) + h w * (g w)⁻¹ := by
          rw [ricciEndo, hRic w hw, Matrix.add_mul, Matrix.neg_mul, posDef_mul_inv (hg.2.2.1 w hw)]
        rw [hr]
      have hd_h : DifferentiableAt ℝ (fun w => (h w * (g w)⁻¹) p k) z := by
        have hric_d : DifferentiableAt ℝ (fun w => ricciEndo g w p k) z := by
          have heq_c : (fun w => ricciEndo g w p k) =ᶠ[nhds z]
              (fun w => ∑ α : Fin n, ∑ β : Fin n, (g w)⁻¹ β α * riemannCurv g w α β p k) := by
            filter_upwards [hg.1.mem_nhds hz] with w hw
            exact (ricciEndo_eq_contract hg hw p k).symm
          exact (DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
            ((kahler_contDiffAt_gInv hg hz β α).differentiableAt (by norm_num)).fun_mul
              ((kahler_contDiffAt_riemann hg hz α β p k).differentiableAt (by norm_num))).congr_of_eventuallyEq heq_c
        have heq2 : (fun w => (h w * (g w)⁻¹) p k) =ᶠ[nhds z]
            (fun w => ricciEndo g w p k + (1 : Matrix (Fin n) (Fin n) ℂ) p k) := by
          filter_upwards [heq_endo p k] with w hw
          simp only [Matrix.add_apply, Matrix.neg_apply] at hw
          linear_combination -hw
        exact (hric_d.fun_add (differentiableAt_const _)).congr_of_eventuallyEq heq2
      unfold covHolEndo
      rw [dHol_congr (heq_endo p k)]
      simp only [Matrix.add_apply, Matrix.neg_apply]
      rw [dHol_add i (differentiableAt_const _) hd_h, dHol_const, zero_add]
      have hpt : ∀ a b, ricciEndo g z a b = -(1 : Matrix (Fin n) (Fin n) ℂ) a b + (h z * (g z)⁻¹) a b := by
        intro a b; simpa [Matrix.add_apply, Matrix.neg_apply] using (heq_endo a b).eq_of_nhds
      simp_rw [hpt, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have hcancel :
          -(∑ m : Fin n, christoffel g z i m k * (1 : Matrix (Fin n) (Fin n) ℂ) p m) -
          -(∑ m : Fin n, christoffel g z i p m * (1 : Matrix (Fin n) (Fin n) ℂ) m k) = 0 := by
        simp [Matrix.one_apply]
      linear_combination hcancel
    refine ⟨hlap_eq, fun hbd => ?_⟩
    have hric_bound : ricciTerms (g z) (g z)⁻¹ (ricciCurv g z) (psiTensor g gHat z) ≥
        -(1 + Λ) * calabiS g gHat z := by
      rw [hRic z hz, ricciTerms_add, ricciTerms_neg_g (hg.2.2.1 z hz)]
      have hh := ricciTerms_bounded_ge (hg.2.2.1 z hz) hbd (psiTensor g gHat z)
      unfold calabiS
      linarith
    refine ⟨hric_bound, ?_⟩
    have hboch := calabi_bochner hg hgH hz
    have hlap_fun : lapTensor12 g (psiTensor g gHat) z =
        fun i p k => -covHolEndo g (fun w => h w * (g w)⁻¹) z i p k := by
      ext i p k; exact hlap_eq i p k
    have hyoung := tensorInner_young (hg.2.2.1 z hz)
      (lapTensor12 g (psiTensor g gHat) z) (psiTensor g gHat z)
    have hnorm_eq : tensorNormSq (g z) (g z)⁻¹ (lapTensor12 g (psiTensor g gHat) z) =
        tensorNormSq (g z) (g z)⁻¹ (covHolEndo g (fun w => h w * (g w)⁻¹) z) := by
      unfold tensorNormSq tensorInner
      rw [hlap_fun]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp [map_neg]
    rw [hnorm_eq] at hyoung
    rw [hboch]
    change _ ≥ _ - (2 + Λ) * tensorNormSq (g z) (g z)⁻¹ (psiTensor g gHat z) - _
    change ricciTerms (g z) (g z)⁻¹ (ricciCurv g z) (psiTensor g gHat z) ≥
      -(1 + Λ) * tensorNormSq (g z) (g z)⁻¹ (psiTensor g gHat z) at hric_bound
    linarith
