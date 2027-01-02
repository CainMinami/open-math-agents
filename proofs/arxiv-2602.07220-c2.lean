import OMAStatements.S_arxiv_2602_07220_c2
import Mathlib

/-!
Proof of arxiv-2602.07220-c2. The conjecture is Conjecture 3.8 of J. Ahn and E. Kerman, On the symplectic capacity and
mean width of convex bodies, https://arxiv.org/abs/2602.07220. The counterexample and its proof are our own.

Let `0 < e ≤ 1`, and write `w = x + iy` and `z` for the coordinates `j` and `k`. Apply to a point with `|w| ≤ 1` and
all other coordinates zero, one after the other:
(1) the squeeze `w ↦ x / e^3 + i e^3 y`;
(2) the shear `z ↦ z + i (Im w + e)`, `w ↦ w - Re z`;
(3) the twist `z ↦ exp(-i Re w / e) z`, `w ↦ w - i |z|^2 / (2 e)`;
(4) the squeeze `Re w ↦ e^4 Re w`, `Im w ↦ e^(-4) Im w + e^(-3) / 2`.
All four are symplectomorphisms of `C^n`, and the result has `|z| ≤ e + e^3` and `w = e x - i e y^2 / 2`. So the
flat unit disc goes into the ball of radius `5 e`, and by compactness so does the polydisc `K` with one radius `1` and
the other radii `r`, if `r > 0` is small. Hence `nlmw(K) ≤ 10 e`. On the other hand `h_K(u) ≥ |u_j|`, and the average of
`|u_1| + ... + |u_n| ≥ |u|^2 = 1` over the sphere is at least `1`, so for some `j` the mean width of `K` is at least
`2 / n`, whatever `r` is. The body `K` is toric.
-/

open OMA.S_arxiv_2602_07220_c2 Set MeasureTheory Metric
open scoped InnerProductSpace ContDiff

/-! ### Symplectic maps acting on two of the coordinates -/

theorem sf_eq {n : ℕ} (v w : Space n) :
    symplecticForm v w = ∑ i, ((v i).re * (w i).im - (v i).im * (w i).re) := by
  unfold symplecticForm
  rw [PiLp.inner_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_im]
  ring

theorem two_sum {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (f g : Fin n → ℝ)
    (h : ∀ i, i ≠ j → i ≠ k → f i = g i) (h2 : f j + f k = g j + g k) :
    ∑ i, f i = ∑ i, g i := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add j k hjk (fun x hx => by rw [h x hx.1 hx.2, sub_self])]
  linarith

/-- Replace the coordinates `j` and `k` by `G` and `F`. -/
noncomputable def upd {n : ℕ} (j k : Fin n) (G F : Space n → ℂ) (v : Space n) : Space n :=
  WithLp.toLp 2 (fun i => if i = j then G v else if i = k then F v else v i)

theorem upd_j {n : ℕ} (j k : Fin n) (G F : Space n → ℂ) (v : Space n) : upd j k G F v j = G v := by
  simp [upd]

theorem upd_k {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (G F : Space n → ℂ) (v : Space n) :
    upd j k G F v k = F v := by
  simp [upd, hjk.symm]

theorem upd_o {n : ℕ} {j k i : Fin n} (G F : Space n → ℂ) (v : Space n) (h1 : i ≠ j) (h2 : i ≠ k) :
    upd j k G F v i = v i := by
  simp [upd, h1, h2]

theorem contDiff_coord {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun v : Space n => v i) :=
  ((EuclideanSpace.proj i : Space n →L[ℂ] ℂ).restrictScalars ℝ).contDiff

theorem contDiff_coord_re {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun v : Space n => (v i).re) :=
  Complex.reCLM.contDiff.comp (contDiff_coord i)

theorem contDiff_coord_im {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun v : Space n => (v i).im) :=
  Complex.imCLM.contDiff.comp (contDiff_coord i)

theorem contDiff_ofReal' {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun v => (f v : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

theorem contDiff_upd {n : ℕ} (j k : Fin n) {G F : Space n → ℂ} (hG : ContDiff ℝ ∞ G)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (upd j k G F) := by
  refine contDiff_piLp' 2 fun i => ?_
  by_cases h1 : i = j
  · subst h1
    simpa only [upd_j] using hG
  · by_cases h2 : i = k
    · subst h2
      simpa only [upd_k (Ne.symm h1)] using hF
    · simpa only [upd_o G F _ h1 h2] using contDiff_coord i

theorem symp_upd {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (G F G' F' : Space n → ℂ)
    (hG : ContDiff ℝ ∞ G) (hF : ContDiff ℝ ∞ F) (hG' : ContDiff ℝ ∞ G') (hF' : ContDiff ℝ ∞ F')
    (h1 : ∀ v, G' (upd j k G F v) = v j) (h2 : ∀ v, F' (upd j k G F v) = v k)
    (h3 : ∀ v, G (upd j k G' F' v) = v j) (h4 : ∀ v, F (upd j k G' F' v) = v k)
    (DG DF : Space n → Space n → ℂ)
    (hDG : ∀ v u, HasDerivAt (fun t : ℝ => G (v + t • u)) (DG v u) 0)
    (hDF : ∀ v u, HasDerivAt (fun t : ℝ => F (v + t • u)) (DF v u) 0)
    (hω : ∀ v u w, ((DG v u).re * (DG v w).im - (DG v u).im * (DG v w).re) +
      ((DF v u).re * (DF v w).im - (DF v u).im * (DF v w).re) =
      ((u j).re * (w j).im - (u j).im * (w j).re) + ((u k).re * (w k).im - (u k).im * (w k).re)) :
    IsSymplectomorphism (upd j k G F) := by
  have hf := contDiff_upd j k hG hF
  have inv : ∀ A B A' B' : Space n → ℂ, (∀ v, A' (upd j k A B v) = v j) →
      (∀ v, B' (upd j k A B v) = v k) → ∀ v, upd j k A' B' (upd j k A B v) = v := by
    intro A B A' B' h1 h2 v
    ext i
    by_cases hi : i = j
    · subst hi; rw [upd_j, h1]
    · by_cases hi' : i = k
      · subst hi'; rw [upd_k hjk, h2]
      · rw [upd_o _ _ _ hi hi', upd_o _ _ _ hi hi']
  refine ⟨hf, ⟨upd j k G' F', contDiff_upd j k hG' hF', inv _ _ _ _ h1 h2, inv _ _ _ _ h3 h4⟩, ?_⟩
  have comp : ∀ v u i, HasDerivAt (fun t : ℝ => upd j k G F (v + t • u) i)
      ((fderiv ℝ (upd j k G F) v u) i) 0 := by
    intro v u i
    have e1 : HasFDerivAt (upd j k G F) (fderiv ℝ (upd j k G F) v) v :=
      (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
    have e2 : HasDerivAt (fun t : ℝ => v + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
    have e1' : HasFDerivAt (upd j k G F) (fderiv ℝ (upd j k G F) v) (v + (0 : ℝ) • u) := by
      simpa using e1
    have e3 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => v + t • u) (0 : ℝ) e1' e2
    exact (((EuclideanSpace.proj i : Space n →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) e3
  have cj : ∀ v u, (fderiv ℝ (upd j k G F) v u) j = DG v u := fun v u =>
    (comp v u j).unique (by simpa only [upd_j] using hDG v u)
  have ck : ∀ v u, (fderiv ℝ (upd j k G F) v u) k = DF v u := fun v u =>
    (comp v u k).unique (by simpa only [upd_k hjk] using hDF v u)
  have co : ∀ v u i, i ≠ j → i ≠ k → (fderiv ℝ (upd j k G F) v u) i = u i := by
    intro v u i hi hi'
    refine (comp v u i).unique ?_
    simp only [upd_o _ _ _ hi hi']
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (u i)).const_add (v i)
    simpa using this
  intro v u w
  rw [sf_eq, sf_eq]
  refine two_sum hjk _ _ (fun i hi hi' => ?_) ?_
  · rw [co v u i hi hi', co v w i hi hi']
  · rw [cj, cj, ck, ck]
    exact hω v u w

theorem symp_comp {n : ℕ} {f g : Space n → Space n} (hg : IsSymplectomorphism g)
    (hf : IsSymplectomorphism f) : IsSymplectomorphism (g ∘ f) := by
  obtain ⟨hf, ⟨f', hf', hfl, hfr⟩, hfω⟩ := hf
  obtain ⟨hg, ⟨g', hg', hgl, hgr⟩, hgω⟩ := hg
  refine ⟨hg.comp hf, ⟨f' ∘ g', hf'.comp hg', hgl.comp hfl, hgr.comp hfr⟩, ?_⟩
  intro x v w
  rw [fderiv_comp x (hg.differentiable (by simp)).differentiableAt
    (hf.differentiable (by simp)).differentiableAt]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hgω, hfω]

/-! ### The three building blocks -/

theorem line {n : ℕ} (v u : Space n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => (v + t • u) i) (u i) 0 := by
  have := ((hasDerivAt_id (0 : ℝ)).smul_const (u i)).const_add (v i)
  simpa using this

theorem line_re {n : ℕ} (v u : Space n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => ((v + t • u) i).re) (u i).re 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line v u i)

theorem line_im {n : ℕ} (v u : Space n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => ((v + t • u) i).im) (u i).im 0 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line v u i)

/-- Squeeze the plane `j` and translate it. -/
noncomputable def sqz {n : ℕ} (j k : Fin n) (l b : ℝ) : Space n → Space n :=
  upd j k (fun v => ((l * (v j).re : ℝ) : ℂ) + ((l⁻¹ * (v j).im + b : ℝ) : ℂ) * Complex.I)
    (fun v => v k)

/-- The linear shear mixing the planes `j` and `k`, with a translation. -/
noncomputable def sh {n : ℕ} (j k : Fin n) (c : ℝ) : Space n → Space n :=
  upd j k (fun v => v j - ((v k).re : ℂ)) (fun v => v k + (((v j).im + c : ℝ) : ℂ) * Complex.I)

/-- The twist: rotate the plane `k` by an angle proportional to the real part of the coordinate `j`. -/
noncomputable def tw {n : ℕ} (j k : Fin n) (κ : ℝ) : Space n → Space n :=
  upd j k (fun v => v j + ((κ * ((v k).re ^ 2 + (v k).im ^ 2) / 2 : ℝ) : ℂ) * Complex.I)
    (fun v => Complex.exp (((κ * (v j).re : ℝ) : ℂ) * Complex.I) * v k)

theorem symp_sqz {n : ℕ} {j k : Fin n} (hjk : j ≠ k) {l : ℝ} (hl : l ≠ 0) (b : ℝ) :
    IsSymplectomorphism (sqz j k l b) := by
  refine symp_upd hjk _ _
    (fun v => ((l⁻¹ * (v j).re : ℝ) : ℂ) + ((l * ((v j).im - b) : ℝ) : ℂ) * Complex.I)
    (fun v => v k) ?_ (contDiff_coord k) ?_ (contDiff_coord k) ?_ ?_ ?_ ?_
    (fun _ u => ((l * (u j).re : ℝ) : ℂ) + ((l⁻¹ * (u j).im : ℝ) : ℂ) * Complex.I)
    (fun _ u => u k) ?_ (fun v u => line v u k) ?_
  · exact (contDiff_ofReal' (contDiff_const.mul (contDiff_coord_re j))).add
      ((contDiff_ofReal' ((contDiff_const.mul (contDiff_coord_im j)).add contDiff_const)).mul
        contDiff_const)
  · exact (contDiff_ofReal' (contDiff_const.mul (contDiff_coord_re j))).add
      ((contDiff_ofReal' (contDiff_const.mul ((contDiff_coord_im j).sub contDiff_const))).mul
        contDiff_const)
  · intro v
    simp only [upd_j]
    apply Complex.ext <;> simp <;> field_simp <;> ring
  · intro v
    simp only [upd_k hjk]
  · intro v
    simp only [upd_j]
    apply Complex.ext <;> simp <;> field_simp <;> ring
  · intro v
    simp only [upd_k hjk]
  · intro v u
    exact (((line_re v u j).const_mul l).ofReal_comp).add
      (((((line_im v u j).const_mul l⁻¹).add_const b).ofReal_comp).mul_const Complex.I)
  · intro v u w
    simp
    field_simp

theorem symp_sh {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (c : ℝ) : IsSymplectomorphism (sh j k c) := by
  refine symp_upd hjk _ _
    (fun v => v j + ((v k).re : ℂ)) (fun v => v k - (((v j).im + c : ℝ) : ℂ) * Complex.I)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ u => u j - ((u k).re : ℂ)) (fun _ u => u k + ((u j).im : ℂ) * Complex.I) ?_ ?_ ?_
  · exact (contDiff_coord j).sub (contDiff_ofReal' (contDiff_coord_re k))
  · exact (contDiff_coord k).add
      ((contDiff_ofReal' ((contDiff_coord_im j).add contDiff_const)).mul contDiff_const)
  · exact (contDiff_coord j).add (contDiff_ofReal' (contDiff_coord_re k))
  · exact (contDiff_coord k).sub
      ((contDiff_ofReal' ((contDiff_coord_im j).add contDiff_const)).mul contDiff_const)
  · intro v
    simp only [upd_j, upd_k hjk]
    apply Complex.ext <;> simp
  · intro v
    simp only [upd_j, upd_k hjk]
    apply Complex.ext <;> simp
  · intro v
    simp only [upd_j, upd_k hjk]
    apply Complex.ext <;> simp
  · intro v
    simp only [upd_j, upd_k hjk]
    apply Complex.ext <;> simp
  · intro v u
    exact (line v u j).sub (line_re v u k).ofReal_comp
  · intro v u
    exact (line v u k).add ((((line_im v u j).add_const c).ofReal_comp).mul_const Complex.I)
  · intro v u w
    simp
    ring

theorem rot_sq (θ : ℝ) (z : ℂ) : (Complex.exp ((θ : ℂ) * Complex.I) * z).re ^ 2 +
    (Complex.exp ((θ : ℂ) * Complex.I) * z).im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (z.re ^ 2 + z.im ^ 2) * Real.sin_sq_add_cos_sq θ

theorem contDiff_tw {n : ℕ} (j k : Fin n) (κ : ℝ) :
    ContDiff ℝ ∞ (fun v : Space n =>
      v j + ((κ * ((v k).re ^ 2 + (v k).im ^ 2) / 2 : ℝ) : ℂ) * Complex.I) ∧
    ContDiff ℝ ∞ (fun v : Space n =>
      Complex.exp (((κ * (v j).re : ℝ) : ℂ) * Complex.I) * v k) := by
  constructor
  · exact (contDiff_coord j).add ((contDiff_ofReal' ((contDiff_const.mul
      (((contDiff_coord_re k).pow 2).add ((contDiff_coord_im k).pow 2))).div_const 2)).mul
        contDiff_const)
  · exact (((contDiff_ofReal' (contDiff_const.mul (contDiff_coord_re j))).mul
      contDiff_const).cexp).mul (contDiff_coord k)

theorem symp_tw {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (κ : ℝ) : IsSymplectomorphism (tw j k κ) := by
  have inv : ∀ κ κ' : ℝ, κ' = -κ → ∀ v : Space n,
      (fun v : Space n => v j + ((κ' * ((v k).re ^ 2 + (v k).im ^ 2) / 2 : ℝ) : ℂ) * Complex.I)
        (tw j k κ v) = v j ∧
      (fun v : Space n => Complex.exp (((κ' * (v j).re : ℝ) : ℂ) * Complex.I) * v k)
        (tw j k κ v) = v k := by
    intro κ κ' h v
    subst h
    simp only [tw, upd_j, upd_k hjk, rot_sq]
    constructor
    · push_cast
      ring
    · rw [← mul_assoc, ← Complex.exp_add]
      have : (((-κ * (v j + ((κ * ((v k).re ^ 2 + (v k).im ^ 2) / 2 : ℝ) : ℂ) * Complex.I).re : ℝ) : ℂ)
          * Complex.I + ((κ * (v j).re : ℝ) : ℂ) * Complex.I) = 0 := by
        rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re]
        push_cast
        ring
      rw [this, Complex.exp_zero, one_mul]
  refine symp_upd hjk _ _ _ _ (contDiff_tw j k κ).1 (contDiff_tw j k κ).2
    (contDiff_tw j k (-κ)).1 (contDiff_tw j k (-κ)).2
    (fun v => (inv κ (-κ) rfl v).1) (fun v => (inv κ (-κ) rfl v).2)
    (fun v => (inv (-κ) κ (by ring) v).1) (fun v => (inv (-κ) κ (by ring) v).2)
    (fun v u => u j + ((κ * ((v k).re * (u k).re + (v k).im * (u k).im) : ℝ) : ℂ) * Complex.I)
    (fun v u => Complex.exp (((κ * (v j).re : ℝ) : ℂ) * Complex.I) *
      (u k + ((κ * (u j).re : ℝ) : ℂ) * Complex.I * v k)) ?_ ?_ ?_
  · intro v u
    have h := (line v u j).add (((((((line_re v u k).pow 2).add ((line_im v u k).pow 2)).const_mul
      κ).div_const 2).ofReal_comp).mul_const Complex.I)
    refine h.congr_deriv ?_
    simp
    ring
  · intro v u
    have h := ((((((line_re v u j).const_mul κ).ofReal_comp).mul_const Complex.I).cexp)).mul
      (line v u k)
    refine h.congr_deriv ?_
    simp
    ring
  · intro v u w
    have key : ∀ (θ : ℝ) (a b : ℂ), (Complex.exp ((θ : ℂ) * Complex.I) * a).re *
        (Complex.exp ((θ : ℂ) * Complex.I) * b).im - (Complex.exp ((θ : ℂ) * Complex.I) * a).im *
        (Complex.exp ((θ : ℂ) * Complex.I) * b).re = a.re * b.im - a.im * b.re := by
      intro θ a b
      simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      linear_combination (a.re * b.im - a.im * b.re) * Real.sin_sq_add_cos_sq θ
    simp only [key]
    simp
    ring

/-! ### The compressing symplectomorphism -/

theorem re_add' (z : ℂ) (b : ℝ) : (z + (b : ℂ) * Complex.I).re = z.re := by simp

theorem im_add' (z : ℂ) (b : ℝ) : (z + (b : ℂ) * Complex.I).im = z.im + b := by simp

theorem re_sub' (z : ℂ) (a : ℝ) : (z - (a : ℂ)).re = z.re - a := by simp

theorem im_sub' (z : ℂ) (a : ℝ) : (z - (a : ℂ)).im = z.im := by simp

theorem norm_le_of_two {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (w : Space n)
    (h : ∀ i, i ≠ j → i ≠ k → w i = 0) : ‖w‖ ≤ ‖w j‖ + ‖w k‖ := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_eq_add j k hjk (fun x hx => by rw [h x hx.1 hx.2]; simp)]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg (w j), norm_nonneg (w k)]

/-- The disc `D(1)` in the plane `j`, thickened by discs of radius `r` in the other planes. -/
def poly {n : ℕ} (j : Fin n) (r : ℝ) : Set (Space n) :=
  {v | ∀ i, ‖v i‖ ≤ if i = j then 1 else r}

theorem exists_compress {n : ℕ} {j k : Fin n} (hjk : j ≠ k) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    ∃ f : Space n → Space n, IsSymplectomorphism f ∧ ∀ v ∈ poly j 0, ‖f v‖ < 5 * e := by
  have hm : (e ^ 3)⁻¹ ≠ 0 := by positivity
  have hm' : e * e ^ 3 ≠ 0 := by positivity
  refine ⟨sqz j k (e * e ^ 3) ((e ^ 3)⁻¹ / 2) ∘ tw j k (-e⁻¹) ∘ sh j k e ∘ sqz j k (e ^ 3)⁻¹ 0,
    symp_comp (symp_sqz hjk hm' _) (symp_comp (symp_tw hjk _) (symp_comp (symp_sh hjk _)
      (symp_sqz hjk hm _))), ?_⟩
  intro v hv
  have hvj : ‖v j‖ ≤ 1 := by simpa using hv j
  have hv0 : ∀ i, i ≠ j → v i = 0 := fun i hi => by simpa [hi] using hv i
  have hvk := hv0 k hjk.symm
  set x := (v j).re with hx
  set y := (v j).im with hy
  have hx1 : |x| ≤ 1 := (Complex.abs_re_le_norm _).trans hvj
  have hy1 : |y| ≤ 1 := (Complex.abs_im_le_norm _).trans hvj
  set w := (sqz j k (e * e ^ 3) ((e ^ 3)⁻¹ / 2) ∘ tw j k (-e⁻¹) ∘ sh j k e ∘ sqz j k (e ^ 3)⁻¹ 0) v
    with hw
  have wo : ∀ i, i ≠ j → i ≠ k → w i = 0 := by
    intro i hi hi'
    simp only [hw, Function.comp_apply, sqz, sh, tw, upd_o _ _ _ hi hi']
    exact hv0 i hi
  have wj : w j = ((e * x : ℝ) : ℂ) + ((-(e * y ^ 2 / 2) : ℝ) : ℂ) * Complex.I := by
    simp only [hw, Function.comp_apply, sqz, sh, tw, upd_j, upd_k hjk, hvk]
    apply Complex.ext
    · simp only [re_add', im_add', re_sub', im_sub', Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im, ← hx, ← hy]
      field_simp
      ring
    · simp only [re_add', im_add', re_sub', im_sub', Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im, ← hx, ← hy]
      field_simp
      ring
  have wk : ‖w k‖ = |e ^ 3 * y + e| := by
    simp only [hw, Function.comp_apply, sqz, sh, tw, upd_j, upd_k hjk, hvk]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, zero_add, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    congr 1
    simp only [re_add', im_add', re_sub', im_sub', Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, ← hx, ← hy, inv_inv, zero_add, add_zero]
  have b1 : ‖w j‖ ≤ e + e / 2 := by
    rw [wj]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos he]
      nlinarith
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity)]
      have : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy1
      nlinarith
  have b2 : ‖w k‖ ≤ e + e := by
    rw [wk]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos he, abs_of_pos (by positivity : (0 : ℝ) < e ^ 3)]
    have h3 : e ^ 3 ≤ e := by
      have : e ^ 2 ≤ 1 := pow_le_one₀ he.le he1
      nlinarith
    have : e ^ 3 * |y| ≤ e ^ 3 * 1 := by gcongr
    linarith
  have := norm_le_of_two hjk w wo
  linarith

/-! ### The polydiscs -/

theorem norm_le_mul {n : ℕ} (w : Space n) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖w i‖ ≤ r) :
    ‖w‖ ≤ n * r := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  have h1 : ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin n, r ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := h i
    gcongr
  have h2 : ∑ _i : Fin n, r ^ 2 = n * r ^ 2 := by simp
  have h3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by norm_num) n
  have h4 : (n : ℝ) * r ^ 2 ≤ (n : ℝ) ^ 2 * r ^ 2 := by gcongr
  rw [mul_pow]
  linarith

theorem continuous_coord {n : ℕ} (i : Fin n) : Continuous (fun v : Space n => v i) :=
  (contDiff_coord i).continuous

theorem isCompact_poly {n : ℕ} (j : Fin n) {r : ℝ} (hr : 0 ≤ r) : IsCompact (poly j r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : poly j r = ⋂ i, {v : Space n | ‖v i‖ ≤ if i = j then 1 else r} := by
      ext v; simp [poly]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (continuous_coord i).norm continuous_const
  · refine isBounded_iff_forall_norm_le.mpr ⟨n * (1 + r), fun v hv => ?_⟩
    refine norm_le_mul v (by linarith) fun i => (hv i).trans ?_
    split_ifs <;> linarith

theorem convex_poly {n : ℕ} (j : Fin n) (r : ℝ) : Convex ℝ (poly j r) := by
  intro v hv w hw a b ha hb hab i
  have h1 := hv i
  have h2 := hw i
  have e : (a • v + b • w) i = (a : ℂ) * v i + (b : ℂ) * w i := by simp
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb]
  calc a * ‖v i‖ + b * ‖w i‖ ≤ a * (if i = j then 1 else r) + b * (if i = j then 1 else r) := by
        gcongr
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem interior_poly {n : ℕ} (j : Fin n) {r : ℝ} (hr : 0 < r) : (interior (poly j r)).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨⋂ i, {v : Space n | ‖v i‖ < if i = j then 1 else r}, ?_, ?_, ?_⟩⟩
  · intro v hv i
    exact (mem_iInter.mp hv i).le
  · exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_coord i).norm continuous_const
  · refine mem_iInter.mpr fun i => ?_
    simp only [mem_ofPred_eq, PiLp.zero_apply, norm_zero]
    split_ifs <;> linarith

theorem toric_poly {n : ℕ} (j : Fin n) (r : ℝ) : IsToric (poly j r) := by
  intro c hc
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    have := hz i
    simpa [hc i] using this
  · intro hv
    refine ⟨WithLp.toLp 2 (fun i => (c i)⁻¹ * v i), fun i => ?_, ?_⟩
    · have := hv i
      simpa [hc i] using this
    · ext i
      have : c i ≠ 0 := by
        intro h
        have := hc i
        simp [h] at this
      simp [this]

theorem exists_thickening {n : ℕ} (j : Fin n) {f : Space n → Space n} (hf : Continuous f) {ρ : ℝ}
    (h : ∀ v ∈ poly j 0, ‖f v‖ < ρ) : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ poly j r, ‖f v‖ < ρ := by
  have hU : IsOpen {v | ‖f v‖ < ρ} := isOpen_lt hf.norm continuous_const
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_poly j le_rfl).exists_cthickening_subset_open hU h
  refine ⟨δ / (n + 1), by positivity, fun v hv => hsub ?_⟩
  set v0 : Space n := WithLp.toLp 2 (fun i => if i = j then v i else 0) with hv0
  refine mem_cthickening_of_dist_le v v0 δ _ ?_ ?_
  · intro i
    have := hv i
    by_cases hi : i = j
    · simpa [hv0, hi] using this
    · simp [hv0, hi]
  · rw [dist_eq_norm]
    have h1 : ‖v - v0‖ ≤ n * (δ / (n + 1)) := by
      refine norm_le_mul _ (by positivity) fun i => ?_
      have := hv i
      by_cases hi : i = j
      · simp [hv0, hi]
        positivity
      · simpa [hv0, hi] using this
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-! ### Mean widths -/

theorem isProb {n : ℕ} (hn : 2 ≤ n) : IsProbabilityMeasure (sphereProbability n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h0 : (volume : Measure (Space n)).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  refine ⟨?_⟩
  unfold sphereProbability
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]

theorem inner_re_le {n : ℕ} {ρ : ℝ} (k : Space n) (hk : ‖k‖ ≤ ρ) (u : Space n) (hu : ‖u‖ = 1) :
    (inner ℂ k u).re ≤ ρ := by
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm k u).trans ?_)
  rw [hu, mul_one]
  exact hk

theorem support_bdd {n : ℕ} {K : Set (Space n)} {ρ : ℝ} (hK : ∀ k ∈ K, ‖k‖ ≤ ρ) (u : Space n)
    (hu : ‖u‖ = 1) : BddAbove ((fun k : Space n => (inner ℂ k u).re) '' K) := by
  refine ⟨ρ, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact inner_re_le k (hK k hk) u hu

theorem support_add_nonneg {n : ℕ} {K : Set (Space n)} {ρ : ℝ} (hK : ∀ k ∈ K, ‖k‖ ≤ ρ)
    (u : Space n) (hu : ‖u‖ = 1) : 0 ≤ supportFunction K u + supportFunction K (-u) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · simp [supportFunction]
  · have h1 : (inner ℂ k u).re ≤ supportFunction K u := le_csSup (support_bdd hK u hu) ⟨k, hk, rfl⟩
    have h2 : (inner ℂ k (-u)).re ≤ supportFunction K (-u) :=
      le_csSup (support_bdd hK (-u) (by rwa [norm_neg])) ⟨k, hk, rfl⟩
    rw [inner_neg_right, Complex.neg_re] at h2
    linarith

theorem meanWidth_nonneg {n : ℕ} {K : Set (Space n)} (hK : IsCompact K) : 0 ≤ meanWidth K := by
  obtain ⟨ρ, hρ⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  exact integral_nonneg fun u => support_add_nonneg hρ u (mem_sphere_zero_iff_norm.mp u.2)

theorem meanWidth_le {n : ℕ} (hn : 2 ≤ n) {K : Set (Space n)} (hne : K.Nonempty) {ρ : ℝ}
    (hK : ∀ k ∈ K, ‖k‖ ≤ ρ) : meanWidth K ≤ 2 * ρ := by
  have := isProb hn
  have h1 : ∀ u : Space n, ‖u‖ = 1 → supportFunction K u ≤ ρ := by
    intro u hu
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨k, hk, rfl⟩
    exact inner_re_le k (hK k hk) u hu
  have h2 : meanWidth K ≤ ∫ _u : sphere (0 : Space n) 1, 2 * ρ ∂sphereProbability n := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u =>
      support_add_nonneg hK u (mem_sphere_zero_iff_norm.mp u.2)) (integrable_const _)
      (Filter.Eventually.of_forall fun u => ?_)
    have hu := mem_sphere_zero_iff_norm.mp u.2
    have a := h1 u hu
    have b := h1 (-(u : Space n)) (by rwa [norm_neg])
    show supportFunction K (u : Space n) + supportFunction K (-(u : Space n)) ≤ 2 * ρ
    linarith
  simpa using h2

theorem continuous_support {n : ℕ} {K : Set (Space n)} (hK : IsCompact K) :
    Continuous (supportFunction K) := by
  unfold supportFunction
  refine hK.continuous_sSup (f := fun (u : Space n) (k : Space n) => (inner ℂ k u).re) ?_
  exact Complex.continuous_re.comp (continuous_snd.inner continuous_fst)

theorem coord_le_support {n : ℕ} (j : Fin n) {r : ℝ} (hr : 0 ≤ r) (u : Space n) (hu : ‖u‖ = 1) :
    ‖u j‖ ≤ supportFunction (poly j r) u := by
  obtain ⟨ρ, hρ⟩ := isBounded_iff_forall_norm_le.mp (isCompact_poly j hr).isBounded
  refine le_csSup (support_bdd hρ u hu) ⟨EuclideanSpace.single j (u j / (‖u j‖ : ℂ)), ?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [PiLp.single_apply, if_true, norm_div, Complex.norm_real, norm_norm]
      exact div_self_le_one _
    · simp [hi, hr]
  · show (inner ℂ (EuclideanSpace.single j (u j / (‖u j‖ : ℂ))) u).re = ‖u j‖
    rw [EuclideanSpace.inner_single_left]
    by_cases h0 : u j = 0
    · simp [h0]
    · have h1 : (‖u j‖ : ℂ) ≠ 0 := by simpa using h0
      have h2 : (starRingEnd ℂ) (u j / (‖u j‖ : ℂ)) * u j = (‖u j‖ : ℂ) := by
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        field_simp
        push_cast
        ring
      rw [h2, Complex.ofReal_re]

theorem exists_coord {n : ℕ} (hn : 2 ≤ n) : ∃ j : Fin n, ∀ r : ℝ, 0 ≤ r →
    2 / (n : ℝ) ≤ meanWidth (poly j r) := by
  have := isProb hn
  have hint : ∀ g : sphere (0 : Space n) 1 → ℝ, Continuous g → Integrable g (sphereProbability n) :=
    fun g hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hc : ∀ j : Fin n, Continuous (fun u : sphere (0 : Space n) 1 => ‖(u : Space n) j‖) :=
    fun j => ((continuous_coord j).comp continuous_subtype_val).norm
  have h1 : (1 : ℝ) ≤ ∑ j : Fin n, ∫ u : sphere (0 : Space n) 1, ‖(u : Space n) j‖
      ∂sphereProbability n := by
    rw [← integral_finsetSum _ (fun j _ => hint _ (hc j))]
    have : (1 : ℝ) = ∫ _u : sphere (0 : Space n) 1, (1 : ℝ) ∂sphereProbability n := by simp
    refine this.le.trans ?_
    refine integral_mono (integrable_const _) (hint _ (continuous_finsetSum _ fun j _ => hc j)) ?_
    intro u
    have hu := mem_sphere_zero_iff_norm.mp u.2
    have hs : ∑ j, ‖(u : Space n) j‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
    show (1 : ℝ) ≤ ∑ j, ‖(u : Space n) j‖
    refine hs.symm.le.trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    have h := PiLp.norm_apply_le (u : Space n) j
    rw [hu] at h
    nlinarith [norm_nonneg ((u : Space n) j)]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset (Fin n)))
    (f := fun _ => 1 / (n : ℝ))
    (g := fun j => ∫ u : sphere (0 : Space n) 1, ‖(u : Space n) j‖ ∂sphereProbability n)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (by simpa [hn0] using h1)
  refine ⟨j, fun r hr => ?_⟩
  have hcs := continuous_support (isCompact_poly j hr)
  have h2 : ∫ u : sphere (0 : Space n) 1, 2 * ‖(u : Space n) j‖ ∂sphereProbability n ≤
      meanWidth (poly j r) := by
    refine integral_mono (hint _ (continuous_const.mul (hc j)))
      (hint _ ((hcs.comp continuous_subtype_val).add
        (hcs.comp continuous_subtype_val.neg))) ?_
    intro u
    have hu := mem_sphere_zero_iff_norm.mp u.2
    have a := coord_le_support j hr u hu
    have b := coord_le_support j hr (-(u : Space n)) (by rwa [norm_neg])
    rw [PiLp.neg_apply, norm_neg] at b
    show 2 * ‖(u : Space n) j‖ ≤ supportFunction (poly j r) (u : Space n) +
      supportFunction (poly j r) (-(u : Space n))
    linarith
  rw [integral_const_mul] at h2
  have : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
  rw [this]
  linarith

/-! ### The counterexamples -/

theorem symplecticMeanWidth_le {n : ℕ} {K : Set (Space n)} (hK : IsCompact K)
    {f : Space n → Space n} (hf : IsSymplectomorphism f) :
    symplecticMeanWidth K ≤ meanWidth (f '' K) := by
  refine ciInf_le (f := fun f : {f : Space n → Space n // IsSymplectomorphism f} =>
    meanWidth (f.1 '' K)) ⟨0, ?_⟩ ⟨f, hf⟩
  rintro _ ⟨g, rfl⟩
  exact meanWidth_nonneg (hK.image g.2.1.continuous)

theorem key {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Space n), IsConvexBody K ∧ IsToric K ∧ symplecticMeanWidth K < ε * meanWidth K := by
  obtain ⟨j, hj⟩ := exists_coord hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨k, hk⟩ := exists_ne j
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨f, hf, hfb⟩ := exists_compress (e := min 1 (ε / (6 * n))) hk.symm
    (lt_min one_pos (by positivity)) (min_le_left _ _)
  obtain ⟨r, hr, hfr⟩ := exists_thickening j hf.1.continuous hfb
  have hcomp := isCompact_poly j hr.le
  refine ⟨poly j r, ⟨hcomp, convex_poly j r, interior_poly j hr⟩, toric_poly j r, ?_⟩
  have h1 := symplecticMeanWidth_le hcomp hf
  have h2 : meanWidth (f '' poly j r) ≤ 2 * (5 * min 1 (ε / (6 * n))) := by
    refine meanWidth_le hn (((interior_poly j hr).mono interior_subset).image f) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hfr v hv).le
  have h3 : min 1 (ε / (6 * n)) ≤ ε / (6 * n) := min_le_right _ _
  have h4 : ε * (2 / n) ≤ ε * meanWidth (poly j r) := by
    have := hj r hr.le
    gcongr
  have h5 : 10 * (ε / (6 * n)) < ε * (2 / n) := by
    have e1 : 10 * (ε / (6 * n)) = (5 / 3) * (ε / n) := by field_simp; norm_num
    have e2 : ε * (2 / n) = 2 * (ε / n) := by ring
    have : 0 < ε / n := by positivity
    rw [e1, e2]
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_07220_c2.main := by
  intro n hn
  refine ⟨fun h => ?_, fun ε hε => key hn hε⟩
  obtain ⟨K, hK, hT, hlt⟩ := key hn one_pos
  have hs : IsToric ((fun z => (LinearIsometryEquiv.refl ℂ (Space n)) z + 0) '' K) := by
    have : (fun z : Space n => (LinearIsometryEquiv.refl ℂ (Space n)) z + 0) = id := by
      funext z; simp
    rwa [this, image_id]
  have := (h K hK).mpr ⟨_, _, hs⟩
  rw [one_mul, this] at hlt
  exact lt_irrefl _ hlt
