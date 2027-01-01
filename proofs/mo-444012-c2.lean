import OMAStatements.S_mo_444012_c2
import Mathlib

/-!
Route.

Second conjunct (p = ∞): the proof of the earlier edition mo-444012 (by @lucataco, batch pull
request 172178; the version now upstream came with site receipt 186963 of @thatoneguy006), copied
unchanged into the section Parent below, with credit. It follows Giorgio Metafune's comment on
the page: x_{i0} x_{i1} psi(|x|²) log(|x|² + ε²).

First conjunct (p = 1, new). Fix i ≠ j. For 0 < ε < 1 put u_ε(x) = G(|x|²) with
G(s) = psi(s) L(s), where psi is the cut-off of the earlier proof (1 for s ≤ 1, 0 for s ≥ 2)
and L' (s) = (s + ε²)^(-n/2), so L(|x|²) is an approximate fundamental solution
(log(s + ε²) for n = 2, a power for n ≥ 3). With s = |x|²:
* D²u(x)(a, b) = 4 G2(s) ⟨x, a⟩⟨x, b⟩ + 2 G1(s) ⟨a, b⟩, where G1 = G' and G2 = G'';
* Δu = 4 s G2 + 2 n G1 = psi(s) 2 n ε² (s + ε²)^(-n/2 - 1) + (terms living on 1 ≤ s ≤ 2).
The radial integration formula of Mathlib (integral_fun_norm_addHaar) and the exact
antiderivative r^n (r² + ε²)^(-n/2) of r^(n-1) n ε² (r² + ε²)^(-n/2 - 1) bound ‖Δu_ε‖₁ by a
constant K independent of ε. On the other side, |x| < 1 gives G1 = (s + ε²)^(-n/2), and the
radial formula with integral_inv_of_pos gives ∫ 2|G1(|x|²)| ≥ n V c log(1/ε).
To compare with the single entry ∂ᵢ∂ⱼ: the rotation by 45 degrees in the (i, j) plane (a linear
isometry, so measure preserving) turns ∂ᵢ∂ⱼ u into (∂ᵢ∂ᵢ u - ∂ⱼ∂ⱼ u)/2, and
a² + b² ≤ |a² - b²| + 2|ab| then bounds ∫ 4|G2| xᵢ² by 2‖∂ᵢ∂ⱼ u‖₁; coordinate swaps move this
to every xₖ², so ∫ 4 s |G2| ≤ 2 n ‖∂ᵢ∂ⱼ u‖₁, and 2 n |G1| ≤ |Δu| + 4 s |G2| pointwise.
An estimate ‖∂ᵢ∂ⱼ u‖₁ ≤ C ‖Δu‖₁ would then give n · n V c log(1/ε) ≤ K + 2 n C K for all ε,
which fails for ε = exp(-T) with T large.
-/

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

namespace OMA.P_mo_444012_c2

/-! The earlier edition's proof, copied with credit (see the Route above). -/
namespace Parent

noncomputable def psi (R : ℝ) : ℝ := Real.smoothTransition (2 - R)

lemma psi_contDiff : ContDiff ℝ ∞ psi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma psi_eq_one {R : ℝ} (h : R ≤ 1) : psi R = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma psi_eq_zero {R : ℝ} (h : 2 ≤ R) : psi R = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma psi_abs_le (R : ℝ) : |psi R| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (2 - R)
  have h1 := Real.smoothTransition.le_one (2 - R)
  rw [abs_le]
  unfold psi
  constructor <;> linarith

lemma deriv_psi_eq_zero {R : ℝ} (h : R < 1 ∨ 2 < R) : deriv psi R = 0 := by
  rcases h with h | h
  · have : psi =ᶠ[nhds R] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx using psi_eq_one (le_of_lt hx)
    rw [this.deriv_eq]; simp
  · have : psi =ᶠ[nhds R] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with x hx using psi_eq_zero (le_of_lt hx)
    rw [this.deriv_eq]; simp

lemma deriv2_psi_eq_zero {R : ℝ} (h : R < 1 ∨ 2 < R) : deriv (deriv psi) R = 0 := by
  rcases h with h | h
  · have : deriv psi =ᶠ[nhds R] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx using deriv_psi_eq_zero (Or.inl hx)
    rw [this.deriv_eq]; simp
  · have : deriv psi =ᶠ[nhds R] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with x hx using deriv_psi_eq_zero (Or.inr hx)
    rw [this.deriv_eq]; simp

lemma deriv_psi_contDiff : ContDiff ℝ ∞ (deriv psi) := by
  have := psi_contDiff
  rw [contDiff_infty_iff_deriv] at this
  exact this.2

lemma exists_bound_of_vanish (f : ℝ → ℝ) (hf : Continuous f) (hz : ∀ R, R < 1 ∨ 2 < R → f R = 0) :
    ∃ M, 0 ≤ M ∧ ∀ R, |f R| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun R => ?_⟩
  by_cases h : R < 1 ∨ 2 < R
  · rw [hz R h]; simp
  · push Not at h
    exact (hM R ⟨h.1, h.2⟩).trans (le_max_left _ _)

lemma bound1 : ∃ M, 0 ≤ M ∧ ∀ R, |deriv psi R| ≤ M :=
  exists_bound_of_vanish _ (psi_contDiff.continuous_deriv (by simp)) fun _ h => deriv_psi_eq_zero h

lemma bound2 : ∃ M, 0 ≤ M ∧ ∀ R, |deriv (deriv psi) R| ≤ M :=
  exists_bound_of_vanish _ (deriv_psi_contDiff.continuous_deriv (by simp))
    fun _ h => deriv2_psi_eq_zero h

lemma hasDerivAt_psi (R : ℝ) : HasDerivAt psi (deriv psi R) R :=
  (psi_contDiff.differentiable (by simp) R).hasDerivAt

lemma hasDerivAt_dpsi (R : ℝ) : HasDerivAt (deriv psi) (deriv (deriv psi) R) R :=
  (deriv_psi_contDiff.differentiable (by simp) R).hasDerivAt

noncomputable def G (ε R : ℝ) : ℝ := psi R * Real.log (R + ε ^ 2)

noncomputable def G1 (ε R : ℝ) : ℝ := deriv psi R * Real.log (R + ε ^ 2) + psi R / (R + ε ^ 2)

noncomputable def G2 (ε R : ℝ) : ℝ :=
  deriv (deriv psi) R * Real.log (R + ε ^ 2) + 2 * (deriv psi R / (R + ε ^ 2))
    - psi R / (R + ε ^ 2) ^ 2

lemma hasDerivAt_G (ε R : ℝ) (h : 0 < R + ε ^ 2) : HasDerivAt (G ε) (G1 ε R) R := by
  have h1 : HasDerivAt (fun x => x + ε ^ 2) 1 R := (hasDerivAt_id R).add_const _
  have h2 := (hasDerivAt_psi R).mul (h1.log h.ne')
  have e : G1 ε R = deriv psi R * Real.log (R + ε ^ 2) + psi R * (1 / (R + ε ^ 2)) := by
    rw [G1]; field_simp
  rw [e]
  exact h2

lemma hasDerivAt_G1 (ε R : ℝ) (h : 0 < R + ε ^ 2) : HasDerivAt (G1 ε) (G2 ε R) R := by
  have h1 : HasDerivAt (fun x => x + ε ^ 2) 1 R := (hasDerivAt_id R).add_const _
  have h2 := ((hasDerivAt_dpsi R).mul (h1.log h.ne')).add ((hasDerivAt_psi R).div h1 h.ne')
  have e : G2 ε R = deriv (deriv psi) R * Real.log (R + ε ^ 2) + deriv psi R * (1 / (R + ε ^ 2))
      + (deriv psi R * (R + ε ^ 2) - psi R * 1) / (R + ε ^ 2) ^ 2 := by
    rw [G2]; field_simp; ring
  rw [e]
  exact h2


section U

variable {n : ℕ} (i0 i1 : Fin n)

noncomputable def U (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := x i0 * x i1 * G ε (‖x‖ ^ 2)

noncomputable def F (ε : ℝ) (y b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (b i0 * y i1 + y i0 * b i1) * G ε (‖y‖ ^ 2) + y i0 * y i1 * (G1 ε (‖y‖ ^ 2) * (2 * inner ℝ y b))

noncomputable def S (ε : ℝ) (y a b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (b i0 * a i1 + a i0 * b i1) * G ε (‖y‖ ^ 2)
  + (b i0 * y i1 + y i0 * b i1) * (G1 ε (‖y‖ ^ 2) * (2 * inner ℝ y a))
  + (a i0 * y i1 + y i0 * a i1) * (G1 ε (‖y‖ ^ 2) * (2 * inner ℝ y b))
  + y i0 * y i1 * (G2 ε (‖y‖ ^ 2) * (2 * inner ℝ y a) * (2 * inner ℝ y b)
      + G1 ε (‖y‖ ^ 2) * (2 * inner ℝ a b))

lemma U_contDiff {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ ∞ (U i0 i1 ε) := by
  have hlog : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => Real.log (‖x‖ ^ 2 + ε ^ 2)) := by
    apply ContDiff.log (contDiff_norm_sq ℝ |>.add contDiff_const)
    intro x; positivity
  have hpsi : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => psi (‖x‖ ^ 2)) :=
    psi_contDiff.comp (contDiff_norm_sq ℝ)
  have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => x i0) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => x i1) := by fun_prop
  exact (h0.mul h1).mul (hpsi.mul hlog)

lemma U_hasCompactSupport (ε : ℝ) : HasCompactSupport (U i0 i1 ε) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have : 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  simp [U, G, psi_eq_zero this]

lemma hasDerivAt_normsq (y b : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => ‖y + t • b‖ ^ 2) (2 * inner ℝ y b) 0 := by
  have := ((hasDerivAt_id (0:ℝ)).smul_const b).const_add y
  have h2 := this.norm_sq
  simpa using h2

lemma affine_line (x v : ℝ) : HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add x

lemma line1 {ε : ℝ} (hε : ε ≠ 0) (y b : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => U i0 i1 ε (y + t • b)) (F i0 i1 ε y b) 0 := by
  have hpos : 0 < ‖y + (0:ℝ) • b‖ ^ 2 + ε ^ 2 := by positivity
  have hG := (hasDerivAt_G ε _ hpos).comp (0:ℝ) (hasDerivAt_normsq y b)
  have h := ((affine_line (y i0) (b i0)).mul (affine_line (y i1) (b i1))).mul hG
  have e : (fun t : ℝ => U i0 i1 ε (y + t • b)) =
      fun t => (y i0 + t * b i0) * (y i1 + t * b i1) * (G ε ∘ fun t => ‖y + t • b‖ ^ 2) t := by
    funext t; simp [U]
  rw [e]
  refine h.congr_deriv ?_
  simp [F]

lemma fderiv_U {ε : ℝ} (hε : ε ≠ 0) (y b : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (U i0 i1 ε) y b = F i0 i1 ε y b := by
  rw [← ((U_contDiff i0 i1 hε).differentiable (by simp) y).lineDeriv_eq_fderiv]
  exact (line1 i0 i1 hε y b).deriv

lemma line2 {ε : ℝ} (hε : ε ≠ 0) (y a b : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => F i0 i1 ε (y + t • a) b) (S i0 i1 ε y a b) 0 := by
  have hpos : 0 < ‖y + (0:ℝ) • a‖ ^ 2 + ε ^ 2 := by positivity
  have hG := (hasDerivAt_G ε _ hpos).comp (0:ℝ) (hasDerivAt_normsq y a)
  have hG1 := (hasDerivAt_G1 ε _ hpos).comp (0:ℝ) (hasDerivAt_normsq y a)
  have hc0 := affine_line (y i0) (a i0)
  have hc1 := affine_line (y i1) (a i1)
  have hin := (affine_line (inner ℝ y b) (inner ℝ a b)).const_mul 2
  have hA := ((hc0.const_mul (b i1)).add (hc1.const_mul (b i0))).mul hG
  have hB := (hc0.mul hc1).mul (hG1.mul hin)
  have h := hA.add hB
  have e : (fun t : ℝ => F i0 i1 ε (y + t • a) b) =
      fun t => ((b i1 * (y i0 + t * a i0)) + (b i0 * (y i1 + t * a i1))) *
          (G ε ∘ fun t => ‖y + t • a‖ ^ 2) t
        + (y i0 + t * a i0) * (y i1 + t * a i1) *
          ((G1 ε ∘ fun t => ‖y + t • a‖ ^ 2) t * (2 * (inner ℝ y b + t * inner ℝ a b))) := by
    funext t
    simp only [F, Function.comp_apply, inner_add_left, real_inner_smul_left, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine h.congr_deriv ?_
  simp [S]
  ring

lemma iter2_U {ε : ℝ} (hε : ε ≠ 0) (y a b : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 (U i0 i1 ε) y ![a, b] = S i0 i1 ε y a b := by
  have hU := U_contDiff i0 i1 hε
  have hd : Differentiable ℝ (fderiv ℝ (U i0 i1 ε)) :=
    (hU.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero
  rw [iteratedFDeriv_two_apply]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : fderiv ℝ (fun z => fderiv ℝ (U i0 i1 ε) z b) y a = fderiv ℝ (fderiv ℝ (U i0 i1 ε)) y a b := by
    rw [fderiv_clm_apply (hd y) (differentiableAt_const b)]
    simp
  rw [← h1]
  have h2 : (fun z => fderiv ℝ (U i0 i1 ε) z b) = fun z => F i0 i1 ε z b := by
    funext z; exact fderiv_U i0 i1 hε z b
  have hdF : DifferentiableAt ℝ (fun z => F i0 i1 ε z b) y := by
    rw [← h2]
    exact (hd y).clm_apply (differentiableAt_const b)
  rw [h2, ← hdF.lineDeriv_eq_fderiv]
  exact (line2 i0 i1 hε y a b).deriv

lemma single_apply' (i j : Fin n) :
    (EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin n)) j = if j = i then 1 else 0 := by
  simp [PiLp.single_apply]

lemma S_single {ε : ℝ} (h01 : i0 ≠ i1) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    S i0 i1 ε y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      4 * G1 ε (‖y‖ ^ 2) * ((if i0 = i then 1 else 0) * (y i1 * y i))
      + 4 * G1 ε (‖y‖ ^ 2) * ((if i1 = i then 1 else 0) * (y i0 * y i))
      + y i0 * y i1 * (4 * G2 ε (‖y‖ ^ 2) * (y i) ^ 2 + 2 * G1 ε (‖y‖ ^ 2)) := by
  simp only [S, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]
  have : (EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin n)) i = 1 := by simp
  rw [this]
  simp only [single_apply']
  by_cases h : i0 = i
  · subst i; simp [Ne.symm h01] <;> ring
  · by_cases h' : i1 = i <;> simp [h, h'] <;> ring <;> simp

lemma laplacian_U {ε : ℝ} (hε : ε ≠ 0) (h01 : i0 ≠ i1) (y : EuclideanSpace ℝ (Fin n)) :
    Δ (U i0 i1 ε) y = y i0 * y i1 * ((2 * n + 8) * G1 ε (‖y‖ ^ 2) + 4 * ‖y‖ ^ 2 * G2 ε (‖y‖ ^ 2)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (U i0 i1 ε) (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  simp only [iter2_U i0 i1 hε, S_single i0 i1 h01]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma mixed_U {ε : ℝ} (hε : ε ≠ 0) (h01 : i0 ≠ i1) :
    iteratedFDeriv ℝ 2 (U i0 i1 ε) 0 ![EuclideanSpace.single i0 1, EuclideanSpace.single i1 1] =
      Real.log (ε ^ 2) := by
  rw [iter2_U i0 i1 hε]
  simp [S, h01, Ne.symm h01, G, psi_eq_one (show (0:ℝ) ≤ 1 by norm_num)]

end U

lemma log_bound {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 3) : |Real.log s| ≤ 2 := by
  have h0 : 0 ≤ Real.log s := Real.log_nonneg h1
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
  rw [abs_of_nonneg h0]; linarith

-- Both derivatives have the same three radial regimes.
lemma radial_bounds {M1 M2 : ℝ} (hM1 : ∀ R, |deriv psi R| ≤ M1) (hM2 : ∀ R, |deriv (deriv psi) R| ≤ M2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {R : ℝ} (hR : 0 ≤ R) :
    R * |G1 ε R| ≤ 4 * M1 + 2 ∧ R ^ 2 * |G2 ε R| ≤ 8 * M2 + 8 * M1 + 4 := by
  have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  have hs : 0 < R + ε ^ 2 := by positivity
  rcases lt_or_ge R 1 with h | h
  · rw [G1, G2, deriv_psi_eq_zero (Or.inl h), deriv2_psi_eq_zero (Or.inl h), psi_eq_one h.le]
    simp only [zero_mul, zero_add, zero_div, mul_zero, zero_sub, abs_neg]
    constructor
    · rw [abs_of_pos (by positivity), mul_one_div]
      have : R / (R + ε ^ 2) ≤ 1 := (div_le_one hs).2 (by nlinarith)
      linarith
    · rw [abs_of_pos (by positivity), mul_one_div]
      have : R ^ 2 / (R + ε ^ 2) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
      linarith
  rcases lt_or_ge 2 R with h' | h'
  · rw [G1, G2, deriv_psi_eq_zero (Or.inr h'), deriv2_psi_eq_zero (Or.inr h'), psi_eq_zero h'.le]
    constructor <;> simp <;> linarith
  have hs1 : 1 ≤ R + ε ^ 2 := by nlinarith
  have hl := log_bound hs1 (by nlinarith)
  have div_bound {x d M : ℝ} (hx : |x| ≤ M) (hd : 1 ≤ d) : |x / d| ≤ M := by
    have hd' := zero_lt_one.trans_le hd
    rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']
    exact hx.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hx) hd)
  have hp := psi_abs_le R
  constructor
  · have hG : |G1 ε R| ≤ M1 * 2 + 1 := by
      rw [G1]
      refine (abs_add_le _ _).trans (add_le_add ?_ (div_bound hp hs1))
      rw [abs_mul]
      exact mul_le_mul (hM1 R) hl (abs_nonneg _) hM10
    exact (mul_le_mul h' hG (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · have hG : |G2 ε R| ≤ M2 * 2 + 2 * M1 + 1 := by
      rw [G2]
      have hs2 : 1 ≤ (R + ε ^ 2) ^ 2 := by nlinarith
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) (div_bound hp hs2))
      rw [abs_mul, abs_mul, abs_two]
      exact add_le_add (mul_le_mul (hM2 R) hl (abs_nonneg _) hM20)
        (mul_le_mul_of_nonneg_left (div_bound (hM1 R) hs1) (by positivity))
    have hR2 : R ^ 2 ≤ 4 := by nlinarith
    exact (mul_le_mul hR2 hG (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma coord_bound {n : ℕ} {i0 i1 : Fin n} (h01 : i0 ≠ i1) (y : EuclideanSpace ℝ (Fin n)) :
    |y i0 * y i1| ≤ ‖y‖ ^ 2 / 2 := by
  have hsum : y i0 ^ 2 + y i1 ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_pair (f := fun i => y i ^ 2) h01]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  rw [abs_mul]
  nlinarith [sq_abs (y i0), sq_abs (y i1), sq_nonneg (|y i0| - |y i1|)]

lemma eLpNorm_top_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ) (h : ∀ x, |f x| ≤ K) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal K := by
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs]; exact h x))

lemma le_eLpNorm_top {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (x0 : EuclideanSpace ℝ (Fin n)) : ENNReal.ofReal |f x0| ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top, eLpNormEssSup]
  by_contra hlt
  push Not at hlt
  set c := essSup (fun x => ‖f x‖ₑ) volume
  have hO : IsOpen {x | c < ‖f x‖ₑ} := isOpen_lt continuous_const hf.enorm
  have hx0 : x0 ∈ {x | c < ‖f x‖ₑ} := by
    simp only [Set.mem_ofPred_eq, Real.enorm_eq_ofReal_abs]; exact hlt
  have hpos := hO.measure_pos volume ⟨x0, hx0⟩
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ‖f x‖ₑ ≤ c := ae_le_essSup
  rw [ae_iff] at hae
  simp only [not_le] at hae
  exact hpos.ne' hae

lemma laplacian_U_bound {n : ℕ} {i0 i1 : Fin n} (h01 : i0 ≠ i1) {M1 M2 : ℝ}
    (hM1 : ∀ R, |deriv psi R| ≤ M1) (hM2 : ∀ R, |deriv (deriv psi) R| ≤ M2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (y : EuclideanSpace ℝ (Fin n)) :
    |Δ (U i0 i1 ε) y| ≤ (n + 4) * (4 * M1 + 2) + 2 * (8 * M2 + 8 * M1 + 4) := by
  rw [laplacian_U i0 i1 hε0.ne' h01]
  set R := ‖y‖ ^ 2 with hRdef
  have hR : 0 ≤ R := by positivity
  obtain ⟨h1, h2⟩ := radial_bounds hM1 hM2 hε0 hε1 hR
  have hc := coord_bound h01 y
  rw [← hRdef] at hc
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_mul]
  have hA : |(2 * n + 8) * G1 ε R + 4 * R * G2 ε R| ≤ (2 * n + 8) * |G1 ε R| + 4 * R * |G2 ε R| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * n + 8),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 4), abs_of_nonneg hR]
  calc |y i0 * y i1| * |(2 * n + 8) * G1 ε R + 4 * R * G2 ε R|
      ≤ (R / 2) * ((2 * n + 8) * |G1 ε R| + 4 * R * |G2 ε R|) := by
        apply mul_le_mul hc hA (abs_nonneg _) (by positivity)
    _ = (n + 4) * (R * |G1 ε R|) + 2 * (R ^ 2 * |G2 ε R|) := by ring
    _ ≤ (n + 4) * (4 * M1 + 2) + 2 * (8 * M2 + 8 * M1 + 4) := by gcongr

theorem parent_claim : ∀ n : ℕ, 2 ≤ n →
    ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ i j : Fin n,
        eLpNorm (fun x => iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ⊤ volume ≤
          ENNReal.ofReal C * eLpNorm (Δ u) ⊤ volume := by
  rintro n hn ⟨C, hC⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨M1, hM10, hM1⟩ := bound1
  obtain ⟨M2, hM20, hM2⟩ := bound2
  set K : ℝ := (n + 4) * (4 * M1 + 2) + 2 * (8 * M2 + 8 * M1 + 4) with hK
  have hK0 : 0 ≤ K := by positivity
  set T : ℝ := max C 0 * K + 1 with hT
  have hT1 : 1 ≤ T := by
    have : 0 ≤ max C 0 * K := mul_nonneg (le_max_right _ _) hK0
    linarith
  set ε : ℝ := Real.exp (-T) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hlog : Real.log (ε ^ 2) = -(2 * T) := by
    rw [Real.log_pow, hεdef, Real.log_exp]; push_cast; ring
  have hU := U_contDiff i0 i1 hε0.ne'
  have hspec := hC (U i0 i1 ε) hU (U_hasCompactSupport i0 i1 ε) i0 i1
  have hcont : Continuous (fun x => iteratedFDeriv ℝ 2 (U i0 i1 ε) x
      ![EuclideanSpace.single i0 1, EuclideanSpace.single i1 1]) :=
    (continuous_eval_const _).comp
      (hU.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.2 le_top))
  have hlow := le_eLpNorm_top _ hcont 0
  rw [mixed_U i0 i1 hε0.ne' h01, hlog, abs_neg, abs_of_pos (by linarith)] at hlow
  have hup := eLpNorm_top_le (Δ (U i0 i1 ε)) K
    (fun y => laplacian_U_bound h01 hM1 hM2 hε0 hε1 y)
  have hchain : ENNReal.ofReal (2 * T) ≤ ENNReal.ofReal (max C 0 * K) := by
    calc ENNReal.ofReal (2 * T) ≤ ENNReal.ofReal C * eLpNorm (Δ (U i0 i1 ε)) ⊤ volume :=
          hlow.trans hspec
      _ ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal K := by
          gcongr
          exact le_max_left _ _
      _ = ENNReal.ofReal (max C 0 * K) := (ENNReal.ofReal_mul (le_max_right _ _)).symm
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hK0)] at hchain
  linarith

end Parent

namespace One

open Parent (psi psi_contDiff psi_eq_one psi_eq_zero deriv_psi_eq_zero deriv2_psi_eq_zero
  deriv_psi_contDiff bound1 bound2 hasDerivAt_psi hasDerivAt_dpsi)

variable (n : ℕ)

noncomputable def L (ε s : ℝ) : ℝ :=
  if n = 2 then Real.log (s + ε ^ 2) else (s + ε ^ 2) ^ (1 - (n : ℝ) / 2) / (1 - (n : ℝ) / 2)

noncomputable def P (ε s : ℝ) : ℝ := (s + ε ^ 2) ^ (-((n : ℝ) / 2))

noncomputable def Q (ε s : ℝ) : ℝ := -((n : ℝ) / 2) * (s + ε ^ 2) ^ (-((n : ℝ) / 2) - 1)

lemma hasDerivAt_L {ε s : ℝ} (h : 0 < s + ε ^ 2) : HasDerivAt (L n ε) (P n ε s) s := by
  have h1 : HasDerivAt (fun x => x + ε ^ 2) 1 s := (hasDerivAt_id s).add_const _
  by_cases hn : n = 2
  · have e : L n ε = fun x => Real.log (x + ε ^ 2) := by funext x; simp [L, hn]
    rw [e]
    have := h1.log h.ne'
    convert this using 1
    simp [P, hn, Real.rpow_neg_one]
  · have e : L n ε = fun x => (x + ε ^ 2) ^ (1 - (n : ℝ) / 2) / (1 - (n : ℝ) / 2) := by
      funext x; simp [L, hn]
    have hγ : (1 - (n : ℝ) / 2) ≠ 0 := by
      intro h0; apply hn
      have : (n : ℝ) = 2 := by linarith
      exact_mod_cast this
    rw [e]
    have := ((Real.hasDerivAt_rpow_const (p := 1 - (n : ℝ) / 2) (Or.inl h.ne')).comp s h1).div_const
      (1 - (n : ℝ) / 2)
    refine this.congr_deriv ?_
    rw [show (1 - (n : ℝ) / 2 - 1) = -((n : ℝ) / 2) by ring]
    simp only [P, mul_one]
    field_simp
    have h2 : (2 - (n : ℝ)) ≠ 0 := by intro h0; apply hγ; linarith
    exact div_self h2

lemma hasDerivAt_P {ε s : ℝ} (h : 0 < s + ε ^ 2) : HasDerivAt (P n ε) (Q n ε s) s := by
  have h1 : HasDerivAt (fun x => x + ε ^ 2) 1 s := (hasDerivAt_id s).add_const _
  have := (Real.hasDerivAt_rpow_const (p := -((n : ℝ) / 2)) (Or.inl h.ne')).comp s h1
  refine this.congr_deriv ?_
  simp [Q]

lemma contDiffAt_L {ε s : ℝ} (h : 0 < s + ε ^ 2) : ContDiffAt ℝ ∞ (L n ε) s := by
  have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => x + ε ^ 2) s := contDiffAt_id.add contDiffAt_const
  by_cases hn : n = 2
  · have e : L n ε = fun x => Real.log (x + ε ^ 2) := by funext x; simp [L, hn]
    rw [e]
    exact (Real.contDiffAt_log.2 h.ne').comp s h1
  · have e : L n ε = fun x => (x + ε ^ 2) ^ (1 - (n : ℝ) / 2) / (1 - (n : ℝ) / 2) := by
      funext x; simp [L, hn]
    rw [e]
    exact ((Real.contDiffAt_rpow_const_of_ne h.ne').comp s h1).div_const _

noncomputable def G (ε s : ℝ) : ℝ := psi s * L n ε s

noncomputable def G1 (ε s : ℝ) : ℝ := deriv psi s * L n ε s + psi s * P n ε s

noncomputable def G2 (ε s : ℝ) : ℝ :=
  deriv (deriv psi) s * L n ε s + 2 * (deriv psi s * P n ε s) + psi s * Q n ε s

lemma hasDerivAt_G {ε s : ℝ} (h : 0 < s + ε ^ 2) : HasDerivAt (G n ε) (G1 n ε s) s :=
  (hasDerivAt_psi s).mul (hasDerivAt_L n h)

lemma hasDerivAt_G1 {ε s : ℝ} (h : 0 < s + ε ^ 2) : HasDerivAt (G1 n ε) (G2 n ε s) s := by
  have := ((hasDerivAt_dpsi s).mul (hasDerivAt_L n h)).add
    ((hasDerivAt_psi s).mul (hasDerivAt_P n h))
  refine this.congr_deriv ?_
  simp only [G2]; ring

lemma contDiffAt_G {ε s : ℝ} (h : 0 < s + ε ^ 2) : ContDiffAt ℝ ∞ (G n ε) s :=
  psi_contDiff.contDiffAt.mul (contDiffAt_L n h)

noncomputable def u (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := G n ε (‖x‖ ^ 2)

noncomputable def F (ε : ℝ) (y b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  G1 n ε (‖y‖ ^ 2) * (2 * inner ℝ y b)

noncomputable def S (ε : ℝ) (y a b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  G2 n ε (‖y‖ ^ 2) * (2 * inner ℝ y a) * (2 * inner ℝ y b) + G1 n ε (‖y‖ ^ 2) * (2 * inner ℝ a b)

lemma u_contDiff {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ ∞ (u n ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hp : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  exact (contDiffAt_G n hp).comp x (contDiff_norm_sq ℝ).contDiffAt

lemma u_hasCompactSupport (ε : ℝ) : HasCompactSupport (u n ε) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have : 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  simp [u, G, psi_eq_zero this]

lemma hasDerivAt_normsq (y b : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => ‖y + t • b‖ ^ 2) (2 * inner ℝ y b) 0 := by
  have := ((hasDerivAt_id (0:ℝ)).smul_const b).const_add y
  have h2 := this.norm_sq
  simpa using h2

lemma line1 {ε : ℝ} (hε : ε ≠ 0) (y b : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => u n ε (y + t • b)) (F n ε y b) 0 := by
  have hpos : 0 < ‖y + (0:ℝ) • b‖ ^ 2 + ε ^ 2 := by positivity
  have hG := (hasDerivAt_G n hpos).comp (0:ℝ) (hasDerivAt_normsq n y b)
  have e : (fun t : ℝ => u n ε (y + t • b)) = (G n ε ∘ fun t => ‖y + t • b‖ ^ 2) := by
    funext t; simp [u]
  rw [e]
  refine hG.congr_deriv ?_
  simp [F]

lemma fderiv_u {ε : ℝ} (hε : ε ≠ 0) (y b : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (u n ε) y b = F n ε y b := by
  rw [← ((u_contDiff n hε).differentiable (by simp) y).lineDeriv_eq_fderiv]
  exact (line1 n hε y b).deriv

lemma line2 {ε : ℝ} (hε : ε ≠ 0) (y a b : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => F n ε (y + t • a) b) (S n ε y a b) 0 := by
  have hpos : 0 < ‖y + (0:ℝ) • a‖ ^ 2 + ε ^ 2 := by positivity
  have hG1 := (hasDerivAt_G1 n hpos).comp (0:ℝ) (hasDerivAt_normsq n y a)
  have hin : HasDerivAt (fun t : ℝ => 2 * (inner ℝ y b + t * inner ℝ a b)) (2 * inner ℝ a b) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ a b)).const_add (inner ℝ y b)).const_mul 2
  have h := hG1.mul hin
  have e : (fun t : ℝ => F n ε (y + t • a) b) =
      fun t => (G1 n ε ∘ fun t => ‖y + t • a‖ ^ 2) t * (2 * (inner ℝ y b + t * inner ℝ a b)) := by
    funext t
    simp only [F, Function.comp_apply, inner_add_left, real_inner_smul_left]
  rw [e]
  refine h.congr_deriv ?_
  simp [S]

lemma iter2_u {ε : ℝ} (hε : ε ≠ 0) (y a b : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 (u n ε) y ![a, b] = S n ε y a b := by
  have hU := u_contDiff n hε
  have hd : Differentiable ℝ (fderiv ℝ (u n ε)) :=
    (hU.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero
  rw [iteratedFDeriv_two_apply]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : fderiv ℝ (fun z => fderiv ℝ (u n ε) z b) y a = fderiv ℝ (fderiv ℝ (u n ε)) y a b := by
    rw [fderiv_clm_apply (hd y) (differentiableAt_const b)]
    simp
  rw [← h1]
  have h2 : (fun z => fderiv ℝ (u n ε) z b) = fun z => F n ε z b := by
    funext z; exact fderiv_u n hε z b
  have hdF : DifferentiableAt ℝ (fun z => F n ε z b) y := by
    rw [← h2]
    exact (hd y).clm_apply (differentiableAt_const b)
  rw [h2, ← hdF.lineDeriv_eq_fderiv]
  exact (line2 n hε y a b).deriv

lemma hess_u {ε : ℝ} (hε : ε ≠ 0) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    iteratedFDeriv ℝ 2 (u n ε) y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      4 * G2 n ε (‖y‖ ^ 2) * (y i * y j) + 2 * G1 n ε (‖y‖ ^ 2) * (if i = j then 1 else 0) := by
  rw [iter2_u n hε]
  simp only [S, EuclideanSpace.inner_single_right]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h, Ne.symm h]; ring

lemma laplacian_u {ε : ℝ} (hε : ε ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    Δ (u n ε) y = 4 * ‖y‖ ^ 2 * G2 n ε (‖y‖ ^ 2) + 2 * n * G1 n ε (‖y‖ ^ 2) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (u n ε) (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  simp only [hess_u n hε, if_true]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [← sq]
  ring

lemma psi_nonneg (s : ℝ) : 0 ≤ psi s := Real.smoothTransition.nonneg _

lemma psi_le_one (s : ℝ) : psi s ≤ 1 := Real.smoothTransition.le_one _

lemma continuous_G1_sq {ε : ℝ} (hε : ε ≠ 0) : Continuous (fun r : ℝ => G1 n ε (r ^ 2)) := by
  rw [continuous_iff_continuousAt]
  intro r
  have hp : 0 < r ^ 2 + ε ^ 2 := by positivity
  exact ContinuousAt.comp (f := fun x : ℝ => x ^ 2) (hasDerivAt_G1 n hp).continuousAt
    (continuous_pow 2).continuousAt

lemma rpow_half_sq {r : ℝ} (hr : 0 < r) : (r ^ 2) ^ ((n : ℝ) / 2) = r ^ n := by
  rw [← Real.rpow_two, ← Real.rpow_mul hr.le, show (2 : ℝ) * ((n : ℝ) / 2) = n by ring,
    Real.rpow_natCast]

/-- The lower bound on the radial profile of `2 |G1|`. -/
lemma lower_1d {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn : 1 ≤ n) :
    2 * (2 : ℝ) ^ (-((n : ℝ) / 2)) * Real.log (1 / ε) ≤
      ∫ r in Set.Ioo ε 1, r ^ (n - 1) * (2 * |G1 n ε (r ^ 2)|) := by
  set c : ℝ := 2 * (2 : ℝ) ^ (-((n : ℝ) / 2)) with hc
  have hint : ∫ r in Set.Ioo ε 1, c * r⁻¹ = c * Real.log (1 / ε) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hε1.le, integral_inv_of_pos hε0 one_pos]
  rw [← hint]
  have hcont1 : ContinuousOn (fun r : ℝ => c * r⁻¹) (Set.Icc ε 1) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun x hx => (hε0.trans_le hx.1).ne')
  have hcont2 : Continuous (fun r : ℝ => r ^ (n - 1) * (2 * |G1 n ε (r ^ 2)|)) := by
    have := continuous_G1_sq n hε0.ne'
    fun_prop
  apply setIntegral_mono_on
  · exact (hcont1.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · exact hcont2.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  intro r hr
  have hr0 : 0 < r := hε0.trans hr.1
  have hr1 : r ^ 2 < 1 := by nlinarith [hr.2]
  have hG : G1 n ε (r ^ 2) = P n ε (r ^ 2) := by
    simp [G1, deriv_psi_eq_zero (Or.inl hr1), psi_eq_one hr1.le]
  have hP : 0 < P n ε (r ^ 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [hG, abs_of_pos hP]
  have h1 : (2 * r ^ 2) ^ (-((n : ℝ) / 2)) ≤ P n ε (r ^ 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hr.1]) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  have h2 : (2 * r ^ 2) ^ (-((n : ℝ) / 2)) = (2 : ℝ) ^ (-((n : ℝ) / 2)) * (r ^ n)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (x := r ^ 2) (by positivity),
      rpow_half_sq n hr0]
  have h3 : r ^ n = r ^ (n - 1) * r := by
    rw [← pow_succ]; congr 1; omega
  have hpos : 0 < r ^ (n - 1) := by positivity
  calc c * r⁻¹ = r ^ (n - 1) * (2 * ((2 : ℝ) ^ (-((n : ℝ) / 2)) * (r ^ n)⁻¹)) := by
        rw [hc, h3]; field_simp
    _ ≤ r ^ (n - 1) * (2 * P n ε (r ^ 2)) := by
        rw [← h2]; gcongr

/-- The upper bound for the radial profile of the leading part of the Laplacian. -/
lemma upper_1d {ε : ℝ} (hε0 : 0 < ε) (hn : 1 ≤ n) :
    ∫ r in Set.Ioi 0, r ^ (n - 1) *
        (psi (r ^ 2) * (2 * n * ε ^ 2 * (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1))) ≤ 2 * 2 ^ n := by
  set k : ℝ → ℝ := fun r => r ^ (n - 1) * (2 * n * ε ^ 2 * (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1))
    with hk
  have hkc : Continuous k := by
    have : Continuous (fun r : ℝ => (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1)) :=
      (by fun_prop : Continuous (fun r : ℝ => r ^ 2 + ε ^ 2)).rpow_const
        (fun x => Or.inl (by positivity))
    simp only [hk]
    fun_prop
  have hgc : Continuous (fun r : ℝ => r ^ (n - 1) *
      (psi (r ^ 2) * (2 * n * ε ^ 2 * (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1)))) := by
    have : Continuous (fun r : ℝ => (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1)) :=
      (by fun_prop : Continuous (fun r : ℝ => r ^ 2 + ε ^ 2)).rpow_const
        (fun x => Or.inl (by positivity))
    have hp : Continuous (fun r : ℝ => psi (r ^ 2)) := psi_contDiff.continuous.comp (by fun_prop)
    fun_prop
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 2 ⊆ Set.Ioi 0)]
  swap
  · intro r hr
    have h2 : 2 < r := by
      rcases hr with ⟨h0, h1⟩
      simp only [Set.mem_Ioc, not_and, not_le] at h1
      exact h1 h0
    have : 2 ≤ r ^ 2 := by nlinarith
    simp [psi_eq_zero this]
  have hle : ∫ r in Set.Ioc 0 2, r ^ (n - 1) *
      (psi (r ^ 2) * (2 * n * ε ^ 2 * (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1))) ≤
      ∫ r in Set.Ioc 0 2, k r := by
    apply setIntegral_mono_on
    · exact hgc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact hkc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact measurableSet_Ioc
    intro r hr
    have hr0 : 0 < r := hr.1
    have hq : 0 ≤ (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1) := Real.rpow_nonneg (by positivity) _
    have hA : 0 ≤ 2 * n * ε ^ 2 * (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1) := by positivity
    simp only [hk]
    have := psi_le_one (r ^ 2)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hA this) (pow_nonneg hr0.le _)
  refine hle.trans ?_
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  set A : ℝ → ℝ := fun r => 2 * (r ^ n * (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2))) with hA
  have hder : ∀ r ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt A (k r) r := by
    intro r _
    have hT : 0 < r ^ 2 + ε ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + ε ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (ε ^ 2)
    have h2 := (Real.hasDerivAt_rpow_const (p := -((n : ℝ) / 2)) (Or.inl hT.ne')).comp r h1
    have h3 := ((hasDerivAt_pow n r).mul h2).const_mul 2
    refine h3.congr_deriv ?_
    simp only [hk, Function.comp_apply]
    have e1 : (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2)) =
        (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1) * (r ^ 2 + ε ^ 2) := by
      rw [← Real.rpow_add_one hT.ne']; ring_nf
    have e2 : r ^ n = r ^ (n - 1) * r := by rw [← pow_succ]; congr 1; omega
    rw [e1, e2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hkc.intervalIntegrable _ _)]
  simp only [hA]
  have h0 : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  rw [h0, zero_mul, mul_zero, sub_zero]
  have hr1 : ((2 : ℝ) ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  have : (0 : ℝ) ≤ 2 ^ n := by positivity
  nlinarith

lemma key_ineq (a b c d : ℝ) :
    |2 * b| ≤ |4 * a * (c * c) + 2 * b| + |4 * a * (d * d) + 2 * b| + |4 * a * (c * d)| := by
  by_cases h : c * c + d * d = 0
  · have hcc : c * c = 0 := by nlinarith [mul_self_nonneg c, mul_self_nonneg d]
    have hc := mul_self_eq_zero.1 hcc
    subst hc
    simp only [mul_zero, zero_add, zero_mul, abs_zero, add_zero]
    have := abs_nonneg (4 * a * (d * d) + 2 * b)
    linarith
  have hnn : 0 ≤ c * c + d * d := by nlinarith [mul_self_nonneg c, mul_self_nonneg d]
  have hpos : 0 < c * c + d * d := lt_of_le_of_ne hnn (Ne.symm h)
  set X := 4 * a * (c * c) + 2 * b
  set Y := 4 * a * (d * d) + 2 * b
  set Z := 4 * a * (c * d)
  have e : 2 * b * (c * c + d * d) = d * d * X + c * c * Y - 2 * (c * d) * Z := by
    simp only [X, Y, Z]; ring
  have h1 : |2 * b| * (c * c + d * d) ≤ d * d * |X| + c * c * |Y| + 2 * |c * d| * |Z| := by
    rw [← abs_of_pos hpos, ← abs_mul, e]
    calc |d * d * X + c * c * Y - 2 * (c * d) * Z|
        ≤ |d * d * X + c * c * Y| + |2 * (c * d) * Z| := abs_sub _ _
      _ ≤ |d * d * X| + |c * c * Y| + |2 * (c * d) * Z| := by
          gcongr; exact abs_add_le _ _
      _ = d * d * |X| + c * c * |Y| + 2 * |c * d| * |Z| := by
          rw [abs_mul (d * d), abs_mul (c * c), abs_mul (2 * (c * d)), abs_mul 2, abs_two,
            abs_mul_self, abs_mul_self]
  have h2 : 2 * |c * d| ≤ c * c + d * d := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|c| - |d|), abs_mul_abs_self c, abs_mul_abs_self d]
  have hX := abs_nonneg X
  have hY := abs_nonneg Y
  have hZ := abs_nonneg Z
  have h3 : |2 * b| * (c * c + d * d) ≤ (|X| + |Y| + |Z|) * (c * c + d * d) := by
    nlinarith [mul_self_nonneg c, mul_self_nonneg d, mul_le_mul_of_nonneg_right h2 hZ]
  exact le_of_mul_le_mul_right h3 hpos

lemma hess_lower {ε : ℝ} (hε : ε ≠ 0) {i0 i1 : Fin n} (h01 : i0 ≠ i1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (2 * |G1 n ε (‖y‖ ^ 2)|) ≤
      ‖iteratedFDeriv ℝ 2 (u n ε) y ![EuclideanSpace.single i0 1, EuclideanSpace.single i0 1]‖ₑ
      + ‖iteratedFDeriv ℝ 2 (u n ε) y ![EuclideanSpace.single i1 1, EuclideanSpace.single i1 1]‖ₑ
      + ‖iteratedFDeriv ℝ 2 (u n ε) y ![EuclideanSpace.single i0 1, EuclideanSpace.single i1 1]‖ₑ := by
  rw [hess_u n hε, hess_u n hε, hess_u n hε]
  simp only [if_true, h01, if_false, mul_one, mul_zero, add_zero, Real.enorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [show 2 * |G1 n ε (‖y‖ ^ 2)| = |2 * G1 n ε (‖y‖ ^ 2)| by rw [abs_mul, abs_two]]
  exact key_ineq _ _ _ _

lemma log_bound {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 3) : |Real.log s| ≤ 2 := by
  have h0 : 0 ≤ Real.log s := Real.log_nonneg h1
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
  rw [abs_of_nonneg h0]; linarith

lemma L_bound (hn : 2 ≤ n) {ε s : ℝ} (h1 : 1 ≤ s + ε ^ 2) (h3 : s + ε ^ 2 ≤ 3) :
    |L n ε s| ≤ 2 := by
  by_cases h : n = 2
  · simp only [L, h, if_true]; exact log_bound h1 h3
  · simp only [L, h, if_false]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have hγ : 1 - (n : ℝ) / 2 ≤ -(1 / 2) := by linarith
    have hp0 : 0 ≤ (s + ε ^ 2) ^ (1 - (n : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    have hp1 : (s + ε ^ 2) ^ (1 - (n : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    rw [abs_div, abs_of_nonneg hp0, abs_of_neg (by linarith), div_le_iff₀ (by linarith)]
    linarith

lemma P_bound {ε s : ℝ} (h1 : 1 ≤ s + ε ^ 2) : |P n ε s| ≤ 1 := by
  have hp0 : 0 ≤ P n ε s := Real.rpow_nonneg (by linarith) _
  rw [abs_of_nonneg hp0]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)

/-- The leading part and the cut-off part of the Laplacian. -/
lemma laplacian_split {ε : ℝ} (hε : ε ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    Δ (u n ε) y = psi (‖y‖ ^ 2) * (2 * n * ε ^ 2 * (‖y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1))
      + (4 * ‖y‖ ^ 2 * (deriv (deriv psi) (‖y‖ ^ 2) * L n ε (‖y‖ ^ 2)
          + 2 * (deriv psi (‖y‖ ^ 2) * P n ε (‖y‖ ^ 2)))
        + 2 * n * (deriv psi (‖y‖ ^ 2) * L n ε (‖y‖ ^ 2))) := by
  rw [laplacian_u n hε]
  have hT : 0 < ‖y‖ ^ 2 + ε ^ 2 := by positivity
  have e1 : P n ε (‖y‖ ^ 2) = (‖y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1) * (‖y‖ ^ 2 + ε ^ 2) := by
    rw [P, ← Real.rpow_add_one hT.ne']; ring_nf
  simp only [G1, G2, Q]
  rw [e1]
  ring

lemma laplacian_bound (hn : 2 ≤ n) {M1 M2 : ℝ} (hM1 : ∀ R, |deriv psi R| ≤ M1)
    (hM2 : ∀ R, |deriv (deriv psi) R| ≤ M2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    |Δ (u n ε) y| ≤ psi (‖y‖ ^ 2) * (2 * n * ε ^ 2 * (‖y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1))
      + (16 * M2 + 16 * M1 + 4 * n * M1) * psi (‖y‖ ^ 2 / 2) := by
  have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  rw [laplacian_split n hε0.ne']
  set s := ‖y‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hA : 0 ≤ psi s * (2 * n * ε ^ 2 * (s + ε ^ 2) ^ (-((n : ℝ) / 2) - 1)) := by
    have := psi_nonneg s
    have : 0 ≤ (s + ε ^ 2) ^ (-((n : ℝ) / 2) - 1) := Real.rpow_nonneg (by positivity) _
    positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hA]
  gcongr
  have hB : 0 ≤ 16 * M2 + 16 * M1 + 4 * n * M1 := by positivity
  have hq := psi_nonneg (s / 2)
  rcases lt_or_ge s 1 with h | h
  · rw [deriv_psi_eq_zero (Or.inl h), deriv2_psi_eq_zero (Or.inl h)]
    simp only [zero_mul, mul_zero, add_zero, abs_zero]
    positivity
  rcases lt_or_ge 2 s with h' | h'
  · rw [deriv_psi_eq_zero (Or.inr h'), deriv2_psi_eq_zero (Or.inr h')]
    simp only [zero_mul, mul_zero, add_zero, abs_zero]
    positivity
  rw [psi_eq_one (by linarith : s / 2 ≤ 1), mul_one]
  have hT1 : 1 ≤ s + ε ^ 2 := by nlinarith
  have hT3 : s + ε ^ 2 ≤ 3 := by nlinarith
  have hL := L_bound n hn hT1 hT3
  have hP := P_bound n hT1
  have a1 := hM1 s
  have a2 := hM2 s
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc |4 * s * (deriv (deriv psi) s * L n ε s + 2 * (deriv psi s * P n ε s))
          + 2 * n * (deriv psi s * L n ε s)|
      ≤ 4 * s * (|deriv (deriv psi) s| * |L n ε s| + 2 * (|deriv psi s| * |P n ε s|))
          + 2 * n * (|deriv psi s| * |L n ε s|) := by
        have t1 : ∀ X : ℝ, |4 * s * X| = 4 * s * |X| := fun X => by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * s)]
        have t2 : ∀ X : ℝ, |2 * n * X| = 2 * n * |X| := fun X => by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)]
        have t3 : |deriv (deriv psi) s * L n ε s + 2 * (deriv psi s * P n ε s)| ≤
            |deriv (deriv psi) s| * |L n ε s| + 2 * (|deriv psi s| * |P n ε s|) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_two]
        refine (abs_add_le _ _).trans ?_
        rw [t1, t2, abs_mul (deriv psi s)]
        gcongr
    _ ≤ 4 * 2 * (M2 * 2 + 2 * (M1 * 1)) + 2 * n * (M1 * 2) := by
        gcongr
    _ = 16 * M2 + 16 * M1 + 4 * n * M1 := by ring

section Iso

variable {n}

noncomputable def rotM (i j : Fin n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 (fun k => if k = i then (y i + y j) / Real.sqrt 2
    else if k = j then (y i - y j) / Real.sqrt 2 else y k)
  map_add' x y := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma rotM_apply_i (i j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    rotM i j y i = (y i + y j) / Real.sqrt 2 := by
  simp [rotM]

lemma rotM_apply_j {i j : Fin n} (h : i ≠ j) (y : EuclideanSpace ℝ (Fin n)) :
    rotM i j y j = (y i - y j) / Real.sqrt 2 := by
  simp [rotM, Ne.symm h]

lemma rotM_norm {i j : Fin n} (h : i ≠ j) (y : EuclideanSpace ℝ (Fin n)) :
    ‖rotM i j y‖ = ‖y‖ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have key : ‖rotM i j y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← sub_eq_zero,
      ← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ {i, j})]
    · rw [Finset.sum_pair h, rotM_apply_i, rotM_apply_j h]
      field_simp
      rw [hs]; ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [rotM, hk.1, hk.2]
  have := norm_nonneg (rotM i j y)
  have := norm_nonneg y
  nlinarith [sq_nonneg (‖rotM i j y‖ - ‖y‖), sq_nonneg (‖rotM i j y‖ + ‖y‖)]

noncomputable def rot {i j : Fin n} (h : i ≠ j) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometry.toLinearIsometryEquiv ⟨rotM i j, fun y => rotM_norm h y⟩ rfl

lemma rot_apply {i j : Fin n} (h : i ≠ j) (y : EuclideanSpace ℝ (Fin n)) : rot h y = rotM i j y := rfl

lemma lintegral_iso (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ENNReal) :
    ∫⁻ y, f (A y) = ∫⁻ y, f y :=
  (A.measurePreserving).lintegral_comp_emb A.toHomeomorph.measurableEmbedding f

noncomputable def swp (i k : Fin n) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)

lemma swp_apply (i k : Fin n) (y : EuclideanSpace ℝ (Fin n)) : swp i k y i = y k := by
  simp [swp, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]


end Iso

lemma continuous_hess {ε : ℝ} (hε : ε ≠ 0) (a b : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun x => iteratedFDeriv ℝ 2 (u n ε) x ![a, b]) :=
  (continuous_eval_const _).comp
    ((u_contDiff n hε).continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.2 le_top))


lemma continuous_G2_sq {ε : ℝ} (hε : ε ≠ 0) : Continuous (fun r : ℝ => G2 n ε (r ^ 2)) := by
  rw [continuous_iff_continuousAt]
  intro r
  have hp : 0 < r ^ 2 + ε ^ 2 := by positivity
  have h2 : ContinuousAt (G2 n ε) (r ^ 2) := by
    have a1 : ContinuousAt (deriv (deriv psi)) (r ^ 2) :=
      (deriv_psi_contDiff.continuous_deriv (by simp)).continuousAt
    have a2 : ContinuousAt (deriv psi) (r ^ 2) :=
      (psi_contDiff.continuous_deriv (by simp)).continuousAt
    have a3 : ContinuousAt (L n ε) (r ^ 2) := (contDiffAt_L n hp).continuousAt
    have a4 : ContinuousAt (P n ε) (r ^ 2) := (hasDerivAt_P n hp).continuousAt
    have a5 : ContinuousAt psi (r ^ 2) := psi_contDiff.continuous.continuousAt
    have a6 : ContinuousAt (Q n ε) (r ^ 2) := by
      have : ContinuousAt (fun x : ℝ => x + ε ^ 2) (r ^ 2) :=
        continuousAt_id.add continuousAt_const
      exact (this.rpow_const (Or.inl hp.ne')).const_mul _
    exact ((a1.mul a3).add ((a2.mul a4).const_mul 2)).add (a5.mul a6)
  exact ContinuousAt.comp (f := fun x : ℝ => x ^ 2) h2 (continuous_pow 2).continuousAt

lemma sq_le_aux (a b : ℝ) : a ^ 2 + b ^ 2 ≤ |a ^ 2 - b ^ 2| + 2 * |a * b| := by
  rcases le_total (b ^ 2) (a ^ 2) with h | h
  · rw [abs_of_nonneg (by linarith), abs_mul]
    have h1 : |b| ≤ |a| := sq_le_sq.1 h
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg b)
    have h3 : |b| * |b| = b ^ 2 := by rw [← sq, sq_abs]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_mul]
    have h1 : |a| ≤ |b| := sq_le_sq.1 h
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg a)
    have h3 : |a| * |a| = a ^ 2 := by rw [← sq, sq_abs]
    linarith

lemma w_pt (g a b : ℝ) :
    4 * |g| * a ^ 2 + 4 * |g| * b ^ 2 ≤ |4 * g * (a ^ 2 - b ^ 2)| + 2 * |4 * g * (a * b)| := by
  have h4 : 0 ≤ 4 * |g| := by positivity
  have := mul_le_mul_of_nonneg_left (sq_le_aux a b) h4
  rw [abs_mul, abs_mul (4 * g), abs_mul 4, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith

lemma lap_G1 {ε : ℝ} (hε : ε ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    n * (2 * |G1 n ε (‖y‖ ^ 2)|) ≤ |Δ (u n ε) y| + 4 * |G2 n ε (‖y‖ ^ 2)| * ‖y‖ ^ 2 := by
  rw [laplacian_u n hε]
  have e : n * (2 * |G1 n ε (‖y‖ ^ 2)|) = |2 * n * G1 n ε (‖y‖ ^ 2)| := by
    rw [abs_mul, abs_mul, abs_two, Nat.abs_cast]; ring
  rw [e]
  have e2 : 2 * n * G1 n ε (‖y‖ ^ 2) = (4 * ‖y‖ ^ 2 * G2 n ε (‖y‖ ^ 2) + 2 * n * G1 n ε (‖y‖ ^ 2))
      - 4 * ‖y‖ ^ 2 * G2 n ε (‖y‖ ^ 2) := by ring
  have h := abs_sub (4 * ‖y‖ ^ 2 * G2 n ε (‖y‖ ^ 2) + 2 * n * G1 n ε (‖y‖ ^ 2))
    (4 * ‖y‖ ^ 2 * G2 n ε (‖y‖ ^ 2))
  rw [← e2, abs_mul (4 * ‖y‖ ^ 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ‖y‖ ^ 2)] at h
  linarith

theorem endpoint_one : ∀ n : ℕ, 2 ≤ n → ∀ i j : Fin n, i ≠ j →
    ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
        eLpNorm (fun x => iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) 1 volume ≤
          ENNReal.ofReal C * eLpNorm (Δ u) 1 volume := by
  rintro n hn i j hij ⟨C, hC⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single i 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨M1, hM10, hM1⟩ := bound1
  obtain ⟨M2, hM20, hM2⟩ := bound2
  set B : ℝ := 16 * M2 + 16 * M1 + 4 * n * M1 with hB
  have hB0 : 0 ≤ B := by positivity
  set V : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) with hV
  have hV0 : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set K2 : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), psi (‖x‖ ^ 2 / 2) with hK2
  have hK20 : 0 ≤ K2 := integral_nonneg (fun x => psi_nonneg _)
  set Kup : ℝ := n * V * (2 * 2 ^ n) + B * K2 with hKup
  have hKup0 : 0 ≤ Kup := by positivity
  set c : ℝ := 2 * (2 : ℝ) ^ (-((n : ℝ) / 2)) with hc
  have hc0 : 0 < c := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set Cn : ℝ := max C 0 with hCn
  have hCn0 : 0 ≤ Cn := le_max_right _ _
  set T : ℝ := max ((Kup + n * (4 * (Cn * Kup))) / (n * (n * V * c))) 0 + 1 with hT
  have hTa : (Kup + n * (4 * (Cn * Kup))) / (n * (n * V * c)) ≤ T - 1 := by
    have := le_max_left ((Kup + n * (4 * (Cn * Kup))) / (n * (n * V * c))) 0; linarith
  have hT1 : 1 ≤ T := by
    have := le_max_right ((Kup + n * (4 * (Cn * Kup))) / (n * (n * V * c))) 0; linarith
  set ε : ℝ := Real.exp (-T) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hlog : Real.log (1 / ε) = T := by
    rw [one_div, Real.log_inv, hεdef, Real.log_exp]; ring
  -- lower bound for the radial profile
  have hG1c := continuous_G1_sq n hε0.ne'
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => 2 * |G1 n ε (‖x‖ ^ 2)|) := by
    have : Continuous (fun x : EuclideanSpace ℝ (Fin n) => G1 n ε (‖x‖ ^ 2)) :=
      hG1c.comp continuous_norm
    fun_prop
  have hf_supp : HasCompactSupport
      (fun x : EuclideanSpace ℝ (Fin n) => 2 * |G1 n ε (‖x‖ ^ 2)|) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have : 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    simp [G1, deriv_psi_eq_zero (Or.inr this), psi_eq_zero this.le]
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) => 2 * |G1 n ε (‖x‖ ^ 2)|) :=
    hf_cont.integrable_of_hasCompactSupport hf_supp
  have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun r : ℝ => 2 * |G1 n ε (r ^ 2)|)
  beta_reduce at hrad
  rw [hdim, nsmul_eq_mul, smul_eq_mul] at hrad
  have hIoi : IntegrableOn (fun r : ℝ => r ^ (n - 1) • (2 * |G1 n ε (r ^ 2)|)) (Set.Ioi 0) := by
    have := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (f := fun r : ℝ => 2 * |G1 n ε (r ^ 2)|)).1 hf_int
    rwa [hdim] at this
  have hlow1 : c * Real.log (1 / ε) ≤
      ∫ r in Set.Ioi 0, r ^ (n - 1) • (2 * |G1 n ε (r ^ 2)|) := by
    refine (lower_1d n hε0 hε1 (by omega)).trans ?_
    simp only [smul_eq_mul] at hIoi ⊢
    apply setIntegral_mono_set hIoi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have : (0 : ℝ) < r := hr
      positivity
    · exact (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hε0.le)).eventuallyLE
  have hlow : n * V * (c * T) ≤ ∫ x : EuclideanSpace ℝ (Fin n), 2 * |G1 n ε (‖x‖ ^ 2)| := by
    rw [hrad, ← hlog]
    have := mul_le_mul_of_nonneg_left hlow1 (le_of_lt (mul_pos hn0 hV0))
    calc (n : ℝ) * V * (c * Real.log (1 / ε)) ≤ _ := this
      _ = _ := by rw [hV, mul_assoc]
  -- upper bound for the Laplacian
  set h1 : ℝ → ℝ := fun r =>
    psi (r ^ 2) * (2 * n * ε ^ 2 * (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1)) with hh1
  have h1_cont : Continuous h1 := by
    have : Continuous (fun r : ℝ => (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1)) :=
      (by fun_prop : Continuous (fun r : ℝ => r ^ 2 + ε ^ 2)).rpow_const
        (fun x => Or.inl (by positivity))
    have hp : Continuous (fun r : ℝ => psi (r ^ 2)) := psi_contDiff.continuous.comp (by fun_prop)
    simp only [hh1]
    fun_prop
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) => h1 ‖x‖) := by
    apply (h1_cont.comp continuous_norm).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have : 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    simp [hh1, psi_eq_zero this]
  have hq_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) => psi (‖x‖ ^ 2 / 2)) := by
    apply (psi_contDiff.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 3)
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have : 2 ≤ ‖x‖ ^ 2 / 2 := by nlinarith [norm_nonneg x]
    simp [psi_eq_zero this]
  have hup1 : ∫ x : EuclideanSpace ℝ (Fin n), h1 ‖x‖ ≤ n * V * (2 * 2 ^ n) := by
    have := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) h1
    rw [this, hdim, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hu := upper_1d n hε0 (by omega)
    simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hu (le_of_lt (mul_pos hn0 hV0))
  have hΔ : eLpNorm (Δ (u n ε)) 1 volume ≤ ENNReal.ofReal Kup := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hsum_int := hg_int.add (hq_int.const_mul B)
    calc ∫⁻ x, ‖Δ (u n ε) x‖ₑ
        ≤ ∫⁻ x, ENNReal.ofReal (h1 ‖x‖ + B * psi (‖x‖ ^ 2 / 2)) := by
          refine lintegral_mono (fun x => ?_)
          beta_reduce
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (laplacian_bound n hn hM1 hM2 hε0 hε1.le x)
      _ = ENNReal.ofReal (∫ x, (h1 ‖x‖ + B * psi (‖x‖ ^ 2 / 2))) := by
          refine (ofReal_integral_eq_lintegral_ofReal hsum_int (ae_of_all _ fun x => ?_)).symm
          have hp1 := psi_nonneg (‖x‖ ^ 2)
          have hp2 := psi_nonneg (‖x‖ ^ 2 / 2)
          have hr : 0 ≤ (‖x‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) / 2) - 1) :=
            Real.rpow_nonneg (by positivity) _
          simp only [hh1, Pi.zero_apply]
          exact add_nonneg (mul_nonneg hp1 (by positivity)) (mul_nonneg hB0 hp2)
      _ ≤ ENNReal.ofReal Kup := by
          apply ENNReal.ofReal_le_ofReal
          rw [integral_add hg_int (hq_int.const_mul B), integral_const_mul]
          rw [hKup]
          linarith [hup1]
  -- the three radial weights
  have hG2c : Continuous (fun x : EuclideanSpace ℝ (Fin n) => G2 n ε (‖x‖ ^ 2)) :=
    (continuous_G2_sq n hε0.ne').comp continuous_norm
  set w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k y => 4 * |G2 n ε (‖y‖ ^ 2)| * (y k) ^ 2 with hw
  have hwm : ∀ k, Measurable (fun y => ENNReal.ofReal (w k y)) := by
    intro k
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    simp only [hw]
    have : Continuous (fun y : EuclideanSpace ℝ (Fin n) => y k) := by fun_prop
    fun_prop
  set D : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => 4 * G2 n ε (‖y‖ ^ 2) * ((y i) ^ 2 - (y j) ^ 2) with hD
  set Hij : EuclideanSpace ℝ (Fin n) → ℝ := fun y => iteratedFDeriv ℝ 2 (u n ε) y
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] with hHij
  have hHij_eq : ∀ y, Hij y = 4 * G2 n ε (‖y‖ ^ 2) * (y i * y j) := by
    intro y; simp only [hHij]; rw [hess_u n hε0.ne']; simp [hij]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrot : ∀ y, Hij (rot hij y) = D y / 2 := by
    intro y
    rw [hHij_eq, rot_apply, rotM_apply_i, rotM_apply_j hij, rotM_norm hij]
    simp only [hD]
    have hs0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    rw [hs2]; ring
  have hD_int : ∫⁻ y, ENNReal.ofReal |D y| = 2 * ∫⁻ y, ‖Hij y‖ₑ := by
    calc ∫⁻ y, ENNReal.ofReal |D y| = ∫⁻ y, 2 * ‖Hij (rot hij y)‖ₑ := by
          congr 1; funext y
          rw [hrot, Real.enorm_eq_ofReal_abs, abs_div, abs_two]
          rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; field_simp
      _ = 2 * ∫⁻ y, ‖Hij (rot hij y)‖ₑ := lintegral_const_mul' _ _ (by simp)
      _ = 2 * ∫⁻ y, ‖Hij y‖ₑ := by rw [lintegral_iso (rot hij) (fun y => ‖Hij y‖ₑ)]
  have hswap : ∀ k, ∫⁻ y, ENNReal.ofReal (w k y) = ∫⁻ y, ENNReal.ofReal (w i y) := by
    intro k
    rw [← lintegral_iso (swp i k) (fun y => ENNReal.ofReal (w i y))]
    congr 1; funext y
    simp only [hw, swp_apply, LinearIsometryEquiv.norm_map]
  set W : ENNReal := ∫⁻ y, ENNReal.ofReal (w i y) with hW
  set Hn : ENNReal := eLpNorm Hij 1 volume with hHn
  have hHn_le : Hn ≤ ENNReal.ofReal Cn * ENNReal.ofReal Kup :=
    (hC (u n ε) (u_contDiff n hε0.ne') (u_hasCompactSupport n ε)).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hΔ)
  have hW2 : 2 * W ≤ 2 * (2 * Hn) := by
    calc 2 * W = W + W := by ring
      _ = (∫⁻ y, ENNReal.ofReal (w i y)) + (∫⁻ y, ENNReal.ofReal (w j y)) := by rw [hswap j]
      _ = ∫⁻ y, (ENNReal.ofReal (w i y) + ENNReal.ofReal (w j y)) :=
          (lintegral_add_left (hwm i) _).symm
      _ ≤ ∫⁻ y, (ENNReal.ofReal |D y| + 2 * ‖Hij y‖ₑ) := by
          refine lintegral_mono (fun y => ?_)
          beta_reduce
          have hwi : 0 ≤ w i y := by simp only [hw]; positivity
          have hwj : 0 ≤ w j y := by simp only [hw]; positivity
          rw [← ENNReal.ofReal_add hwi hwj, Real.enorm_eq_ofReal_abs,
            show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          simp only [hw, hD, hHij_eq]
          exact w_pt _ _ _
      _ = (∫⁻ y, ENNReal.ofReal |D y|) + 2 * ∫⁻ y, ‖Hij y‖ₑ := by
          rw [lintegral_add_left]
          · rw [lintegral_const_mul' _ _ (by simp)]
          · apply Measurable.ennreal_ofReal
            apply Continuous.measurable
            simp only [hD]
            have : Continuous (fun y : EuclideanSpace ℝ (Fin n) => y i) := by fun_prop
            have : Continuous (fun y : EuclideanSpace ℝ (Fin n) => y j) := by fun_prop
            fun_prop
      _ = 2 * (2 * Hn) := by
          rw [hD_int, hHn, eLpNorm_one_eq_lintegral_enorm]; ring
  have hW_le : W ≤ 2 * Hn :=
    (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).1 hW2
  -- the gradient-type term against the Laplacian and the weights
  have hpt : ∀ y, ENNReal.ofReal (n * (2 * |G1 n ε (‖y‖ ^ 2)|)) ≤
      ‖Δ (u n ε) y‖ₑ + ∑ k, ENNReal.ofReal (w k y) := by
    intro y
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by simp only [hw]; positivity),
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _)
        (Finset.sum_nonneg (fun k _ => by simp only [hw]; positivity))]
    apply ENNReal.ofReal_le_ofReal
    have hsum : ∑ k, w k y = 4 * |G2 n ε (‖y‖ ^ 2)| * ‖y‖ ^ 2 := by
      simp only [hw]; rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
    rw [hsum]
    exact lap_G1 n hε0.ne' y
  have hnI : (n : ENNReal) * ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin n), 2 * |G1 n ε (‖x‖ ^ 2)|) ≤
      ENNReal.ofReal Kup + n * (2 * (ENNReal.ofReal Cn * ENNReal.ofReal Kup)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun x => by
      simp only [Pi.zero_apply]; positivity)]
    calc (n : ENNReal) * ∫⁻ x, ENNReal.ofReal (2 * |G1 n ε (‖x‖ ^ 2)|)
        = ∫⁻ x, ENNReal.ofReal (n * (2 * |G1 n ε (‖x‖ ^ 2)|)) := by
          rw [← lintegral_const_mul' _ _ (by simp)]
          congr 1; funext x
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      _ ≤ ∫⁻ x, (‖Δ (u n ε) x‖ₑ + ∑ k, ENNReal.ofReal (w k x)) := lintegral_mono hpt
      _ = eLpNorm (Δ (u n ε)) 1 volume + ∑ k, ∫⁻ x, ENNReal.ofReal (w k x) := by
          rw [lintegral_add_right _ (Finset.measurable_sum _ (fun k _ => hwm k)),
            lintegral_finsetSum _ (fun k _ => hwm k), eLpNorm_one_eq_lintegral_enorm]
      _ = eLpNorm (Δ (u n ε)) 1 volume + n * W := by
          simp only [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal Kup + n * (2 * (ENNReal.ofReal Cn * ENNReal.ofReal Kup)) := by
          gcongr
          exact hW_le.trans (by gcongr)
  have hfin : ENNReal.ofReal (n * (n * V * (c * T))) ≤
      ENNReal.ofReal (Kup + n * (2 * (Cn * Kup))) := by
    have h1 : ENNReal.ofReal (n * (n * V * (c * T))) ≤
        (n : ENNReal) * ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin n), 2 * |G1 n ε (‖x‖ ^ 2)|) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      gcongr
    refine h1.trans (hnI.trans (le_of_eq ?_))
    rw [ENNReal.ofReal_add hKup0 (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_mul hCn0]
    simp only [ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  have hpos : 0 < n * (n * V * c) := by positivity
  rw [div_le_iff₀ hpos] at hTa
  have e1 : (n : ℝ) * (n * V * (c * T)) = T * (n * (n * V * c)) := by ring
  have e2 : (T - 1) * (n * (n * V * c)) = T * (n * (n * V * c)) - n * (n * V * c) := by ring
  have e3 : (n : ℝ) * (2 * (Cn * Kup)) ≤ n * (4 * (Cn * Kup)) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hCn0 hKup0]) (Nat.cast_nonneg n)
  linarith only [hfin, hTa, hpos, e1, e2, e3]

end One

end OMA.P_mo_444012_c2

theorem OMA.solution : type_of% @OMA.S_mo_444012_c2.main :=
  ⟨OMA.P_mo_444012_c2.One.endpoint_one, OMA.P_mo_444012_c2.Parent.parent_claim⟩
