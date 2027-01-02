import OMAStatements.S_mo_285378_c2
import Mathlib

/-!
Proof of the corrected edition of mo-285378 (see the statement file for the question and the credits).
The parts are the sine series, sine moments and uniqueness of measures, martingales and the first exit,
the law inside the interval, the initial data in `L¹` and at points of continuity, and the final assembly.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace OMA.Aux285378c2

/-! ### The sine series -/

noncomputable def lam (b σ : ℝ) (n : ℕ) : ℝ :=
  σ ^ 2 * (n * Real.pi) ^ 2 / 2 + b ^ 2 / (2 * σ ^ 2)

noncomputable def mu (b σ : ℝ) (n : ℕ) : ℂ :=
  ((b / σ ^ 2 : ℝ) : ℂ) + ((n * Real.pi : ℝ) : ℂ) * Complex.I

def Poly (c : ℕ → ℂ) : Prop := ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k

lemma Poly.mul {c d : ℕ → ℂ} (hc : Poly c) (hd : Poly d) : Poly (fun n => c n * d n) := by
  obtain ⟨C, k, hC, h1⟩ := hc
  obtain ⟨D, l, hD, h2⟩ := hd
  refine ⟨C * D, k + l, by positivity, fun n => ?_⟩
  rw [norm_mul, pow_add]
  calc _ ≤ (C * ((n : ℝ) + 1) ^ k) * (D * ((n : ℝ) + 1) ^ l) :=
        mul_le_mul (h1 n) (h2 n) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma poly_lam (b σ : ℝ) : Poly (fun n => ((-lam b σ n : ℝ) : ℂ)) := by
  refine ⟨σ ^ 2 * Real.pi ^ 2 / 2 + b ^ 2 / (2 * σ ^ 2), 2, by positivity, fun n => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by unfold lam; positivity)]
  unfold lam
  have h1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by gcongr; linarith
  have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h3 : 0 ≤ σ ^ 2 * Real.pi ^ 2 / 2 := by positivity
  have h4 : 0 ≤ b ^ 2 / (2 * σ ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h4]

lemma poly_mu (b σ : ℝ) : Poly (mu b σ) := by
  refine ⟨|b / σ ^ 2| + Real.pi, 1, by positivity, fun n => ?_⟩
  unfold mu
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n * Real.pi), pow_one]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [abs_nonneg (b / σ ^ 2), Real.pi_pos, mul_nonneg (abs_nonneg (b / σ ^ 2)) this]

noncomputable def term (b σ : ℝ) (c : ℕ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  c n * Complex.exp (((-lam b σ n : ℝ) : ℂ) * (p.1 : ℂ) + mu b σ n * (p.2 : ℂ))

noncomputable def F (b σ : ℝ) (c : ℕ → ℂ) (p : ℝ × ℝ) : ℂ := ∑' n, term b σ c n p

noncomputable def region (δ R : ℝ) : Set (ℝ × ℝ) := Ioi δ ×ˢ Ioo (-R) R

lemma isOpen_region (δ R : ℝ) : IsOpen (region δ R) := isOpen_Ioi.prod isOpen_Ioo

lemma norm_term (b σ : ℝ) (c : ℕ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    ‖term b σ c n p‖ = ‖c n‖ * Real.exp (-lam b σ n * p.1 + b / σ ^ 2 * p.2) := by
  unfold term mu
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

lemma term_bound {b σ : ℝ} (hσ : 0 < σ) {c : ℕ → ℂ} (hc : Poly c) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ p ∈ region δ R, ‖term b σ c n p‖ ≤ u n := by
  obtain ⟨C, k, hC, h1⟩ := hc
  set r : ℝ := Real.exp (-(σ ^ 2 * Real.pi ^ 2 / 2 * δ)) with hr
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have : 0 < σ ^ 2 * Real.pi ^ 2 / 2 * δ := by positivity
    linarith
  have hs := summable_pow_mul_geometric_of_norm_lt_one k hr1
  have hs2 := ((summable_nat_add_iff 1).2 hs).mul_left (C * r⁻¹ * Real.exp (|b / σ ^ 2| * R))
  refine ⟨_, hs2, fun n p hp => ?_⟩
  obtain ⟨hp1, hp2⟩ := hp
  simp only [mem_Ioi, mem_Ioo] at hp1 hp2
  rw [norm_term, Real.exp_add]
  have e1 : Real.exp (-lam b σ n * p.1) ≤ r ^ n := by
    rw [hr, ← Real.exp_nat_mul, Real.exp_le_exp]
    unfold lam
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have h0 : 0 ≤ σ ^ 2 * Real.pi ^ 2 / 2 := by positivity
    have h4 : 0 ≤ b ^ 2 / (2 * σ ^ 2) := by positivity
    have h5 : σ ^ 2 * Real.pi ^ 2 / 2 * n * δ ≤ σ ^ 2 * Real.pi ^ 2 / 2 * (n : ℝ) ^ 2 * p.1 := by
      apply mul_le_mul _ hp1.le hδ.le (by positivity)
      exact mul_le_mul_of_nonneg_left hn h0
    nlinarith [mul_nonneg h4 (hδ.trans hp1).le]
  have e2 : Real.exp (b / σ ^ 2 * p.2) ≤ Real.exp (|b / σ ^ 2| * R) := by
    rw [Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨hp2.1.le, hp2.2.le⟩) (abs_nonneg _)
  have hrp : r ≠ 0 := (Real.exp_pos _).ne'
  calc _ ≤ (C * ((n : ℝ) + 1) ^ k) * (r ^ n * Real.exp (|b / σ ^ 2| * R)) := by
        gcongr
        exact h1 n
    _ = _ := by push_cast; field_simp; ring

lemma summable_term {b σ : ℝ} (hσ : 0 < σ) {c : ℕ → ℂ} (hc : Poly c) {p : ℝ × ℝ} (hp : 0 < p.1) :
    Summable (fun n => term b σ c n p) := by
  obtain ⟨u, hu, h⟩ := term_bound (b := b) hσ hc (half_pos hp) (|p.2| + 1)
  refine Summable.of_norm_bounded hu (fun n => h n p ⟨?_, ?_⟩)
  · simp only [mem_Ioi]; linarith
  · simp only [mem_Ioo]; constructor <;> linarith [neg_abs_le p.2, le_abs_self p.2]

noncomputable def L1 : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
noncomputable def L2 : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma hasFDerivAt_term (b σ : ℝ) (c : ℕ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (term b σ c n)
      (term b σ (fun n => c n * ((-lam b σ n : ℝ) : ℂ)) n p • L1
        + term b σ (fun n => c n * mu b σ n) n p • L2) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((-lam b σ n : ℝ) : ℂ) * (p.1 : ℂ)
      + mu b σ n * (p.2 : ℂ)) (((-lam b σ n : ℝ) : ℂ) • L1 + mu b σ n • L2) p :=
    (L1.hasFDerivAt.const_mul _).add (L2.hasFDerivAt.const_mul _)
  have h2 := (h1.cexp).const_mul (c n)
  refine h2.congr_fderiv ?_
  ext <;> simp [term] <;> ring

lemma hasFDerivAt_F {b σ : ℝ} (hσ : 0 < σ) {c : ℕ → ℂ} (hc : Poly c) {p : ℝ × ℝ} (hp : 0 < p.1) :
    HasFDerivAt (F b σ c)
      (F b σ (fun n => c n * ((-lam b σ n : ℝ) : ℂ)) p • L1
        + F b σ (fun n => c n * mu b σ n) p • L2) p := by
  have hc1 := hc.mul (poly_lam b σ)
  have hc2 := hc.mul (poly_mu b σ)
  obtain ⟨u, hu, h⟩ := term_bound (b := b) hσ hc1 (half_pos hp) (|p.2| + 1)
  obtain ⟨v, hv, h'⟩ := term_bound (b := b) hσ hc2 (half_pos hp) (|p.2| + 1)
  have hpm : p ∈ region (p.1 / 2) (|p.2| + 1) := by
    refine ⟨?_, ?_⟩
    · simp only [mem_Ioi]; linarith
    · simp only [mem_Ioo]; constructor <;> linarith [neg_abs_le p.2, le_abs_self p.2]
  have key := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    (f := fun n => term b σ c n)
    (f' := fun n p => term b σ (fun n => c n * ((-lam b σ n : ℝ) : ℂ)) n p • L1
        + term b σ (fun n => c n * mu b σ n) n p • L2)
    (u := fun n => u n * ‖L1‖ + v n * ‖L2‖)
    ((hu.mul_right _).add (hv.mul_right _)) (isOpen_region (p.1 / 2) (|p.2| + 1))
    ((convex_Ioi _).prod (convex_Ioo _ _)).isPreconnected
    (fun n x _ => hasFDerivAt_term b σ c n x)
    (fun n x hx => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      gcongr
      · exact h n x hx
      · exact h' n x hx) hpm (summable_term hσ hc hp) hpm
  refine key.congr_fderiv ?_
  have s1 := summable_term (b := b) hσ hc1 hp
  have s2 := summable_term (b := b) hσ hc2 hp
  rw [Summable.tsum_add (s1.smul_const L1) (s2.smul_const L2), s1.tsum_smul_const, s2.tsum_smul_const]
  rfl

lemma isOpen_half : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ

lemma contDiffOn_F {b σ : ℝ} (hσ : 0 < σ) (k : ℕ) : ∀ {c : ℕ → ℂ}, Poly c →
    ContDiffOn ℝ k (F b σ c) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  induction k with
  | zero =>
    intro c hc
    rw [Nat.cast_zero, contDiffOn_zero]
    intro p hp
    exact (hasFDerivAt_F hσ hc hp.1).continuousAt.continuousWithinAt
  | succ k ih =>
    intro c hc
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_half]
    refine ⟨fun p hp => (hasFDerivAt_F hσ hc hp.1).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have : ContDiffOn ℝ k (fun p => F b σ (fun n => c n * ((-lam b σ n : ℝ) : ℂ)) p • L1
        + F b σ (fun n => c n * mu b σ n) p • L2) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      ((ih (hc.mul (poly_lam b σ))).smul contDiffOn_const).add
        ((ih (hc.mul (poly_mu b σ))).smul contDiffOn_const)
    exact this.congr fun p hp => (hasFDerivAt_F hσ hc hp.1).fderiv

lemma hasDerivAt_F_time {b σ : ℝ} (hσ : 0 < σ) {c : ℕ → ℂ} (hc : Poly c) {t : ℝ} (ht : 0 < t)
    (y : ℝ) : HasDerivAt (fun s => F b σ c (s, y))
      (F b σ (fun n => c n * ((-lam b σ n : ℝ) : ℂ)) (t, y)) t := by
  have h := (hasFDerivAt_F (b := b) hσ hc (p := (t, y)) ht).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  refine HasDerivAt.congr_deriv h ?_
  simp [L1, L2]

lemma hasDerivAt_F_space {b σ : ℝ} (hσ : 0 < σ) {c : ℕ → ℂ} (hc : Poly c) {t : ℝ} (ht : 0 < t)
    (y : ℝ) : HasDerivAt (fun z => F b σ c (t, z)) (F b σ (fun n => c n * mu b σ n) (t, y)) y := by
  have h := (hasFDerivAt_F (b := b) hσ hc (p := (t, y)) ht).comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
  refine HasDerivAt.congr_deriv h ?_
  simp [L1, L2]

lemma im_deriv {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).im) f'.im x := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

lemma symbol {b σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ((-lam b σ n : ℝ) : ℂ) = -(b : ℂ) * mu b σ n + (σ : ℂ) ^ 2 / 2 * (mu b σ n * mu b σ n) := by
  have : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  unfold lam mu
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma F_pde {b σ : ℝ} (hσ : 0 < σ) {c : ℕ → ℂ} (hc : Poly c) {p : ℝ × ℝ} (hp : 0 < p.1) :
    F b σ (fun n => c n * ((-lam b σ n : ℝ) : ℂ)) p =
      -(b : ℂ) * F b σ (fun n => c n * mu b σ n) p
        + (σ : ℂ) ^ 2 / 2 * F b σ (fun n => c n * mu b σ n * mu b σ n) p := by
  have s1 := summable_term (b := b) hσ (hc.mul (poly_mu b σ)) hp
  have s2 := summable_term (b := b) hσ ((hc.mul (poly_mu b σ)).mul (poly_mu b σ)) hp
  unfold F
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (s1.mul_left _) (s2.mul_left _)]
  refine tsum_congr fun n => ?_
  unfold term
  simp only
  rw [symbol hσ n]
  ring

/-- the classical solution with real coefficients `a` -/
noncomputable def U (b σ : ℝ) (a : ℕ → ℝ) (t y : ℝ) : ℝ := 2 * (F b σ (fun n => (a n : ℂ)) (t, y)).im

lemma U_pde {b σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} (ha : Poly (fun n => (a n : ℂ))) {t : ℝ}
    (ht : 0 < t) (y : ℝ) :
    deriv (fun s => U b σ a s y) t =
      -b * deriv (fun z => U b σ a t z) y
        + σ ^ 2 / 2 * deriv (fun z => deriv (fun w => U b σ a t w) z) y := by
  have h1 := (im_deriv (hasDerivAt_F_time (b := b) hσ ha ht y)).const_mul 2
  have h2 := fun z => (im_deriv (hasDerivAt_F_space (b := b) hσ ha ht z)).const_mul 2
  have h3 := (im_deriv (hasDerivAt_F_space (b := b) hσ (ha.mul (poly_mu b σ)) ht y)).const_mul 2
  have e2 : (fun z => deriv (fun w => U b σ a t w) z) = fun z =>
      2 * (F b σ (fun n => (a n : ℂ) * mu b σ n) (t, z)).im := funext fun z => (h2 z).deriv
  have e3 : deriv (fun w => U b σ a t w) y = 2 * (F b σ (fun n => (a n : ℂ) * mu b σ n) (t, y)).im :=
    (h2 y).deriv
  have e1 : deriv (fun s => U b σ a s y) t = _ := h1.deriv
  rw [e2, h3.deriv, e3, e1, F_pde hσ ha (p := (t, y)) ht]
  simp [Complex.add_im, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.mul_im]
  ring

lemma U_smooth {b σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} (ha : Poly (fun n => (a n : ℂ))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (U b σ a)) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  rw [contDiffOn_infty]
  intro k
  exact contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_F hσ k ha))

lemma term_im (b σ : ℝ) (a : ℕ → ℝ) (n : ℕ) (t y : ℝ) :
    2 * (term b σ (fun n => (a n : ℂ)) n (t, y)).im =
      2 * Real.exp (b * y / σ ^ 2) * (Real.exp (-lam b σ n * t) * a n * Real.sin (n * Real.pi * y)) := by
  unfold term mu
  have e : ((-lam b σ n : ℝ) : ℂ) * ((t, y).1 : ℂ)
      + (((b / σ ^ 2 : ℝ) : ℂ) + ((n * Real.pi : ℝ) : ℂ) * Complex.I) * ((t, y).2 : ℂ)
      = ((b * y / σ ^ 2 + -lam b σ n * t : ℝ) : ℂ) + ((n * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.im_ofReal_mul, Complex.exp_add, ← Complex.ofReal_exp, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, Real.exp_add]
  ring

lemma U_hasSum {b σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} (ha : Poly (fun n => (a n : ℂ))) {t : ℝ}
    (ht : 0 < t) (y : ℝ) :
    HasSum (fun n : ℕ => 2 * Real.exp (b * y / σ ^ 2) *
      (Real.exp (-lam b σ n * t) * a n * Real.sin (n * Real.pi * y))) (U b σ a t y) := by
  have h := (summable_term (b := b) hσ ha (p := (t, y)) ht).hasSum
  have h2 := (Complex.imCLM.hasSum h).mul_left 2
  have e : (fun n : ℕ => 2 * Real.exp (b * y / σ ^ 2) *
      (Real.exp (-lam b σ n * t) * a n * Real.sin (n * Real.pi * y))) =
      fun n => 2 * Complex.imCLM (term b σ (fun n => (a n : ℂ)) n (t, y)) :=
    funext fun n => (term_im b σ a n t y).symm
  rw [e]
  exact h2

end OMA.Aux285378c2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace OMA.Aux285378c2

/-! ### Sine moments determine a finite measure on `(0,1)` -/

instance fact2 : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩

lemma circle_ext {α β : Measure (AddCircle (2 : ℝ))} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : ∀ n : ℤ, ∫ x, fourier n x ∂α = ∫ x, fourier n x ∂β) : α = β := by
  have hi : ∀ (γ : Measure (AddCircle (2 : ℝ))) [IsFiniteMeasure γ] (f : C(AddCircle (2 : ℝ), ℂ)),
      Integrable f γ := fun γ _ f =>
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  let Λ : ∀ (γ : Measure (AddCircle (2 : ℝ))) [IsFiniteMeasure γ], C(AddCircle (2 : ℝ), ℂ) →L[ℂ] ℂ :=
    fun γ _ => LinearMap.mkContinuous
      { toFun := fun f => ∫ x, f x ∂γ
        map_add' := fun f g => integral_add (hi γ f) (hi γ g)
        map_smul' := fun c f => integral_const_mul c _ } (γ.real univ) (fun f => by
          change ‖∫ x, f x ∂γ‖ ≤ _
          rw [mul_comm]
          exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => f.norm_coe_le_norm x))
  have hΛ : Λ α = Λ β := by
    apply ContinuousLinearMap.ext_on (s := range (@fourier (2 : ℝ)))
    · rw [dense_iff_closure_eq]
      have := span_fourier_closure_eq_top (T := (2 : ℝ))
      have h2 := congrArg (fun S : Submodule ℂ C(AddCircle (2 : ℝ), ℂ) => (S : Set C(AddCircle (2 : ℝ), ℂ))) this
      simpa using h2
    · rintro _ ⟨n, rfl⟩
      exact h n
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(AddCircle (2 : ℝ), ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have := DFunLike.congr_fun hΛ g
  change ∫ x, ((f x : ℝ) : ℂ) ∂α = ∫ x, ((f x : ℝ) : ℂ) ∂β at this
  rw [integral_complex_ofReal, integral_complex_ofReal] at this
  exact_mod_cast this

lemma int_sin_split {α : Measure ℝ} [IsFiniteMeasure α] (n : ℤ) :
    ∫ y, Complex.exp ((n * Real.pi * y : ℝ) * Complex.I) ∂α
      - ∫ y, Complex.exp ((n * Real.pi * (-y) : ℝ) * Complex.I) ∂α
      = 2 * Complex.I * ((∫ y, Real.sin (n * Real.pi * y) ∂α : ℝ) : ℂ) := by
  have hi : ∀ s : ℝ, Integrable (fun y : ℝ => Complex.exp ((n * Real.pi * (s * y) : ℝ) * Complex.I)) α :=
    fun s => (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have h1 := hi 1
  have h2 := hi (-1)
  simp only [one_mul, neg_mul] at h1 h2
  rw [← integral_sub h1 h2, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Complex.ofReal_sin, Complex.sin]
  have : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  rw [show -((n : ℂ) * Real.pi * y) * Complex.I = (n : ℂ) * Real.pi * (-y) * Complex.I by ring]
  linear_combination (-(Complex.exp ((n : ℂ) * Real.pi * (-y) * Complex.I) - Complex.exp ((n : ℂ) * Real.pi * y * Complex.I))) * this

lemma sine_ext {α β : Measure ℝ} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : α (Ioo (0 : ℝ) 1)ᶜ = 0) (hβ : β (Ioo (0 : ℝ) 1)ᶜ = 0)
    (h : ∀ n : ℕ, ∫ y, Real.sin (n * Real.pi * y) ∂α = ∫ y, Real.sin (n * Real.pi * y) ∂β) :
    α = β := by
  have hz : ∀ n : ℤ, ∫ y, Real.sin (n * Real.pi * y) ∂α = ∫ y, Real.sin (n * Real.pi * y) ∂β := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact_mod_cast h k
    · have := h k
      simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg, integral_neg, this]
  let q : ℝ → AddCircle (2 : ℝ) := fun y => (y : AddCircle (2 : ℝ))
  have hq : Measurable q := (AddCircle.continuous_mk' (2 : ℝ)).measurable
  have hq' : Measurable (fun y : ℝ => q (-y)) := hq.comp measurable_neg
  have hfi : ∀ (γ : Measure (AddCircle (2 : ℝ))) [IsFiniteMeasure γ] (n : ℤ), Integrable (fourier n) γ :=
    fun γ _ n => (integrable_const (1 : ℝ)).mono' (fourier n).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [fourier_apply]; exact (Circle.norm_coe _).le)
  have hf : ∀ (n : ℤ) (y : ℝ), fourier n (q y) = Complex.exp ((n * Real.pi * y : ℝ) * Complex.I) := by
    intro n y
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  have key : α.map q + β.map (fun y => q (-y)) = β.map q + α.map (fun y => q (-y)) := by
    apply circle_ext
    intro n
    have m1 : ∀ (γ : Measure ℝ), ∫ x, fourier n x ∂(γ.map q)
        = ∫ y, Complex.exp ((n * Real.pi * y : ℝ) * Complex.I) ∂γ := fun γ => by
      rw [integral_map hq.aemeasurable (fourier n).continuous.aestronglyMeasurable]
      simp only [hf]
    have m2 : ∀ (γ : Measure ℝ), ∫ x, fourier n x ∂(γ.map (fun y => q (-y)))
        = ∫ y, Complex.exp ((n * Real.pi * (-y) : ℝ) * Complex.I) ∂γ := fun γ => by
      rw [integral_map hq'.aemeasurable (fourier n).continuous.aestronglyMeasurable]
      simp only [hf]
    rw [integral_add_measure (hfi _ n) (hfi _ n), integral_add_measure (hfi _ n) (hfi _ n),
      m1, m1, m2, m2]
    have a1 := int_sin_split (α := α) n
    have a2 := int_sin_split (α := β) n
    rw [hz n] at a1
    linear_combination a1 - a2
  have hnull : ∀ (γ : Measure ℝ), γ (Ioo (0 : ℝ) 1)ᶜ = 0 → ∀ A B : Set ℝ,
      A ∩ Ioo 0 1 = B ∩ Ioo 0 1 → γ A = γ B := fun γ hγ A B hAB => by
    rw [← measure_inter_conull hγ, hAB, measure_inter_conull hγ]
  ext A hA
  let e := AddCircle.measurableEquivIoc (2 : ℝ) (-1)
  let S : Set (AddCircle (2 : ℝ)) := (fun c => ((e c : Ioc (-1 : ℝ) (-1 + 2)) : ℝ)) ⁻¹' (A ∩ Ioo 0 1)
  have hS : MeasurableSet S :=
    (measurable_subtype_coe.comp e.measurable) (hA.inter measurableSet_Ioo)
  have he : ∀ y ∈ Ioc (-1 : ℝ) (-1 + 2), ((e (q y) : Ioc (-1 : ℝ) (-1 + 2)) : ℝ) = y := by
    intro y hy
    have : e (q y) = ⟨y, hy⟩ := (AddCircle.equivIoc (2 : ℝ) (-1)).apply_symm_apply ⟨y, hy⟩
    rw [this]
  have p1 : ∀ (γ : Measure ℝ), γ (Ioo (0 : ℝ) 1)ᶜ = 0 → γ.map q S = γ A := fun γ hγ => by
    rw [Measure.map_apply hq hS]
    apply hnull γ hγ
    ext y
    simp only [mem_inter_iff, mem_preimage, S]
    constructor
    · rintro ⟨h1, h2⟩
      rw [he y ⟨by linarith [h2.1], by linarith [h2.2]⟩] at h1
      exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [he y ⟨by linarith [h2.1], by linarith [h2.2]⟩]
      exact ⟨h1, h2⟩
  have p2 : ∀ (γ : Measure ℝ), γ (Ioo (0 : ℝ) 1)ᶜ = 0 → γ.map (fun y => q (-y)) S = 0 := fun γ hγ => by
    rw [Measure.map_apply hq' hS]
    refine measure_mono_null ?_ hγ
    intro y hy h2
    simp only [mem_preimage, S] at hy
    rw [he (-y) ⟨by linarith [h2.2], by linarith [h2.1]⟩] at hy
    linarith [hy.2.1, h2.1]
  have := DFunLike.congr_fun key S
  rw [Measure.add_apply, Measure.add_apply, p1 α hα, p1 β hβ, p2 α hα, p2 β hβ] at this
  simpa using this

lemma weighted_sine_ext {α β : Measure ℝ} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : α (Ioo (0 : ℝ) 1)ᶜ = 0) (hβ : β (Ioo (0 : ℝ) 1)ᶜ = 0) (c : ℝ)
    (h : ∀ n : ℕ, ∫ y, Real.exp (c * y) * Real.sin (n * Real.pi * y) ∂α
      = ∫ y, Real.exp (c * y) * Real.sin (n * Real.pi * y) ∂β) : α = β := by
  let w : ℝ → ℝ≥0 := fun y => ⟨Real.exp (c * y), (Real.exp_pos _).le⟩
  have hw : Measurable w := Measurable.subtype_mk (by fun_prop)
  have hfin : ∀ (γ : Measure ℝ) [IsFiniteMeasure γ], γ (Ioo (0 : ℝ) 1)ᶜ = 0 →
      IsFiniteMeasure (γ.withDensity (fun y => (w y : ℝ≥0∞))) := fun γ _ hγ => by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hb : ∀ᵐ y ∂γ, (w y : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp |c|) := by
      have : ∀ᵐ y ∂γ, y ∈ Ioo (0 : ℝ) 1 := hγ
      filter_upwards [this] with y hy
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      change Real.exp (c * y) ≤ _
      rw [Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos hy.1]
      nlinarith [abs_nonneg c, hy.2]
    refine (lintegral_mono_ae hb).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have := hfin α hα
  have := hfin β hβ
  have e : α.withDensity (fun y => (w y : ℝ≥0∞)) = β.withDensity (fun y => (w y : ℝ≥0∞)) := by
    apply sine_ext (withDensity_absolutelyContinuous _ _ hα) (withDensity_absolutelyContinuous _ _ hβ)
    intro n
    rw [integral_withDensity_eq_integral_smul hw, integral_withDensity_eq_integral_smul hw]
    exact h n
  have inv : ∀ γ : Measure ℝ, (γ.withDensity (fun y => (w y : ℝ≥0∞))).withDensity
      (fun y => (w y : ℝ≥0∞)⁻¹) = γ := fun γ =>
    withDensity_inv_same (by fun_prop)
      (Eventually.of_forall fun y => by
        have : w y ≠ 0 := fun h => (Real.exp_pos (c * y)).ne' (congrArg NNReal.toReal h)
        exact_mod_cast this) (Eventually.of_forall fun y => ENNReal.coe_ne_top)
  rw [← inv α, e, inv β]

/-! ### Orthogonality of the sines -/

lemma int_cos (k : ℤ) (hk : k ≠ 0) : ∫ y in (0 : ℝ)..1, Real.cos (k * Real.pi * y) = 0 := by
  have h0 : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) h0]
  simp [Real.sin_int_mul_pi]

lemma int_sin_sin (n k : ℕ) (hk : k ≠ 0) :
    ∫ y in (0 : ℝ)..1, Real.sin (n * Real.pi * y) * Real.sin (k * Real.pi * y)
      = if n = k then 1 / 2 else 0 := by
  have e : ∀ y : ℝ, Real.sin (n * Real.pi * y) * Real.sin (k * Real.pi * y)
      = (1 / 2) * (Real.cos (((n : ℤ) - (k : ℤ) : ℤ) * Real.pi * y)
        - Real.cos (((n : ℤ) + (k : ℤ) : ℤ) * Real.pi * y)) := by
    intro y
    push_cast
    rw [show ((n : ℝ) - k) * Real.pi * y = n * Real.pi * y - k * Real.pi * y by ring,
      show ((n : ℝ) + k) * Real.pi * y = n * Real.pi * y + k * Real.pi * y by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    int_cos ((n : ℤ) + k) (by omega)]
  split_ifs with h
  · subst h; simp
  · rw [int_cos ((n : ℤ) - k) (by omega)]; simp

end OMA.Aux285378c2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace OMA.Aux285378c2

/-- the test function `e^{-(b/σ²) y} sin (n π y)` -/
noncomputable def G (b σ : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Real.exp (-(b / σ ^ 2) * y) * Real.sin (n * Real.pi * y)

lemma continuous_G (b σ : ℝ) (n : ℕ) : Continuous (G b σ n) := by unfold G; fun_prop

lemma abs_G_le (b σ : ℝ) (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    |G b σ n y| ≤ Real.exp |b / σ ^ 2| := by
  unfold G
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-(b / σ ^ 2) * y) ≤ Real.exp |b / σ ^ 2| := by
    rw [Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos hy.1]
    nlinarith [abs_nonneg (b / σ ^ 2), hy.2]
  calc _ ≤ Real.exp |b / σ ^ 2| * 1 :=
        mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := mul_one _

lemma continuous_U {b σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} (ha : Poly (fun n => (a n : ℂ))) {t : ℝ}
    (ht : 0 < t) : Continuous (U b σ a t) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact ((im_deriv (hasDerivAt_F_space (b := b) hσ ha ht y)).const_mul 2).continuousAt

lemma U_zero {b σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} (ha : Poly (fun n => (a n : ℂ))) {t : ℝ}
    (ht : 0 < t) : U b σ a t 0 = 0 := by
  rw [← (U_hasSum (b := b) hσ ha ht 0).tsum_eq]
  simp

lemma U_one {b σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} (ha : Poly (fun n => (a n : ℂ))) {t : ℝ}
    (ht : 0 < t) : U b σ a t 1 = 0 := by
  rw [← (U_hasSum (b := b) hσ ha ht 1).tsum_eq]
  simp [Real.sin_nat_mul_pi]

lemma U_moment {b σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} (ha : Poly (fun n => (a n : ℂ))) (h0 : a 0 = 0)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ y in Ioo (0 : ℝ) 1, G b σ k y * U b σ a t y = Real.exp (-lam b σ k * t) * a k := by
  have hint : ∀ f : ℝ → ℝ, ∫ y in Ioo (0 : ℝ) 1, f y = ∫ y in (0 : ℝ)..1, f y := fun f => by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  let f : ℕ → ℝ → ℝ := fun n y =>
    2 * (Real.exp (-lam b σ n * t) * a n) * (Real.sin (n * Real.pi * y) * Real.sin (k * Real.pi * y))
  have hf : ∀ y, HasSum (fun n => f n y) (G b σ k y * U b σ a t y) := by
    intro y
    have h := (U_hasSum (b := b) hσ ha ht y).mul_left (G b σ k y)
    have e : (fun n : ℕ => G b σ k y * (2 * Real.exp (b * y / σ ^ 2) *
      (Real.exp (-lam b σ n * t) * a n * Real.sin (n * Real.pi * y)))) = fun n => f n y := by
      funext n
      have : Real.exp (-(b / σ ^ 2) * y) * Real.exp (b * y / σ ^ 2) = 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
      simp only [G, f]
      linear_combination 2 * (Real.exp (-lam b σ n * t) * a n) *
        (Real.sin (n * Real.pi * y) * Real.sin (k * Real.pi * y)) * this
    rwa [e] at h
  obtain ⟨u, hu, hb⟩ := term_bound (b := b) hσ ha (half_pos ht) 1
  have hs : Summable (fun n => 2 * (Real.exp (-lam b σ n * t) * |a n|)) := by
    refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hu)
    have := hb n (t, 0) ⟨by simp only [mem_Ioi]; linarith, by simp⟩
    rw [norm_term] at this
    simpa [mul_comm] using this
  have hc : ∀ n, Continuous (f n) := fun n => by simp only [f]; fun_prop
  have hfb : ∀ n y, ‖f n y‖ ≤ 2 * (Real.exp (-lam b σ n * t) * |a n|) := by
    intro n y
    simp only [f]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_two, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_one₀ (Real.abs_sin_le_one (n * Real.pi * y)) (abs_nonneg _)
      (Real.abs_sin_le_one (k * Real.pi * y))
    calc _ ≤ 2 * (Real.exp (-lam b σ n * t) * |a n|) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := f) (f := fun y => G b σ k y * U b σ a t y)
    (fun n _ => 2 * (Real.exp (-lam b σ n * t) * |a n|))
    (fun n => (hc n).aestronglyMeasurable) (fun n => Eventually.of_forall (hfb n))
    (Eventually.of_forall fun _ => hs) (integrable_const _) (Eventually.of_forall hf)
  have hk : ∀ n, ∫ y in Ioo (0 : ℝ) 1, f n y = if n = k then Real.exp (-lam b σ k * t) * a k else 0 := by
    intro n
    rw [hint]
    simp only [f]
    rw [intervalIntegral.integral_const_mul]
    rcases eq_or_ne k 0 with rfl | hk0
    · split_ifs with h
      · subst h; simp [h0]
      · simp
    · rw [int_sin_sin n k hk0]
      split_ifs with h
      · subst h; ring
      · simp
  simp only [hk] at key
  exact key.unique (hasSum_ite_eq k _)

lemma identify {b σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} (ha : Poly (fun n => (a n : ℂ)))
    {t : ℝ} (ht : 0 < t) (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : ℝ) 1)ᶜ = 0)
    (hm : ∀ n : ℕ, ∫ y, G b σ n y ∂μ = Real.exp (-lam b σ n * t) * a n) :
    (∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ U b σ a t y) ∧
      μ = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun y => ENNReal.ofReal (U b σ a t y)) := by
  have h0 : a 0 = 0 := by
    have := hm 0
    have e : G b σ 0 = fun _ => 0 := by funext y; simp [G]
    rw [e] at this
    simpa using this.symm
  set I := Ioo (0 : ℝ) 1
  set ν := volume.restrict I
  have hU := continuous_U (b := b) hσ ha ht
  set u := U b σ a t
  have hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f ν := fun f hf =>
    (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have hfin : ∀ f : ℝ → ℝ, Continuous f →
      IsFiniteMeasure (ν.withDensity (fun y => ENNReal.ofReal (f y))) := fun f hf =>
    isFiniteMeasure_withDensity_ofReal (hi f hf).2
  have := hfin u hU
  have := hfin (fun y => -u y) hU.neg
  have hc : ∀ f : ℝ → ℝ, (ν.withDensity (fun y => ENNReal.ofReal (f y))) Iᶜ = 0 := fun f => by
    apply withDensity_absolutelyContinuous
    change volume.restrict I Iᶜ = 0
    rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  have hG : ∀ (γ : Measure ℝ) [IsFiniteMeasure γ], γ Iᶜ = 0 → ∀ n, Integrable (G b σ n) γ :=
    fun γ _ hγ n => by
      refine (integrable_const (Real.exp |b / σ ^ 2|)).mono' (continuous_G b σ n).aestronglyMeasurable ?_
      have : ∀ᵐ y ∂γ, y ∈ I := hγ
      filter_upwards [this] with y hy using abs_G_le b σ n hy
  have hw : ∀ f : ℝ → ℝ, Continuous f → ∀ n,
      ∫ y, G b σ n y ∂(ν.withDensity (fun y => ENNReal.ofReal (f y))) = ∫ y, max (f y) 0 * G b σ n y ∂ν := by
    intro f hf n
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
    rfl
  have key : μ + ν.withDensity (fun y => ENNReal.ofReal (-u y))
      = ν.withDensity (fun y => ENNReal.ofReal (u y)) := by
    have hsum : (μ + ν.withDensity (fun y => ENNReal.ofReal (-u y))) Iᶜ = 0 := by
      rw [Measure.add_apply, hμ, hc, add_zero]
    refine weighted_sine_ext hsum (hc _) (-(b / σ ^ 2)) ?_
    · intro n
      change ∫ y, G b σ n y ∂_ = ∫ y, G b σ n y ∂_
      rw [integral_add_measure (hG μ hμ n) (hG _ (hc _) n), hm, hw (fun y => -u y) hU.neg, hw _ hU,
        ← U_moment hσ ha h0 ht n, ← eq_sub_iff_add_eq, ← integral_sub]
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change G b σ n y * u y = max (u y) 0 * G b σ n y - max (-u y) 0 * G b σ n y
        rcases le_total (u y) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -u y)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith : -u y ≤ 0)]; ring
      · exact hi _ ((hU.max continuous_const).mul (continuous_G b σ n))
      · exact hi _ ((hU.neg.max continuous_const).mul (continuous_G b σ n))
  have hneg : ν {y | u y < 0} = 0 := by
    have hS : MeasurableSet {y | u y < 0} := (isOpen_lt hU continuous_const).measurableSet
    have h1 := DFunLike.congr_fun key {y | u y < 0}
    rw [Measure.add_apply, withDensity_apply _ hS, withDensity_apply _ hS] at h1
    have h2 : ∫⁻ y in {y | u y < 0}, ENNReal.ofReal (u y) ∂ν = 0 := by
      rw [setLIntegral_congr_fun hS (g := fun _ => 0)
        (fun y hy => ENNReal.ofReal_of_nonpos (le_of_lt hy))]
      simp
    rw [h2] at h1
    have h3 := (add_eq_zero.1 h1).2
    rw [lintegral_eq_zero_iff (by fun_prop)] at h3
    have h4 : ∀ᵐ y ∂(ν.restrict {y | u y < 0}), False := by
      filter_upwards [h3, ae_restrict_mem hS] with y hy hy2
      have : ENNReal.ofReal (-u y) = 0 := hy
      rw [ENNReal.ofReal_eq_zero] at this
      have h5 : u y < 0 := hy2
      linarith
    have h5 : ν.restrict {y | u y < 0} = 0 := by
      rw [← ae_eq_bot]; exact Filter.eventually_false_iff_eq_bot.1 h4
    exact Measure.restrict_eq_zero.1 h5
  have hpos : ∀ y ∈ I, 0 ≤ u y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hy2⟩ := hcon
    have hO : IsOpen ({y | u y < 0} ∩ I) := (isOpen_lt hU continuous_const).inter isOpen_Ioo
    have := hO.measure_pos volume ⟨y, hy2, hy⟩
    rw [Measure.restrict_apply (isOpen_lt hU continuous_const).measurableSet] at hneg
    exact this.ne' hneg
  refine ⟨hpos, ?_⟩
  rw [← key]
  have : ν.withDensity (fun y => ENNReal.ofReal (-u y)) = 0 := by
    rw [withDensity_eq_zero_iff (by fun_prop)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact ENNReal.ofReal_of_nonpos (by linarith [hpos y hy])
  rw [this, add_zero]

end OMA.Aux285378c2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open OMA.S_mo_285378_c2

namespace OMA.Aux285378c2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {x : Ω → ℝ} {b σ : ℝ}

/-- a Brownian motion with everywhere continuous measurable paths, independent of `x` -/
structure Good (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ) : Prop where
  hW : ∀ t, Measurable (W t)
  cont : ∀ ω, Continuous fun t => W t ω
  zero : ∀ ω, W 0 ω = 0
  hx : Measurable x
  bm : IsPreBrownianReal W P
  ind : IndepFun x (fun ω t => W t ω) P

lemma indep3 {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {f : Ω → A} {g : Ω → B} {h : Ω → C} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (h1 : IndepFun f (fun ω => (g ω, h ω)) P) (h2 : IndepFun g h P) :
    IndepFun (fun ω => (f ω, g ω)) h P := by
  have := Measure.isProbabilityMeasure_map (μ := P) hf.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P) hg.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P) hh.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable (hg.prodMk hh).aemeasurable] at h1
  have h3 : IndepFun f g P := by
    have := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable (hg.prodMk hh).aemeasurable).2 h1
    exact this.comp (φ := id) (ψ := Prod.fst) measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable] at h2
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable] at h3
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.prodMk hg).aemeasurable hh.aemeasurable, h3]
  have e := (measurePreserving_prodAssoc (P.map f) (P.map g) (P.map h)).symm.map_eq
  rw [← e, ← h2, ← h1, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    (hf.prodMk (hg.prodMk hh))]
  rfl

/-- the past at time `s` -/
def past (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ × (Iic s → ℝ) :=
  (x ω, fun u => W u ω)

omit [IsProbabilityMeasure P] in
lemma Good.meas_past (h : Good P W x) (s : ℝ≥0) : Measurable (past W x s) :=
  h.hx.prodMk (measurable_pi_lambda _ fun u => h.hW u)

omit [IsProbabilityMeasure P] in
lemma Good.meas_X (h : Good P W x) (s : ℝ≥0) : Measurable (X b σ W x s) :=
  (h.hx.add_const _).add ((h.hW s).const_mul _)

lemma Good.indep_past (h : Good P W x) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (past W x s) (fun ω => W t ω - W s ω) P := by
  apply indep3 h.hx (measurable_pi_lambda _ fun u : Iic s => h.hW u) ((h.hW t).sub (h.hW s))
  · exact h.ind.comp (φ := id)
      (ψ := fun f : ℝ≥0 → ℝ => ((fun u : Iic s => f u), f t - f s)) measurable_id (by fun_prop)
  · have hev : Measurable (fun f : ℝ≥0 → ℝ => f (t - s)) := measurable_pi_apply (t - s)
    have := (h.bm.indepFun_shift s).symm.comp (φ := id) measurable_id hev
    have e : W t - W s
        = (fun f : ℝ≥0 → ℝ => f (t - s)) ∘ fun ω u => W (s + u) ω - W s ω := by
      funext ω
      change W t ω - W s ω = W (s + (t - s)) ω - W s ω
      rw [add_tsub_cancel_of_le hst]
    rw [e]
    exact this

omit [IsProbabilityMeasure P] in
lemma Good.law_incr (h : Good P W x) {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun ω => W t ω - W s ω) = gaussianReal 0 (t - s) := by
  have := (h.bm.hasLaw_sub t s).map_eq
  change P.map (W t - W s) = _
  rw [this]
  congr 1
  ext
  rw [NNReal.coe_sub hst, coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))]
  rfl

lemma Good.mart (h : Good P W x) {s t : ℝ≥0} (hst : s ≤ t) {S : Set (ℝ × (Iic s → ℝ))}
    (hS : MeasurableSet S) (w : ℂ) :
    ∫ ω in past W x s ⁻¹' S, Complex.exp (w * X b σ W x t ω) ∂P =
      Complex.exp (((t : ℝ) - (s : ℝ) : ℝ) * (b * w + σ ^ 2 * w ^ 2 / 2)) *
        ∫ ω in past W x s ⁻¹' S, Complex.exp (w * X b σ W x s ω) ∂P := by
  have hA := h.meas_past s hS
  rw [← integral_indicator hA, ← integral_indicator hA]
  let f : ℝ × (Iic s → ℝ) → ℂ :=
    S.indicator fun p => Complex.exp (w * ((p.1 + b * (s : ℝ) + σ * p.2 ⟨s, le_refl s⟩ : ℝ) : ℂ))
  let g : ℝ → ℂ := fun v => Complex.exp (w * ((b * ((t : ℝ) - s) + σ * v : ℝ) : ℂ))
  have hf : Measurable f := Measurable.indicator (by fun_prop) hS
  have hg : Measurable g := by fun_prop
  have hV : Measurable (fun ω => W t ω - W s ω) := (h.hW t).sub (h.hW s)
  have hi := (h.indep_past hst).comp hf hg
  have e1 : (past W x s ⁻¹' S).indicator (fun ω => Complex.exp (w * X b σ W x t ω))
      = fun ω => (f ∘ past W x s) ω * (g ∘ fun ω => W t ω - W s ω) ω := by
    funext ω
    by_cases hω : past W x s ω ∈ S
    · rw [indicator_of_mem (by exact hω)]
      simp only [Function.comp, f, g, indicator_of_mem hω]
      rw [← Complex.exp_add]
      congr 1
      simp only [X, past]
      push_cast
      ring
    · rw [indicator_of_notMem (by exact hω)]
      simp only [Function.comp, f, indicator_of_notMem hω, zero_mul]
  have e2 : (past W x s ⁻¹' S).indicator (fun ω => Complex.exp (w * X b σ W x s ω))
      = f ∘ past W x s := by
    funext ω
    by_cases hω : past W x s ω ∈ S
    · rw [indicator_of_mem (by exact hω)]
      simp only [Function.comp, f, indicator_of_mem hω]
      rfl
    · rw [indicator_of_notMem (by exact hω)]
      simp only [Function.comp, f, indicator_of_notMem hω]
  rw [e1, e2, hi.integral_fun_mul_eq_mul_integral
    (hf.comp (h.meas_past s)).aestronglyMeasurable (hg.comp hV).aestronglyMeasurable, mul_comm]
  congr 1
  have law := h.law_incr hst
  have hc := complexMGF_gaussianReal law (w * σ)
  have e3 : (g ∘ fun ω => W t ω - W s ω) = fun ω =>
      Complex.exp (w * (b * ((t : ℝ) - s))) * Complex.exp (w * σ * ((W t ω - W s ω : ℝ) : ℂ)) := by
    funext ω
    simp only [Function.comp, g]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e3, integral_const_mul]
  unfold complexMGF at hc
  rw [hc, ← Complex.exp_add]
  congr 1
  have : (((t - s : ℝ≥0) : ℝ) : ℂ) = (t : ℂ) - (s : ℂ) := by
    rw [NNReal.coe_sub hst]; push_cast; rfl
  rw [this]
  push_cast
  ring

/-- starting point inside -/
def Gs (x : Ω → ℝ) : Set Ω := {ω | x ω ∈ Ioo (0 : ℝ) 1}

omit [IsProbabilityMeasure P] in
lemma Good.meas_G (h : Good P W x) : MeasurableSet (Gs x) := h.hx measurableSet_Ioo

omit [IsProbabilityMeasure P] in
lemma Good.int_exp (h : Good P W x) (t : ℝ≥0) (r : ℝ) :
    IntegrableOn (fun ω => Real.exp (r * X b σ W x t ω)) (Gs x) P := by
  have h1 : Integrable (fun ω => Real.exp ((r * σ) * W t ω)) P := by
    have := (integrable_exp_mul_gaussianReal (μ := 0) (v := t) (r * σ))
    rw [← (h.bm.hasLaw_eval t).map_eq] at this
    exact this.comp_measurable (h.hW t)
  have h2 := (h1.const_mul (Real.exp (|r| + r * (b * t)))).integrableOn (s := Gs x)
  refine Integrable.mono' h2 ((Real.measurable_exp.comp ((h.meas_X t).const_mul r)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem h.meas_G] with ω hω
  have hω' : x ω ∈ Ioo (0 : ℝ) 1 := hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  unfold X
  have : r * x ω ≤ |r| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_pos hω'.1]
    nlinarith [abs_nonneg r, hω'.2]
  nlinarith

noncomputable def E2 (b σ : ℝ) (y : ℝ) : ℝ := Real.exp (-(2 * (b / σ ^ 2)) * y)

lemma G_eq_im (b σ : ℝ) (n : ℕ) (y : ℝ) :
    G b σ n y = (Complex.exp ((((-(b / σ ^ 2) : ℝ) : ℂ) + ((n * Real.pi : ℝ) : ℂ) * Complex.I) * (y : ℂ))).im := by
  have e : (((-(b / σ ^ 2) : ℝ) : ℂ) + ((n * Real.pi : ℝ) : ℂ) * Complex.I) * (y : ℂ)
      = ((-(b / σ ^ 2) * y : ℝ) : ℂ) + ((n * Real.pi * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.exp_add, ← Complex.ofReal_exp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rfl

lemma norm_exp_w (b σ : ℝ) (n : ℕ) (y : ℝ) :
    ‖Complex.exp ((((-(b / σ ^ 2) : ℝ) : ℂ) + ((n * Real.pi : ℝ) : ℂ) * Complex.I) * (y : ℂ))‖
      = Real.exp (-(b / σ ^ 2) * y) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

omit [IsProbabilityMeasure P] in
lemma Good.int_cexp (h : Good P W x) (t : ℝ≥0) (n : ℕ) :
    IntegrableOn (fun ω => Complex.exp ((((-(b / σ ^ 2) : ℝ) : ℂ) + ((n * Real.pi : ℝ) : ℂ) * Complex.I)
      * (X b σ W x t ω : ℂ))) (Gs x) P := by
  refine Integrable.mono' (h.int_exp (b := b) (σ := σ) t (-(b / σ ^ 2))) ?_ (Eventually.of_forall fun ω =>
    (norm_exp_w b σ n _).le)
  have := h.meas_X (b := b) (σ := σ) t
  exact (by fun_prop : Measurable _).aestronglyMeasurable

omit [IsProbabilityMeasure P] in
lemma Good.int_G (h : Good P W x) (t : ℝ≥0) (n : ℕ) :
    IntegrableOn (fun ω => G b σ n (X b σ W x t ω)) (Gs x) P := by
  have := (h.int_cexp (b := b) (σ := σ) t n).im
  simp only [G_eq_im]
  exact this

lemma Good.mart_G (h : Good P W x) (hσ : 0 < σ) {s t : ℝ≥0} (hst : s ≤ t) {S : Set (ℝ × (Iic s → ℝ))}
    (hS : MeasurableSet S) (hSG : past W x s ⁻¹' S ⊆ Gs x) (n : ℕ) :
    ∫ ω in past W x s ⁻¹' S, G b σ n (X b σ W x t ω) ∂P =
      Real.exp (-lam b σ n * ((t : ℝ) - s)) *
        ∫ ω in past W x s ⁻¹' S, G b σ n (X b σ W x s ω) ∂P := by
  have hm := h.mart (b := b) (σ := σ) hst hS
    (((-(b / σ ^ 2) : ℝ) : ℂ) + ((n * Real.pi : ℝ) : ℂ) * Complex.I)
  have e : (b : ℂ) * (((-(b / σ ^ 2) : ℝ) : ℂ) + ((n * Real.pi : ℝ) : ℂ) * Complex.I)
      + σ ^ 2 * (((-(b / σ ^ 2) : ℝ) : ℂ) + ((n * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2 / 2
      = ((-lam b σ n : ℝ) : ℂ) := by
    have : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    unfold lam
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [e, ← Complex.ofReal_mul, ← Complex.ofReal_exp] at hm
  have h1 := congrArg Complex.im hm
  rw [Complex.im_ofReal_mul] at h1
  have im_int : ∀ r : ℝ≥0, (∫ ω in past W x s ⁻¹' S, Complex.exp ((((-(b / σ ^ 2) : ℝ) : ℂ)
      + ((n * Real.pi : ℝ) : ℂ) * Complex.I) * (X b σ W x r ω : ℂ)) ∂P).im
      = ∫ ω in past W x s ⁻¹' S, G b σ n (X b σ W x r ω) ∂P := fun r => by
    simp only [G_eq_im]
    exact (integral_im ((h.int_cexp (b := b) (σ := σ) r n).mono_set hSG)).symm
  rw [im_int, im_int] at h1
  rw [h1, mul_comm (-lam b σ n)]

lemma Good.mart_E2 (h : Good P W x) (hσ : 0 < σ) {s t : ℝ≥0} (hst : s ≤ t) {S : Set (ℝ × (Iic s → ℝ))}
    (hS : MeasurableSet S) :
    ∫ ω in past W x s ⁻¹' S, E2 b σ (X b σ W x t ω) ∂P =
        ∫ ω in past W x s ⁻¹' S, E2 b σ (X b σ W x s ω) ∂P := by
  have hm := h.mart (b := b) (σ := σ) hst hS ((-(2 * (b / σ ^ 2)) : ℝ) : ℂ)
  have e : (b : ℂ) * ((-(2 * (b / σ ^ 2)) : ℝ) : ℂ)
      + σ ^ 2 * ((-(2 * (b / σ ^ 2)) : ℝ) : ℂ) ^ 2 / 2 = 0 := by
    have : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    push_cast
    field_simp
    ring
  rw [e, mul_zero, Complex.exp_zero, one_mul] at hm
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp] at hm
  rw [integral_complex_ofReal, integral_complex_ofReal] at hm
  exact_mod_cast hm

end OMA.Aux285378c2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open OMA.S_mo_285378_c2

namespace OMA.Aux285378c2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {x : Ω → ℝ} {b σ : ℝ}

/-- started inside and already left `(0,1)` at time `s` -/
def Hs (b σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ) (s : ℝ≥0) : Set Ω :=
  {ω | x ω ∈ Ioo (0 : ℝ) 1 ∧ ∃ u ≤ s, X b σ W x u ω ∉ Ioo (0 : ℝ) 1}

omit [IsProbabilityMeasure P] in
lemma Good.cont_X (h : Good P W x) (ω : Ω) : Continuous fun t => X b σ W x t ω := by
  have := h.cont ω
  unfold X
  fun_prop

omit [IsProbabilityMeasure P] in
lemma Good.X_zero (h : Good P W x) (ω : Ω) : X b σ W x 0 ω = x ω := by
  simp [X, h.zero ω]

omit [IsProbabilityMeasure P] in
lemma Good.Hs_past (h : Good P W x) (s : ℝ≥0) :
    ∃ S : Set (ℝ × (Iic s → ℝ)), MeasurableSet S ∧ past W x s ⁻¹' S = Hs b σ W x s := by
  have : Nonempty (Iic s) := ⟨⟨s, le_refl s⟩⟩
  let d := TopologicalSpace.denseSeq (Iic s)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let ψ : Iic s → ℝ × (Iic s → ℝ) → ℝ := fun u p => p.1 + b * ((u : ℝ≥0) : ℝ) + σ * p.2 u
  have hψ : ∀ u, Measurable (ψ u) := fun u => by fun_prop
  let Q : Set (ℝ × (Iic s → ℝ)) :=
    ⋃ k : ℕ, ⋂ m : ℕ, {p | 1 / ((k : ℝ) + 1) ≤ min (ψ (d m) p) (1 - ψ (d m) p)}
  have hQ : MeasurableSet Q := MeasurableSet.iUnion fun k => MeasurableSet.iInter fun m =>
    measurableSet_le measurable_const ((hψ _).min (measurable_const.sub (hψ _)))
  refine ⟨(Prod.fst ⁻¹' Ioo (0 : ℝ) 1) \ Q, (measurable_fst measurableSet_Ioo).diff hQ, ?_⟩
  ext ω
  have key : past W x s ω ∈ Q ↔ ∀ u ≤ s, X b σ W x u ω ∈ Ioo (0 : ℝ) 1 := by
    let φ : ℝ≥0 → ℝ := fun u => min (X b σ W x u ω) (1 - X b σ W x u ω)
    have hφ : Continuous φ := (h.cont_X ω).min (continuous_const.sub (h.cont_X ω))
    have h1 : past W x s ω ∈ Q ↔ ∃ k : ℕ, ∀ m, 1 / ((k : ℝ) + 1) ≤ φ (d m) := by
      simp only [Q, mem_iUnion, mem_iInter, mem_ofPred_eq]
      rfl
    have h2 : ∀ u, 0 < φ u ↔ X b σ W x u ω ∈ Ioo (0 : ℝ) 1 := fun u => by
      simp only [φ, lt_min_iff, mem_Ioo, sub_pos]
    rw [h1]
    constructor
    · rintro ⟨k, hk⟩ u hu
      rw [← h2]
      have hcl : IsClosed {v : Iic s | 1 / ((k : ℝ) + 1) ≤ φ v} :=
        isClosed_le continuous_const (hφ.comp continuous_subtype_val)
      have h3 := hcl.closure_subset_iff.2 (show range d ⊆ _ by rintro _ ⟨m, rfl⟩; exact hk m)
      have h4 : 1 / ((k : ℝ) + 1) ≤ φ u := h3 (hd.closure_range ▸ mem_univ (⟨u, hu⟩ : Iic s))
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro hall
      have hcomp : IsCompact (Iic s) := by
        rw [← Icc_bot]; exact isCompact_Icc
      obtain ⟨v, hv, hmin⟩ := hcomp.exists_isMinOn ⟨s, le_refl s⟩ hφ.continuousOn
      have hpos : 0 < φ v := (h2 v).2 (hall v hv)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact ⟨k, fun m => hk.le.trans (hmin (d m).2)⟩
  rw [mem_preimage, Set.mem_sdiff, key]
  refine and_congr Iff.rfl ?_
  push Not
  rfl

omit [IsProbabilityMeasure P] in
lemma Good.Hs_diff_past (h : Good P W x) {r s : ℝ≥0} (hrs : r ≤ s) :
    ∃ S : Set (ℝ × (Iic s → ℝ)), MeasurableSet S ∧
      past W x s ⁻¹' S = Hs b σ W x s \ Hs b σ W x r := by
  obtain ⟨S1, hS1, e1⟩ := h.Hs_past (b := b) (σ := σ) s
  obtain ⟨S2, hS2, e2⟩ := h.Hs_past (b := b) (σ := σ) r
  let q : ℝ × (Iic s → ℝ) → ℝ × (Iic r → ℝ) := fun p => (p.1, fun u => p.2 ⟨u, u.2.trans hrs⟩)
  have hq : Measurable q := by fun_prop
  refine ⟨S1 \ q ⁻¹' S2, hS1.diff (hq hS2), ?_⟩
  rw [preimage_sdiff, e1, ← e2]
  congr 1

omit [IsProbabilityMeasure P] in
lemma Good.meas_Hs (h : Good P W x) (s : ℝ≥0) : MeasurableSet (Hs b σ W x s) := by
  obtain ⟨S, hS, e⟩ := h.Hs_past (b := b) (σ := σ) s
  rw [← e]
  exact h.meas_past s hS

omit [MeasurableSpace Ω] in
lemma Hs_sub (s : ℝ≥0) : Hs b σ W x s ⊆ Gs x := fun _ h => h.1

omit [MeasurableSpace Ω] in
lemma Hs_mono : Monotone (Hs b σ W x) := fun _ _ hst _ h =>
  ⟨h.1, h.2.imp fun _ hu => ⟨hu.1.trans hst, hu.2⟩⟩

omit [IsProbabilityMeasure P] in
lemma Good.Hs_zero (h : Good P W x) : Hs b σ W x 0 = ∅ := by
  ext ω
  simp only [Hs, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨h1, u, hu, h2⟩
  rw [nonpos_iff_eq_zero.1 hu, h.X_zero] at h2
  exact h2 h1

omit [IsProbabilityMeasure P] in
/-- the first exit, for a path started inside -/
lemma Good.first (h : Good P W x) {ω : Ω} (hx : x ω ∈ Ioo (0 : ℝ) 1)
    (he : ∃ u, X b σ W x u ω ∉ Ioo (0 : ℝ) 1) :
    ∃ T0 : ℝ≥0, 0 < T0 ∧ (X b σ W x T0 ω = 0 ∨ X b σ W x T0 ω = 1) ∧
      (∀ u < T0, X b σ W x u ω ∈ Ioo (0 : ℝ) 1) := by
  let C : Set ℝ≥0 := {u | X b σ W x u ω ∉ Ioo (0 : ℝ) 1}
  have hC : IsClosed C := isOpen_Ioo.isClosed_compl.preimage (h.cont_X ω)
  have hm : sInf C ∈ C := hC.csInf_mem he (OrderBot.bddBelow C)
  have hlt : ∀ u < sInf C, X b σ W x u ω ∈ Ioo (0 : ℝ) 1 := fun u hu => by
    by_contra hc
    exact notMem_of_lt_csInf hu (OrderBot.bddBelow C) hc
  have hpos : 0 < sInf C := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0] at hm
    exact hm (by rw [h.X_zero]; exact hx)
  refine ⟨sInf C, hpos, ?_, hlt⟩
  have hcl : X b σ W x (sInf C) ω ∈ Icc (0 : ℝ) 1 := by
    have h1 : sInf C ∈ closure (Iio (sInf C)) := by
      rw [closure_Iio' (show (Iio (sInf C)).Nonempty from ⟨0, hpos⟩)]; exact le_refl (sInf C)
    exact closure_minimal (fun u hu => Ioo_subset_Icc_self (hlt u hu) :
      Iio (sInf C) ⊆ (fun t => X b σ W x t ω) ⁻¹' Icc 0 1) (isClosed_Icc.preimage (h.cont_X ω)) h1
  have hn : X b σ W x (sInf C) ω ∉ Ioo (0 : ℝ) 1 := hm
  by_contra hcon
  push Not at hcon
  exact hn ⟨lt_of_le_of_ne hcl.1 (Ne.symm hcon.1), lt_of_le_of_ne hcl.2 hcon.2⟩

lemma G_end (b σ : ℝ) (n : ℕ) {y : ℝ} (hy : y = 0 ∨ y = 1) : G b σ n y = 0 := by
  rcases hy with rfl | rfl <;> simp [G, Real.sin_nat_mul_pi]

lemma G_sq_le (b σ : ℝ) (n : ℕ) (y : ℝ) : |G b σ n y| ^ 2 ≤ E2 b σ y := by
  unfold G E2
  rw [sq_abs, mul_pow, ← Real.exp_nat_mul]
  have h1 : Real.sin (n * Real.pi * y) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  calc _ ≤ Real.exp (((2 : ℕ) : ℝ) * (-(b / σ ^ 2) * y)) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by rw [mul_one]; congr 1; push_cast; ring

noncomputable def grid (t : ℝ≥0) (N j : ℕ) : ℝ≥0 := t * j / (N + 1)

lemma grid_mono (t : ℝ≥0) (N : ℕ) : Monotone (grid t N) := fun i j hij => by
  unfold grid
  gcongr

lemma grid_last (t : ℝ≥0) (N : ℕ) : grid t N (N + 1) = t := by
  unfold grid
  push_cast
  field_simp

lemma grid_zero (t : ℝ≥0) (N : ℕ) : grid t N 0 = 0 := by simp [grid]

lemma grid_succ (t : ℝ≥0) (N j : ℕ) : grid t N (j + 1) = grid t N j + t / (N + 1) := by
  unfold grid
  push_cast
  ring

omit [IsProbabilityMeasure P] in
lemma integral_telescope (H : ℕ → Set Ω) (hH : ∀ j, MeasurableSet (H j)) (hmono : Monotone H)
    (h0 : H 0 = ∅) (M : ℕ) (f : Ω → ℝ) (hf : IntegrableOn f (H M) P) :
    ∑ j ∈ Finset.range M, ∫ ω in H (j + 1) \ H j, f ω ∂P = ∫ ω in H M, f ω ∂P := by
  have : ∀ j ∈ Finset.range M, ∫ ω in H (j + 1) \ H j, f ω ∂P
      = ∫ ω in H (j + 1), f ω ∂P - ∫ ω in H j, f ω ∂P := fun j hj => by
    have hj' : j + 1 ≤ M := Finset.mem_range.1 hj
    exact setIntegral_sdiff (hH j) (hf.mono_set (hmono hj')) (hmono (Nat.le_succ j))
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun j => ∫ ω in H j, f ω ∂P), h0]
  simp

omit [MeasurableSpace Ω] in
lemma indicator_telescope (H : ℕ → Set Ω) (hmono : Monotone H) (M : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range M, (H (j + 1) \ H j).indicator (fun _ => (1 : ℝ)) ω ≤ 1 := by
  have : ∀ j, (H (j + 1) \ H j).indicator (fun _ => (1 : ℝ)) ω
      = (H (j + 1)).indicator (fun _ => (1 : ℝ)) ω - (H j).indicator (fun _ => (1 : ℝ)) ω := fun j => by
    rw [indicator_sdiff (hmono (Nat.le_succ j))]; rfl
  simp only [this]
  rw [Finset.sum_range_sub (fun j => (H j).indicator (fun _ => (1 : ℝ)) ω)]
  have h1 : (H M).indicator (fun _ => (1 : ℝ)) ω ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) ω
  have h2 : 0 ≤ (H 0).indicator (fun _ => (1 : ℝ)) ω := indicator_nonneg (fun _ _ => zero_le_one) ω
  linarith

omit [IsProbabilityMeasure P] in
lemma Good.meas_GX (h : Good P W x) (n : ℕ) (s : ℝ≥0) :
    Measurable fun ω => G b σ n (X b σ W x s ω) :=
  (continuous_G b σ n).measurable.comp (h.meas_X s)

/-- exits are seen at the next grid time: the value of `ψ` there tends to its value `0` at the end points -/
lemma Good.grid_lim (h : Good P W x) (t : ℝ≥0) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {R : ℝ}
    (h0 : ∀ y, 0 ≤ ψ y) (hR : ∀ y, ψ y ≤ R) (he : ∀ y, y = 0 ∨ y = 1 → ψ y = 0) :
    Tendsto (fun N : ℕ => ∫ ω, ∑ j ∈ Finset.range (N + 1),
      (Hs b σ W x (grid t N (j + 1)) \ Hs b σ W x (grid t N j)).indicator
        (fun ω => ψ (X b σ W x (grid t N (j + 1)) ω)) ω ∂P) atTop (𝓝 0) := by
  have hR0 : 0 ≤ R := (h0 0).trans (hR 0)
  set H : ℕ → ℕ → Set Ω := fun N j => Hs b σ W x (grid t N j) with hHdef
  have hHm : ∀ N j, MeasurableSet (H N j) := fun N j => h.meas_Hs _
  have hHmono : ∀ N, Monotone (H N) := fun N => Hs_mono.comp (grid_mono t N)
  have hle : ∀ N, ∀ j ∈ Finset.range (N + 1), grid t N (j + 1) ≤ t := fun N j hj => by
    conv_rhs => rw [← grid_last t N]
    exact grid_mono t N (Finset.mem_range.1 hj)
  let k : ℕ → Ω → ℝ := fun N ω => ∑ j ∈ Finset.range (N + 1),
    (H N (j + 1) \ H N j).indicator (fun ω => ψ (X b σ W x (grid t N (j + 1)) ω)) ω
  have hkm : ∀ N j, Measurable fun ω => ψ (X b σ W x (grid t N (j + 1)) ω) := fun N j =>
    hψ.measurable.comp (h.meas_X _)
  have hk0 : ∀ N ω, 0 ≤ k N ω := fun N ω =>
    Finset.sum_nonneg fun j _ => indicator_nonneg (fun ω _ => h0 _) ω
  have hkle : ∀ N ω (ε : ℝ), 0 ≤ ε → (∀ j, ω ∈ H N (j + 1) \ H N j →
      ψ (X b σ W x (grid t N (j + 1)) ω) ≤ ε) → k N ω ≤ ε := by
    intro N ω ε hε hj
    have : k N ω ≤ ∑ j ∈ Finset.range (N + 1),
        ε * (H N (j + 1) \ H N j).indicator (fun _ => (1 : ℝ)) ω := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hω : ω ∈ H N (j + 1) \ H N j
      · rw [indicator_of_mem hω, indicator_of_mem hω, mul_one]; exact hj j hω
      · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
    rw [← Finset.mul_sum] at this
    have h2 := indicator_telescope (H N) (hHmono N) (N + 1) ω
    nlinarith
  change Tendsto (fun N => ∫ ω, k N ω ∂P) atTop (𝓝 0)
  have : Tendsto (fun N => ∫ ω, k N ω ∂P) atTop (𝓝 (∫ ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => R) (fun N => ?_) (integrable_const R)
      (fun N => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_fun_sum _ fun j _ => (hkm N j).indicator
        ((hHm N _).diff (hHm N _))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hk0 N ω)]
      exact hkle N ω R hR0 fun j _ => hR _
    · by_cases hω : ω ∈ Hs b σ W x t
      · obtain ⟨T0, hT0, hend, hin⟩ := h.first hω.1 (hω.2.imp fun _ h => h.2)
        have hc : ContinuousAt (fun s => ψ (X b σ W x s ω)) T0 :=
          (hψ.comp (h.cont_X ω)).continuousAt
        rw [Metric.tendsto_atTop]
        intro ε hε
        rw [Metric.continuousAt_iff] at hc
        obtain ⟨δ, hδ, hc⟩ := hc (ε / 2) (half_pos hε)
        obtain ⟨M, hM⟩ := exists_nat_gt ((t : ℝ) / δ)
        refine ⟨M, fun N hN => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hk0 N ω)]
        refine lt_of_le_of_lt (hkle N ω (ε / 2) (half_pos hε).le fun j hj => ?_) (half_lt_self hε)
        obtain ⟨⟨_, u, hu, hu2⟩, hj2⟩ := hj
        have h1 : T0 ≤ grid t N (j + 1) := by
          by_contra hcon
          exact hu2 (hin u (hu.trans_lt (not_le.1 hcon)))
        have h2 : grid t N j < T0 := by
          by_contra hcon
          refine hj2 ⟨hω.1, T0, not_lt.1 hcon, ?_⟩
          rcases hend with e | e <;> rw [e] <;> simp
        have h3 := hc (x := grid t N (j + 1)) (by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h1))]
          have e := congrArg NNReal.toReal (grid_succ t N j)
          push_cast at e
          have h4 : (grid t N j : ℝ) < T0 := by exact_mod_cast h2
          have h5 : (t : ℝ) / (N + 1) < δ := by
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ hδ] at hM
            have : (M : ℝ) ≤ N := by exact_mod_cast hN
            nlinarith
          linarith)
        rw [he _ hend, Real.dist_eq, sub_zero] at h3
        exact (le_abs_self _).trans h3.le
      · have : ∀ N, k N ω = 0 := fun N => by
          refine Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun hc => hω ?_) _
          exact Hs_mono (hle N j hj) hc.1
        simp only [this]
        exact tendsto_const_nhds
  simpa using this

lemma Good.stopped (h : Good P W x) (hσ : 0 < σ) (t : ℝ≥0) (n : ℕ) :
    ∫ ω in Hs b σ W x t, G b σ n (X b σ W x t ω) ∂P = 0 := by
  set H : ℕ → ℕ → Set Ω := fun N j => Hs b σ W x (grid t N j) with hHdef
  have hHm : ∀ N j, MeasurableSet (H N j) := fun N j => h.meas_Hs _
  have hHmono : ∀ N, Monotone (H N) := fun N => Hs_mono.comp (grid_mono t N)
  have hH0 : ∀ N, H N 0 = ∅ := fun N => by simp only [H, grid_zero, h.Hs_zero]
  have hHl : ∀ N, H N (N + 1) = Hs b σ W x t := fun N => by simp only [H, grid_last]
  have hle : ∀ N, ∀ j ∈ Finset.range (N + 1), grid t N (j + 1) ≤ t := fun N j hj => by
    conv_rhs => rw [← grid_last t N]
    exact grid_mono t N (Finset.mem_range.1 hj)
  have hAG : ∀ N j, H N (j + 1) \ H N j ⊆ Gs x := fun N j => sdiff_subset.trans (Hs_sub _)
  have hApast : ∀ N j, ∃ S : Set (ℝ × (Iic (grid t N (j + 1)) → ℝ)), MeasurableSet S ∧
      past W x (grid t N (j + 1)) ⁻¹' S = H N (j + 1) \ H N j := fun N j =>
    h.Hs_diff_past (grid_mono t N (Nat.le_succ j))
  set C := ∫ ω in Hs b σ W x t, E2 b σ (X b σ W x t ω) ∂P with hC
  have hE2 : ∀ s, IntegrableOn (fun ω => E2 b σ (X b σ W x s ω)) (Gs x) P := fun s => h.int_exp s _
  let k : ℝ → ℕ → Ω → ℝ := fun R N ω => ∑ j ∈ Finset.range (N + 1),
    (H N (j + 1) \ H N j).indicator (fun ω => min |G b σ n (X b σ W x (grid t N (j + 1)) ω)| R) ω
  have hkm : ∀ R N j, Measurable
      fun ω => min |G b σ n (X b σ W x (grid t N (j + 1)) ω)| R := fun R N j =>
    (measurable_norm.comp (h.meas_GX n _)).min measurable_const
  have hki : ∀ R, 0 < R → ∀ N j, IntegrableOn
      (fun ω => min |G b σ n (X b σ W x (grid t N (j + 1)) ω)| R) (H N (j + 1) \ H N j) P :=
    fun R hR N j => (integrable_const R).mono' (hkm R N j).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hR.le)]; exact min_le_right _ _)
  have bound : ∀ R, 0 < R → ∀ N, |∫ ω in Hs b σ W x t, G b σ n (X b σ W x t ω) ∂P|
      ≤ ∫ ω, k R N ω ∂P + C / R := by
    intro R hR N
    have t1 := integral_telescope (P := P) (H N) (hHm N) (hHmono N) (hH0 N) (N + 1)
      (fun ω => G b σ n (X b σ W x t ω)) (by rw [hHl]; exact (h.int_G t n).mono_set (Hs_sub t))
    have t2 := integral_telescope (P := P) (H N) (hHm N) (hHmono N) (hH0 N) (N + 1)
      (fun ω => E2 b σ (X b σ W x t ω)) (by rw [hHl]; exact (hE2 t).mono_set (Hs_sub t))
    rw [hHl] at t1 t2
    rw [← t1, hC, ← t2, Finset.sum_div]
    have t3 : ∫ ω, k R N ω ∂P = ∑ j ∈ Finset.range (N + 1), ∫ ω in H N (j + 1) \ H N j,
        min |G b σ n (X b σ W x (grid t N (j + 1)) ω)| R ∂P := by
      simp only [k]
      rw [integral_finsetSum _ fun j _ => (hki R hR N j).integrable_indicator
        ((hHm N _).diff (hHm N _))]
      exact Finset.sum_congr rfl fun j _ => integral_indicator ((hHm N _).diff (hHm N _))
    rw [t3, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    obtain ⟨S, hS, e⟩ := hApast N j
    have hsub : past W x (grid t N (j + 1)) ⁻¹' S ⊆ Gs x := e ▸ hAG N j
    have m1 := h.mart_G (b := b) hσ (hle N j hj) hS hsub n
    have m2 := h.mart_E2 (b := b) hσ (hle N j hj) hS
    rw [e] at m1 m2
    rw [m1, m2, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-lam b σ n * ((t : ℝ) - grid t N (j + 1))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : 0 ≤ lam b σ n := by unfold lam; positivity
      have h2 : 0 ≤ (t : ℝ) - grid t N (j + 1) := sub_nonneg.2 (by exact_mod_cast hle N j hj)
      nlinarith [mul_nonneg h1 h2]
    have hiE := ((hE2 (grid t N (j + 1))).mono_set (hAG N j)).div_const R
    refine (mul_le_of_le_one_left (abs_nonneg _) hexp).trans ?_
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_div, ← integral_add (hki R hR N j) hiE]
    refine integral_mono ((h.int_G _ n).mono_set (hAG N j)).abs ((hki R hR N j).add hiE) fun ω => ?_
    beta_reduce
    set g := |G b σ n (X b σ W x (grid t N (j + 1)) ω)|
    have hg : g ^ 2 ≤ E2 b σ (X b σ W x (grid t N (j + 1)) ω) := G_sq_le b σ n _
    have hg2 : g ^ 2 / R ≤ E2 b σ (X b σ W x (grid t N (j + 1)) ω) / R := by gcongr
    rcases le_total g R with hgR | hgR
    · rw [min_eq_left hgR]
      have : 0 ≤ g ^ 2 / R := by positivity
      linarith
    · rw [min_eq_right hgR]
      have : g ≤ g ^ 2 / R := by
        rw [le_div_iff₀ hR, sq]
        exact mul_le_mul_of_nonneg_left hgR (abs_nonneg _)
      linarith
  have hlim : ∀ R, 0 < R → Tendsto (fun N => ∫ ω, k R N ω ∂P) atTop (𝓝 0) := fun R hR =>
    h.grid_lim t (ψ := fun y => min |G b σ n y| R) ((continuous_G b σ n).abs.min continuous_const)
      (fun y => le_min (abs_nonneg _) hR.le) (fun y => min_le_right _ _) (fun y hy => by
        rw [G_end b σ n hy, abs_zero, min_eq_left hR.le])
  have hfin : ∀ R, 0 < R → |∫ ω in Hs b σ W x t, G b σ n (X b σ W x t ω) ∂P| ≤ C / R := fun R hR => by
    have := (hlim R hR).add_const (C / R)
    rw [zero_add] at this
    exact ge_of_tendsto' this (bound R hR)
  have h0 : |∫ ω in Hs b σ W x t, G b σ n (X b σ W x t ω) ∂P| ≤ 0 := by
    have : Tendsto (fun R : ℝ => C / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact ge_of_tendsto this ((eventually_gt_atTop 0).mono fun R hR => hfin R hR)
  exact abs_nonpos_iff.1 h0

lemma Good.killed (h : Good P W x) (hσ : 0 < σ) (t : ℝ≥0) (n : ℕ) :
    ∫ ω in Gs x \ Hs b σ W x t, G b σ n (X b σ W x t ω) ∂P
      = Real.exp (-lam b σ n * t) * ∫ ω in Gs x, G b σ n (x ω) ∂P := by
  rw [setIntegral_sdiff (h.meas_Hs t) (h.int_G t n) (Hs_sub t), h.stopped hσ, sub_zero]
  have hS : MeasurableSet (Prod.fst ⁻¹' Ioo (0 : ℝ) 1 : Set (ℝ × (Iic (0 : ℝ≥0) → ℝ))) :=
    measurable_fst measurableSet_Ioo
  have := h.mart_G (b := b) hσ (zero_le (a := t)) hS (fun _ h => h) n
  simp only [h.X_zero, NNReal.coe_zero, sub_zero] at this
  exact this

end OMA.Aux285378c2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open OMA.S_mo_285378_c2

namespace OMA.Aux285378c2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {x : Ω → ℝ} {b σ : ℝ}

omit [IsProbabilityMeasure P] in
/-- where the stopped process is, path by path -/
lemma Good.Y_mem (h : Good P W x) (t : ℝ≥0) {A : Set ℝ} (hA : A ⊆ Ioo (0 : ℝ) 1) {ω : Ω}
    (h0 : x ω ≠ 0) (h1 : x ω ≠ 1) :
    Y b σ W x t ω ∈ A ↔ ω ∈ (Gs x \ Hs b σ W x t) ∩ X b σ W x t ⁻¹' A := by
  by_cases hG : x ω ∈ Ioo (0 : ℝ) 1
  · by_cases hH : ω ∈ Hs b σ W x t
    · obtain ⟨T0, hT0, hend, hin⟩ := h.first hG (hH.2.imp fun _ h => h.2)
      have hnot : X b σ W x T0 ω ∉ Ioo (0 : ℝ) 1 := by
        rcases hend with e | e <;> rw [e] <;> simp
      have hTt : T0 ≤ t := by
        obtain ⟨_, u, hu, hu2⟩ := hH
        by_contra hcon
        exact hu2 (hin u (hu.trans_lt (not_le.1 hcon)))
      have hT : exitTime b σ W x ω = (T0 : ℝ≥0∞) := by
        refine le_antisymm (iInf_le_of_le ⟨T0, hT0, hnot⟩ le_rfl) (le_iInf fun s => ?_)
        rw [ENNReal.coe_le_coe]
        by_contra hcon
        exact s.2.2 (hin _ (not_le.1 hcon))
      have hY : Y b σ W x t ω = X b σ W x T0 ω := by
        unfold Y
        rw [hT, min_eq_right (by exact_mod_cast hTt), ENNReal.toNNReal_coe]
      rw [hY]
      constructor
      · intro hc; exact absurd (hA hc) hnot
      · intro hc; exact absurd hH hc.1.2
    · have hT : (t : ℝ≥0∞) ≤ exitTime b σ W x ω := by
        refine le_iInf fun s => ?_
        rw [ENNReal.coe_le_coe]
        by_contra hcon
        exact hH ⟨hG, s.1, (not_le.1 hcon).le, s.2.2⟩
      have hY : Y b σ W x t ω = X b σ W x t ω := by
        unfold Y
        rw [min_eq_left hT, ENNReal.toNNReal_coe]
      rw [hY]
      exact ⟨fun hc => ⟨⟨hG, hH⟩, hc⟩, fun hc => hc.2⟩
  · have hT : exitTime b σ W x ω = 0 := by
      by_contra hne
      obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hne)
      have hr0' : 0 < r := by exact_mod_cast hr0
      have hopen : IsOpen ((fun s => X b σ W x s ω) ⁻¹' (Icc (0 : ℝ) 1)ᶜ) :=
        isClosed_Icc.isOpen_compl.preimage (h.cont_X ω)
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ≥0), X b σ W x s ω ∈ (Icc (0 : ℝ) 1)ᶜ := by
        refine hopen.mem_nhds ?_
        rw [mem_preimage, h.X_zero]
        intro hc
        exact hG ⟨lt_of_le_of_ne hc.1 (Ne.symm h0), lt_of_le_of_ne hc.2 h1⟩
      have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), X b σ W x s ω ∈ (Icc (0 : ℝ) 1)ᶜ := h2.filter_mono nhdsWithin_le_nhds
      have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), s < r := (gt_mem_nhds hr0').filter_mono nhdsWithin_le_nhds
      obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := ((h3.and h4).and self_mem_nhdsWithin).exists
      have h5 : exitTime b σ W x ω ≤ s :=
        iInf_le_of_le ⟨s, hs3, fun hc => hs1 (Ioo_subset_Icc_self hc)⟩ le_rfl
      exact absurd (hr.trans_le h5) (by simpa using hs2.le)
    have hY : Y b σ W x t ω = x ω := by
      unfold Y
      rw [hT, min_eq_right (zero_le), ENNReal.toNNReal_zero, h.X_zero]
    rw [hY]
    exact ⟨fun hc => absurd (hA hc) hG, fun hc => absurd hc.1.1 hG⟩

/-- the law of the stopped process inside `(0,1)` -/
noncomputable def intLaw (P : Measure Ω) (b σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ) (t : ℝ≥0) :
    Measure ℝ := (P.restrict (Gs x \ Hs b σ W x t)).map (X b σ W x t)

noncomputable def coef (b σ : ℝ) (m0 : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ z in Ioo (0 : ℝ) 1, G b σ n z * m0 z

/-- the law of the starting point -/
structure Init (P : Measure Ω) (x : Ω → ℝ) (m0 : ℝ → ℝ) : Prop where
  meas : Measurable m0
  nonneg : ∀ y, 0 ≤ m0 y
  law : P.map x = volume.withDensity (fun y => ENNReal.ofReal (m0 y))

omit [IsProbabilityMeasure P] in
lemma Init.integral (hi : Init P x m0) (hx : Measurable x) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (x ω) ∂P = ∫ y, m0 y * f y := by
  rw [← integral_map hx.aemeasurable hf.aestronglyMeasurable, hi.law,
    integral_withDensity_eq_integral_toReal_smul (hi.meas.ennreal_ofReal)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hi.nonneg _), smul_eq_mul]

lemma Init.integrable (hi : Init P x m0) (hx : Measurable x) : Integrable m0 := by
  have := Measure.isProbabilityMeasure_map (μ := P) hx.aemeasurable
  have h1 : ∫⁻ y, ENNReal.ofReal (m0 y) = 1 := by
    have := measure_univ (μ := P.map x)
    rwa [hi.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  refine ⟨hi.meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hi.nonneg), h1]
  exact ENNReal.one_lt_top

omit [IsProbabilityMeasure P] in
lemma Init.coef_eq (hi : Init P x m0) (h : Good P W x) (n : ℕ) :
    ∫ ω in Gs x, G b σ n (x ω) ∂P = coef b σ m0 n := by
  rw [← integral_indicator h.meas_G]
  have e : (Gs x).indicator (fun ω => G b σ n (x ω))
      = fun ω => (Ioo (0 : ℝ) 1).indicator (G b σ n) (x ω) := rfl
  rw [e, hi.integral h.hx ((continuous_G b σ n).measurable.indicator measurableSet_Ioo)]
  unfold coef
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem hy]; ring
  · simp only [indicator_of_notMem hy, mul_zero]

lemma Init.poly (hi : Init P x m0) (h : Good P W x) : Poly (fun n => (coef b σ m0 n : ℂ)) := by
  refine ⟨Real.exp |b / σ ^ 2|, 0, (Real.exp_pos _).le, fun n => ?_⟩
  rw [pow_zero, mul_one, Complex.norm_real, ← hi.coef_eq h n]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top P _)
    fun ω hω => abs_G_le b σ n hω).trans ?_
  exact mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one

instance finLaw (t : ℝ≥0) : IsFiniteMeasure (intLaw P b σ W x t) := by
  unfold intLaw; infer_instance

lemma Good.intLaw_eq (h : Good P W x) (hi : Init P x m0) (hσ : 0 < σ) {t : ℝ≥0} (ht : 0 < t) :
    (∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ U b σ (coef b σ m0) t y) ∧
      intLaw P b σ W x t = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun y => ENNReal.ofReal (U b σ (coef b σ m0) t y)) := by
  have hXm := h.meas_X (b := b) (σ := σ) t
  have hD : MeasurableSet (Gs x \ Hs b σ W x t) := h.meas_G.diff (h.meas_Hs t)
  apply identify hσ (hi.poly h) (by exact_mod_cast ht)
  · unfold intLaw
    rw [Measure.map_apply hXm measurableSet_Ioo.compl,
      Measure.restrict_apply (hXm measurableSet_Ioo.compl)]
    convert measure_empty (μ := P) using 2
    rw [eq_empty_iff_forall_notMem]
    rintro ω ⟨h1, h2, h3⟩
    exact h3 ⟨h2, t, le_rfl, h1⟩
  · intro n
    unfold intLaw
    rw [integral_map hXm.aemeasurable (continuous_G b σ n).aestronglyMeasurable, h.killed hσ,
      hi.coef_eq h]

omit [IsProbabilityMeasure P] in
lemma Init.ae_ne (hi : Init P x m0) (hx : Measurable x) (c : ℝ) : ∀ᵐ ω ∂P, x ω ≠ c := by
  have h1 : P.map x {c} = 0 := by
    rw [hi.law]
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  rw [Measure.map_apply hx (measurableSet_singleton c)] at h1
  exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun ω h hc => h hc

omit [IsProbabilityMeasure P] in
lemma Good.law_Y (h : Good P W x) (hi : Init P x m0) (t : ℝ≥0) {A : Set ℝ} (hAm : MeasurableSet A)
    (hA : A ⊆ Ioo (0 : ℝ) 1) : P (Y b σ W x t ⁻¹' A) = intLaw P b σ W x t A := by
  have hXm := h.meas_X (b := b) (σ := σ) t
  unfold intLaw
  rw [Measure.map_apply hXm hAm, Measure.restrict_apply (hXm hAm), inter_comm]
  apply measure_congr
  filter_upwards [hi.ae_ne h.hx 0, hi.ae_ne h.hx 1] with ω h0 h1
  exact propext (h.Y_mem t hA h0 h1)

lemma Good.density_pos (h : Good P W x) (hi : Init P x m0) (hσ : 0 < σ) {t : ℝ≥0} (ht : 0 < t)
    {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Ioo (0 : ℝ) 1) :
    P (Y b σ W x t ⁻¹' A) = ∫⁻ y in A, ENNReal.ofReal (U b σ (coef b σ m0) t y) := by
  rw [h.law_Y hi t hAm hA, (h.intLaw_eq hi hσ ht).2, withDensity_apply _ hAm,
    Measure.restrict_restrict hAm, inter_eq_left.2 hA]

omit [IsProbabilityMeasure P] in
lemma Good.density_zero (h : Good P W x) (hi : Init P x m0)
    {A : Set ℝ} (hAm : MeasurableSet A) :
    P (Y b σ W x 0 ⁻¹' A) = ∫⁻ y in A, ENNReal.ofReal (m0 y) := by
  have : Y b σ W x 0 = x := by
    funext ω
    unfold Y
    rw [ENNReal.coe_zero, min_eq_left (zero_le), ENNReal.toNNReal_zero, h.X_zero]
  rw [this, ← Measure.map_apply h.hx hAm, hi.law, withDensity_apply _ hAm]

/-! ### The initial data in `L¹` -/

/-- the `L¹` modulus of a translation -/
noncomputable def shiftMod (f : ℝ → ℝ) (v : ℝ) : ℝ := ∫ y, |f (y - v) - f y|

lemma shiftMod_cont {f : ℝ → ℝ} (hf : Integrable f) : Continuous (shiftMod f) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let F : Lp ℝ 1 (volume : Measure ℝ) := hf.toL1 f
  have e : shiftMod f = fun v : ℝ => ‖(DomAddAct.mk (-v) +ᵥ F) - F‖ := by
    funext v
    rw [L1.norm_eq_integral_norm]
    unfold shiftMod
    have h1 : (F : ℝ → ℝ) =ᵐ[volume] f := hf.coeFn_toL1
    have h2 := DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-v)) F
    have h3 : ∀ᵐ y : ℝ, F (-v + y) = f (-v + y) :=
      (measurePreserving_add_left volume (-v)).quasiMeasurePreserving.ae h1
    refine integral_congr_ae ?_
    filter_upwards [h1, h2, h3, Lp.coeFn_sub (DomAddAct.mk (-v) +ᵥ F) F] with y a1 a2 a3 a4
    rw [a4, Pi.sub_apply, a2, a1]
    have a5 : F (-v + y) = f (y - v) := by rw [a3]; congr 1; ring
    change _ = ‖F (-v + y) - f y‖
    rw [a5, Real.norm_eq_abs]
  rw [e]
  have hc : Continuous fun v : ℝ => DomAddAct.mk (-v) +ᵥ F :=
    (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  exact (hc.sub continuous_const).norm

lemma shiftMod_zero (f : ℝ → ℝ) : shiftMod f 0 = 0 := by simp [shiftMod]

lemma shiftMod_nonneg (f : ℝ → ℝ) (v : ℝ) : 0 ≤ shiftMod f v :=
  integral_nonneg fun _ => abs_nonneg _

lemma shiftMod_le {f : ℝ → ℝ} (hf : Integrable f) (v : ℝ) : shiftMod f v ≤ 2 * ∫ y, |f y| := by
  unfold shiftMod
  calc _ ≤ ∫ y, (|f (y - v)| + |f y|) :=
        integral_mono ((hf.comp_sub_right v).sub hf).abs ((hf.comp_sub_right v).abs.add hf.abs)
          fun y => abs_sub _ _
    _ = _ := by
        rw [integral_add (hf.comp_sub_right v).abs hf.abs,
          integral_sub_right_eq_self (fun y => |f y|) v]
        ring

noncomputable def cut (m0 : ℝ → ℝ) : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator m0

lemma shift_test {f : ℝ → ℝ} (hf : Integrable f) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ 1) (v : ℝ) :
    |(∫ y, f y * φ (y + v)) - ∫ y, f y * φ y| ≤ shiftMod f v := by
  have e : ∫ y, f y * φ (y + v) = ∫ y, f (y - v) * φ y := by
    rw [← integral_sub_right_eq_self (fun y => f y * φ (y + v)) v]
    simp only [sub_add_cancel]
  have i1 : Integrable (fun y => f (y - v) * φ y) := (hf.comp_sub_right v).mul_bdd (c := 1)
    hφ.aestronglyMeasurable (Eventually.of_forall hb)
  have i2 : Integrable (fun y => f y * φ y) := hf.mul_bdd (c := 1)
    hφ.aestronglyMeasurable (Eventually.of_forall hb)
  rw [e, ← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono (i1.sub i2).abs ((hf.comp_sub_right v).sub hf).abs fun y => ?_
  beta_reduce
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb y)

lemma Good.free_test (h : Good P W x) (hi : Init P x m0) (t : ℝ≥0) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ 1) :
    |∫ ω in Gs x, φ (X b σ W x t ω) ∂P - ∫ ω in Gs x, φ (x ω) ∂P|
      ≤ ∫ ω, shiftMod (cut m0) (b * t + σ * W t ω) ∂P := by
  have hfi : Integrable (cut m0) := (hi.integrable h.hx).indicator measurableSet_Ioo
  let V : Ω → ℝ := fun ω => b * t + σ * W t ω
  have hV : Measurable V := ((h.hW t).const_mul σ).const_add _
  have hxV : IndepFun x V P := by
    have hev : Measurable (fun f : ℝ≥0 → ℝ => b * (t : ℝ) + σ * f t) := by fun_prop
    exact h.ind.comp (φ := id) measurable_id hev
  have := Measure.isProbabilityMeasure_map (μ := P) h.hx.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P) hV.aemeasurable
  let g : ℝ × ℝ → ℝ := fun p => (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) p.1 * (φ (p.1 + p.2) - φ p.1)
  have hg : Measurable g := by
    have : Measurable ((Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Ioo
    fun_prop
  have hgb : ∀ p, ‖g p‖ ≤ 2 := fun p => by
    simp only [g]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |(Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) p.1| ≤ 1 := by
      by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hp]; simp
      · rw [indicator_of_notMem hp]; simp
    have h2 : |φ (p.1 + p.2) - φ p.1| ≤ 2 := (abs_sub _ _).trans (by linarith [hb (p.1 + p.2), hb p.1])
    calc _ ≤ (1 : ℝ) * 2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 2 := one_mul _
  have hbi : ∀ f : Ω → ℝ, Measurable f → IntegrableOn (fun ω => φ (f ω)) (Gs x) P := fun f hf =>
    (integrable_const (1 : ℝ)).mono' (hφ.comp hf).aestronglyMeasurable (Eventually.of_forall fun ω => hb _)
  have e1 : ∫ ω in Gs x, φ (X b σ W x t ω) ∂P - ∫ ω in Gs x, φ (x ω) ∂P = ∫ ω, g (x ω, V ω) ∂P := by
    rw [← integral_sub (hbi _ (h.meas_X t)) (hbi _ h.hx), ← integral_indicator h.meas_G]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have eX : X b σ W x t ω = x ω + V ω := by simp only [X, V]; ring
    by_cases hω : x ω ∈ Ioo (0 : ℝ) 1
    · have hω' : ω ∈ Gs x := hω
      simp only [g, indicator_of_mem hω, indicator_of_mem hω', eX, one_mul]
    · have hω' : ω ∉ Gs x := hω
      simp only [g, indicator_of_notMem hω, indicator_of_notMem hω', zero_mul]
  have hgi : Integrable g ((P.map x).prod (P.map V)) :=
    (integrable_const (2 : ℝ)).mono' hg.aestronglyMeasurable (Eventually.of_forall hgb)
  have e2 : ∫ ω, g (x ω, V ω) ∂P = ∫ v, ∫ y, g (y, v) ∂(P.map x) ∂(P.map V) := by
    rw [← integral_prod_symm _ hgi,
      ← (indepFun_iff_map_prod_eq_prod_map_map h.hx.aemeasurable hV.aemeasurable).1 hxV,
      integral_map (h.hx.prodMk hV).aemeasurable hg.aestronglyMeasurable]
  have e3 : ∀ v, |∫ y, g (y, v) ∂(P.map x)| ≤ shiftMod (cut m0) v := fun v => by
    have hgv : Measurable fun y => g (y, v) := by fun_prop
    rw [integral_map h.hx.aemeasurable hgv.aestronglyMeasurable, hi.integral h.hx hgv]
    have i1 : Integrable (fun y => cut m0 y * φ (y + v)) := hfi.mul_bdd (c := 1)
      (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun y => hb _)
    have i2 : Integrable (fun y => cut m0 y * φ y) := hfi.mul_bdd (c := 1)
      hφ.aestronglyMeasurable (Eventually.of_forall hb)
    have : ∫ y, m0 y * g (y, v) = (∫ y, cut m0 y * φ (y + v)) - ∫ y, cut m0 y * φ y := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · simp only [g, cut, indicator_of_mem hy]; ring
      · simp only [g, cut, indicator_of_notMem hy]; ring
    rw [this]
    exact shift_test hfi hφ hb v
  have hsi : Integrable (shiftMod (cut m0)) (P.map V) :=
    (integrable_const (2 * ∫ y, |cut m0 y|)).mono' (shiftMod_cont hfi).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (shiftMod_nonneg _ _)]; exact shiftMod_le hfi v)
  rw [e1, e2, ← integral_map (φ := V) hV.aemeasurable (shiftMod_cont hfi).aestronglyMeasurable]
  exact abs_integral_le_integral_abs.trans (integral_mono hgi.integral_prod_right.abs hsi e3)

lemma Good.l1_bound (h : Good P W x) (hi : Init P x m0) (hσ : 0 < σ) {t : ℝ≥0} (ht : 0 < t) :
    ∫ y in Ioo (0 : ℝ) 1, |U b σ (coef b σ m0) t y - m0 y|
      ≤ ∫ ω, shiftMod (cut m0) (b * t + σ * W t ω) ∂P + P.real (Hs b σ W x t) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hUc := continuous_U (b := b) hσ (hi.poly (b := b) (σ := σ) h) ht'
  set u := U b σ (coef b σ m0) t with hu
  obtain ⟨hpos, hlaw⟩ := h.intLaw_eq (b := b) hi hσ ht
  let φ : ℝ → ℝ := fun y => if m0 y ≤ u y then 1 else -1
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_le hi.meas hUc.measurable) measurable_const measurable_const
  have hb : ∀ y, |φ y| ≤ 1 := fun y => by simp only [φ]; split_ifs <;> simp
  have hui : IntegrableOn u (Ioo (0 : ℝ) 1) :=
    (hUc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have hmi : IntegrableOn m0 (Ioo (0 : ℝ) 1) := (hi.integrable h.hx).integrableOn
  have i1 : IntegrableOn (fun y => u y * φ y) (Ioo (0 : ℝ) 1) := Integrable.mul_bdd (c := 1) hui
    hφ.aestronglyMeasurable (Eventually.of_forall hb)
  have i2 : IntegrableOn (fun y => m0 y * φ y) (Ioo (0 : ℝ) 1) := Integrable.mul_bdd (c := 1) hmi
    hφ.aestronglyMeasurable (Eventually.of_forall hb)
  have e1 : ∫ y in Ioo (0 : ℝ) 1, |u y - m0 y|
      = (∫ y in Ioo (0 : ℝ) 1, u y * φ y) - ∫ y in Ioo (0 : ℝ) 1, m0 y * φ y := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [φ]
    split_ifs with hy
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  have hXm := h.meas_X (b := b) (σ := σ) t
  have e2 : ∫ y in Ioo (0 : ℝ) 1, u y * φ y = ∫ ω in Gs x \ Hs b σ W x t, φ (X b σ W x t ω) ∂P := by
    have : ∫ y, φ y ∂(intLaw P b σ W x t) = ∫ ω in Gs x \ Hs b σ W x t, φ (X b σ W x t ω) ∂P := by
      unfold intLaw
      rw [integral_map hXm.aemeasurable hφ.aestronglyMeasurable]
    rw [← this, hlaw, integral_withDensity_eq_integral_toReal_smul hUc.measurable.ennreal_ofReal
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hpos y hy)]
  have e3 : ∫ y in Ioo (0 : ℝ) 1, m0 y * φ y = ∫ ω in Gs x, φ (x ω) ∂P := by
    rw [← integral_indicator h.meas_G]
    have e : (Gs x).indicator (fun ω => φ (x ω)) = fun ω => (Ioo (0 : ℝ) 1).indicator φ (x ω) := rfl
    rw [e, hi.integral h.hx (hφ.indicator measurableSet_Ioo), ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy, mul_zero]
  have hbi : IntegrableOn (fun ω => φ (X b σ W x t ω)) (Gs x) P :=
    (integrable_const (1 : ℝ)).mono' (hφ.comp hXm).aestronglyMeasurable (Eventually.of_forall fun ω => hb _)
  rw [e1, e2, e3, setIntegral_sdiff (h.meas_Hs t) hbi (Hs_sub t)]
  have b1 := (le_abs_self _).trans (h.free_test (b := b) (σ := σ) hi t hφ hb)
  have b2 : |∫ ω in Hs b σ W x t, φ (X b σ W x t ω) ∂P| ≤ 1 * P.real (Hs b σ W x t) :=
    norm_setIntegral_le_of_norm_le_const (f := fun ω => φ (X b σ W x t ω)) (C := 1)
      (measure_lt_top P _) fun ω _ => hb _
  have b3 := neg_abs_le (∫ ω in Hs b σ W x t, φ (X b σ W x t ω) ∂P)
  linarith

lemma Good.l1_lim (h : Good P W x) (hi : Init P x m0) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, shiftMod (cut m0) (b * t + σ * W t ω) ∂P + P.real (Hs b σ W x t))
      (𝓝 0) (𝓝 0) := by
  have hfi : Integrable (cut m0) := (hi.integrable h.hx).indicator measurableSet_Ioo
  have hsc := shiftMod_cont hfi
  have l1 : Tendsto (fun t : ℝ≥0 => ∫ ω, shiftMod (cut m0) (b * t + σ * W t ω) ∂P) (𝓝 0)
      (𝓝 (∫ ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * ∫ y, |cut m0 y|)
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => Eventually.of_forall fun ω => ?_)
      (integrable_const _) (Eventually.of_forall fun ω => ?_)
    · exact (hsc.measurable.comp (((h.hW t).const_mul σ).const_add _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (shiftMod_nonneg _ _)]; exact shiftMod_le hfi _
    · have hW := h.cont ω
      have hc : Continuous fun t : ℝ≥0 => shiftMod (cut m0) (b * t + σ * W t ω) :=
        hsc.comp (by fun_prop)
      have := hc.tendsto 0
      simpa [h.zero ω, shiftMod_zero] using this
  have l2 : Tendsto (fun t : ℝ≥0 => ∫ ω, (Hs b σ W x t).indicator (fun _ => (1 : ℝ)) ω ∂P) (𝓝 0)
      (𝓝 (∫ ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => Eventually.of_forall fun ω => ?_)
      (integrable_const _) (Eventually.of_forall fun ω => ?_)
    · exact (measurable_const.indicator (h.meas_Hs t)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
      exact indicator_le_self' (fun _ _ => zero_le_one) ω
    · refine tendsto_const_nhds.congr' ?_
      by_cases hω : x ω ∈ Ioo (0 : ℝ) 1 ∧ ∃ u, X b σ W x u ω ∉ Ioo (0 : ℝ) 1
      · obtain ⟨T0, hT0, -, hin⟩ := h.first hω.1 hω.2
        filter_upwards [gt_mem_nhds hT0] with t ht
        rw [indicator_of_notMem]
        rintro ⟨-, u, hu, hu2⟩
        exact hu2 (hin u (hu.trans_lt ht))
      · refine Eventually.of_forall fun t => ?_
        beta_reduce
        rw [indicator_of_notMem]
        rintro ⟨h1, u, -, hu2⟩
        exact hω ⟨h1, u, hu2⟩
  have e : ∀ t : ℝ≥0, ∫ ω, (Hs b σ W x t).indicator (fun _ => (1 : ℝ)) ω ∂P = P.real (Hs b σ W x t) :=
    fun t => by rw [integral_indicator (h.meas_Hs t)]; simp
  simp only [e] at l2
  simpa using l1.add l2

end OMA.Aux285378c2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open OMA.S_mo_285378_c2

namespace OMA.Aux285378c2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {x : Ω → ℝ} {b σ : ℝ}

/-! ### The initial data at points of continuity -/

lemma gauss_small (c : ℝ) (v : ℝ≥0) {r : ℝ} (hr : 0 < r) {B : Set ℝ}
    (hBr : ∀ y ∈ B, r ≤ |y - c|) :
    gaussianReal c v B ≤ ENNReal.ofReal (2 * √v / r ^ 2) * volume B := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, Measure.dirac_apply]
    · rw [indicator_of_notMem]
      · exact zero_le
      · intro hc
        have := hBr c hc
        rw [sub_self, abs_zero] at this
        linarith
  · rw [gaussianReal_apply c hv]
    have hv0 : (0 : ℝ) < v := by
      have : 0 < v := pos_iff_ne_zero.2 hv
      exact_mod_cast this
    calc ∫⁻ y in B, gaussianPDF c v y ≤ ∫⁻ y in B, ENNReal.ofReal (2 * √v / r ^ 2) := by
          refine setLIntegral_mono measurable_const fun y hy => ?_
          unfold gaussianPDF gaussianPDFReal
          apply ENNReal.ofReal_le_ofReal
          have h1 : r ^ 2 ≤ (y - c) ^ 2 := by
            rw [← sq_abs (y - c)]
            exact pow_le_pow_left₀ hr.le (hBr y hy) 2
          have h2 : 0 < (y - c) ^ 2 / (2 * v) := by
            have : 0 < r ^ 2 := by positivity
            have : 0 < (y - c) ^ 2 := by linarith
            positivity
          have h3 : Real.exp (-(y - c) ^ 2 / (2 * v)) ≤ 2 * v / r ^ 2 := by
            rw [neg_div, Real.exp_neg]
            calc _ ≤ ((y - c) ^ 2 / (2 * v))⁻¹ :=
                  inv_anti₀ h2 (by linarith [Real.add_one_le_exp ((y - c) ^ 2 / (2 * v))])
              _ = 2 * v / (y - c) ^ 2 := inv_div _ _
              _ ≤ 2 * v / r ^ 2 := by gcongr
          have h4 : (√(2 * Real.pi * v))⁻¹ ≤ (√v)⁻¹ := by
            apply inv_anti₀ (Real.sqrt_pos.2 hv0)
            apply Real.sqrt_le_sqrt
            nlinarith [Real.pi_gt_three]
          calc _ ≤ (√v)⁻¹ * (2 * v / r ^ 2) :=
                mul_le_mul h4 h3 (Real.exp_pos _).le (by positivity)
            _ = 2 * √v / r ^ 2 := by
                have : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.2 hv0).ne'
                field_simp
                exact (Real.sq_sqrt hv0.le).symm
      _ = _ := by rw [setLIntegral_const]

/-- the law of `b h + σ W_h` -/
noncomputable def jump (b σ : ℝ) (h : ℝ≥0) : Measure ℝ :=
  gaussianReal (b * h) (⟨σ ^ 2, sq_nonneg σ⟩ * h)

lemma jump_eq (b σ : ℝ) (h : ℝ≥0) :
    (gaussianReal 0 h).map (fun v => b * h + σ * v) = jump b σ h := by
  have e : (fun v : ℝ => b * h + σ * v) = (fun v => b * h + v) ∘ fun v => σ * v := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp [jump]
  rfl

instance (b σ : ℝ) (h : ℝ≥0) : IsProbabilityMeasure (jump b σ h) := by
  unfold jump; infer_instance

lemma jump_small (b σ : ℝ) {h t : ℝ≥0} (ht : h ≤ t) {r : ℝ} (hr : 0 < r) (hbt : |b| * t ≤ r)
    {B : Set ℝ} (hB : ∀ v ∈ B, 2 * r ≤ |v|) :
    jump b σ h B ≤ ENNReal.ofReal (2 * (|σ| * √t) / r ^ 2) * volume B := by
  refine (gauss_small (b * h) _ hr fun y hy => ?_).trans ?_
  · have h1 := hB y hy
    have h2 : |b * h| ≤ r := by
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg h)]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (abs_nonneg b)).trans hbt
    have := abs_sub_abs_le_abs_sub y (b * h)
    linarith
  · gcongr
    change √(σ ^ 2 * (h : ℝ)) ≤ _
    rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq_eq_abs]
    gcongr

/-- started inside and still or again near `y₀` although the path has left `(0,1)` -/
lemma Good.exit_small (h : Good P W x) {t : ℝ≥0} {y0 r : ℝ} (hr : 0 < r)
    (hbt : |b| * t ≤ r) (h0 : 4 * r ≤ y0) (h1 : 4 * r ≤ 1 - y0) {A : Set ℝ} (hAm : MeasurableSet A)
    (hA : A ⊆ Metric.ball y0 r) :
    P.real (Hs b σ W x t ∩ X b σ W x t ⁻¹' A) ≤ 2 * (|σ| * √t) / r ^ 2 * volume.real A := by
  have hXm := h.meas_X (b := b) (σ := σ)
  have hAfin : volume A ≠ ⊤ := ((measure_mono hA).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  set K : ℝ := 2 * (|σ| * √t) / r ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  let ψ : ℝ → ℝ := fun z => min 1 (min |z| |z - 1| / r)
  have hψ : Continuous ψ := by fun_prop
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => le_min zero_le_one (by positivity)
  have hψ1 : ∀ y, ψ y ≤ 1 := fun y => min_le_left _ _
  have hψe : ∀ y, y = 0 ∨ y = 1 → ψ y = 0 := by rintro y (rfl | rfl) <;> simp [ψ]
  have hψn : ∀ z, ψ z < 1 → ∀ a ∈ A, 2 * r ≤ |a - z| := by
    intro z hz a ha
    have h2 : min |z| |z - 1| / r < 1 := by
      by_contra hcon
      exact absurd (min_eq_left (not_lt.1 hcon)) hz.ne
    rw [div_lt_one hr] at h2
    have h3 := hA ha
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h3
    rcases min_lt_iff.1 h2 with h4 | h4 <;> rw [abs_lt] at h4
    · rw [le_abs]; left; linarith
    · rw [le_abs]; right; linarith
  have step : ∀ N j, grid t N (j + 1) ≤ t →
      P.real ((Hs b σ W x (grid t N (j + 1)) \ Hs b σ W x (grid t N j)) ∩ X b σ W x t ⁻¹' A)
      ≤ ∫ ω, (Hs b σ W x (grid t N (j + 1)) \ Hs b σ W x (grid t N j)).indicator
          (fun ω => ψ (X b σ W x (grid t N (j + 1)) ω)) ω ∂P
        + K * volume.real A * P.real (Hs b σ W x (grid t N (j + 1)) \ Hs b σ W x (grid t N j)) := by
    intro N j hst
    set s := grid t N (j + 1) with hs
    obtain ⟨S, hS, e⟩ := h.Hs_diff_past (b := b) (σ := σ) (grid_mono t N (Nat.le_succ j))
    set D := Hs b σ W x (grid t N (j + 1)) \ Hs b σ W x (grid t N j) with hD
    have hDm : MeasurableSet D := (h.meas_Hs _).diff (h.meas_Hs _)
    let N1 : Set Ω := {ω | 1 ≤ ψ (X b σ W x s ω)}
    have hN1 : MeasurableSet N1 := measurableSet_le measurable_const (hψ.measurable.comp (hXm s))
    have hind : Integrable (D.indicator (fun ω => ψ (X b σ W x s ω))) P :=
      ((integrable_const (1 : ℝ)).mono' (hψ.measurable.comp (hXm s)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          change |ψ _| ≤ 1
          rw [abs_of_nonneg (hψ0 _)]; exact hψ1 _)).indicator hDm
    have p1 : P.real (D ∩ N1) ≤ ∫ ω, D.indicator (fun ω => ψ (X b σ W x s ω)) ω ∂P := by
      have e1 : P.real (D ∩ N1) = ∫ ω, (D ∩ N1).indicator (fun _ => (1 : ℝ)) ω ∂P := by
        rw [integral_indicator (hDm.inter hN1)]; simp
      rw [e1]
      refine integral_mono ((integrable_const _).indicator (hDm.inter hN1)) hind fun ω => ?_
      by_cases hω : ω ∈ D
      · rw [indicator_of_mem hω]
        by_cases hω2 : ω ∈ N1
        · rw [indicator_of_mem (show ω ∈ D ∩ N1 from ⟨hω, hω2⟩)]; exact hω2
        · rw [indicator_of_notMem (show ω ∉ D ∩ N1 from fun hc => hω2 hc.2)]; exact hψ0 _
      · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ D ∩ N1 from fun hc => hω hc.1)]
    have p2 : P ((D ∩ X b σ W x t ⁻¹' A) \ N1) ≤ ENNReal.ofReal K * volume A * P D := by
      let φ : ℝ × (Iic s → ℝ) → ℝ := fun p => p.1 + b * (s : ℝ) + σ * p.2 ⟨s, le_refl s⟩
      have hφ : Measurable φ := by fun_prop
      let Q : Set ((ℝ × (Iic s → ℝ)) × ℝ) :=
        {q | (q.1 ∈ S ∧ ψ (φ q.1) < 1) ∧ φ q.1 + (b * ((t - s : ℝ≥0) : ℝ) + σ * q.2) ∈ A}
      have hQ : MeasurableSet Q := by
        have m1 : MeasurableSet {q : (ℝ × (Iic s → ℝ)) × ℝ | ψ (φ q.1) < 1} :=
          measurableSet_lt (hψ.measurable.comp (hφ.comp measurable_fst)) measurable_const
        have m2 : Measurable fun q : (ℝ × (Iic s → ℝ)) × ℝ =>
          φ q.1 + (b * ((t - s : ℝ≥0) : ℝ) + σ * q.2) := by fun_prop
        exact ((measurable_fst hS).inter m1).inter (m2 hAm)
      have hV : Measurable fun ω => W t ω - W s ω := (h.hW t).sub (h.hW s)
      have hpm := (h.meas_past s).prodMk hV
      have eQ : (D ∩ X b σ W x t ⁻¹' A) \ N1 = (fun ω => (past W x s ω, W t ω - W s ω)) ⁻¹' Q := by
        ext ω
        have a1 : X b σ W x t ω = φ (past W x s ω) + (b * ((t - s : ℝ≥0) : ℝ) + σ * (W t ω - W s ω)) := by
          simp only [X, φ, past]
          rw [NNReal.coe_sub hst]
          ring
        have a2 : ω ∈ D ↔ past W x s ω ∈ S := by rw [← e]; rfl
        have a3 : ω ∉ N1 ↔ ψ (φ (past W x s ω)) < 1 := by
          change ¬ (1 ≤ ψ _) ↔ _
          exact not_le
        rw [Set.mem_sdiff, mem_inter_iff, a2, a3, mem_preimage, a1]
        constructor
        · rintro ⟨⟨c1, c2⟩, c3⟩; exact ⟨⟨c1, c3⟩, c2⟩
        · rintro ⟨⟨c1, c3⟩, c2⟩; exact ⟨⟨c1, c2⟩, c3⟩
      have := Measure.isProbabilityMeasure_map (μ := P) (h.meas_past s).aemeasurable
      rw [eQ, ← Measure.map_apply hpm hQ, (indepFun_iff_map_prod_eq_prod_map_map
        (h.meas_past s).aemeasurable hV.aemeasurable).1 (h.indep_past hst), h.law_incr hst,
        Measure.prod_apply hQ]
      have e3 : ENNReal.ofReal K * volume A * P D
          = ∫⁻ p, S.indicator (fun _ => ENNReal.ofReal K * volume A) p ∂(P.map (past W x s)) := by
        rw [lintegral_indicator hS, setLIntegral_const, Measure.map_apply (h.meas_past s) hS, e]
      rw [e3]
      refine lintegral_mono fun p => ?_
      by_cases hp : p ∈ S ∧ ψ (φ p) < 1
      · rw [indicator_of_mem hp.1]
        have mB : MeasurableSet ((fun v => φ p + v) ⁻¹' A) := (measurable_const_add _) hAm
        have a4 : Prod.mk p ⁻¹' Q
            = (fun v => b * ((t - s : ℝ≥0) : ℝ) + σ * v) ⁻¹' ((fun v => φ p + v) ⁻¹' A) := by
          ext v
          exact ⟨fun hc => hc.2, fun hc => ⟨hp, hc⟩⟩
        rw [a4, ← Measure.map_apply (by fun_prop) mB, jump_eq]
        refine (jump_small b σ tsub_le_self hr hbt fun v hv => ?_).trans ?_
        · have := hψn _ hp.2 _ hv
          rwa [add_sub_cancel_left] at this
        · rw [measure_preimage_add]
      · have a4 : Prod.mk p ⁻¹' Q = ∅ := by
          ext v
          exact ⟨fun hc => hp hc.1, fun hc => hc.elim⟩
        rw [a4, measure_empty]
        exact zero_le
    have p2' : P.real ((D ∩ X b σ W x t ⁻¹' A) \ N1) ≤ K * volume.real A * P.real D := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin)
        (measure_ne_top P D)) p2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0] at this
    calc _ ≤ P.real ((D ∩ N1) ∪ ((D ∩ X b σ W x t ⁻¹' A) \ N1)) := by
          refine measureReal_mono fun ω hω => ?_
          by_cases h2 : ω ∈ N1
          · exact Or.inl ⟨hω.1, h2⟩
          · exact Or.inr ⟨hω, h2⟩
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := add_le_add p1 p2'
  have hlim := (h.grid_lim (b := b) (σ := σ) t hψ hψ0 hψ1 hψe).add_const (K * volume.real A)
  rw [zero_add] at hlim
  refine ge_of_tendsto' hlim fun N => ?_
  have hle : ∀ j ∈ Finset.range (N + 1), grid t N (j + 1) ≤ t := fun j hj => by
    conv_rhs => rw [← grid_last t N]
    exact grid_mono t N (Finset.mem_range.1 hj)
  have hHmono : Monotone fun j => Hs b σ W x (grid t N j) := Hs_mono.comp (grid_mono t N)
  have hH0 : Hs b σ W x (grid t N 0) = ∅ := by rw [grid_zero, h.Hs_zero]
  have t1 := integral_telescope (P := P) (fun j => Hs b σ W x (grid t N j)) (fun j => h.meas_Hs _) hHmono
    hH0 (N + 1) ((X b σ W x t ⁻¹' A).indicator fun _ => (1 : ℝ))
    ((integrable_const _).indicator (hXm t hAm)).integrableOn
  have t2 := integral_telescope (P := P) (fun j => Hs b σ W x (grid t N j)) (fun j => h.meas_Hs _) hHmono
    hH0 (N + 1) (fun _ => (1 : ℝ)) (integrable_const _).integrableOn
  have e1 : ∀ B : Set Ω, ∫ ω in B, (X b σ W x t ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂P
      = P.real (B ∩ X b σ W x t ⁻¹' A) := fun B => by
    rw [integral_indicator (hXm t hAm), Measure.restrict_restrict (hXm t hAm), inter_comm]; simp
  simp only [e1] at t1
  have e2 : ∀ B : Set Ω, ∫ ω in B, (1 : ℝ) ∂P = P.real B := fun B => by simp
  simp only [e2] at t2
  rw [grid_last] at t1 t2
  rw [← t1]
  refine (Finset.sum_le_sum fun j hj => step N j (hle j hj)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, t2, integral_finsetSum]
  · exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  · intro j _
    exact ((integrable_const (1 : ℝ)).mono' (hψ.measurable.comp (hXm _)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          change |ψ _| ≤ 1
          rw [abs_of_nonneg (hψ0 _)]; exact hψ1 _)).indicator
          ((h.meas_Hs _).diff (h.meas_Hs _))

end OMA.Aux285378c2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open OMA.S_mo_285378_c2

namespace OMA.Aux285378c2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {x : Ω → ℝ} {b σ : ℝ}

/-- the displacement `X_t - x` -/
noncomputable def disp (b σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := b * t + σ * W t ω

omit [IsProbabilityMeasure P] in
lemma Good.meas_disp (h : Good P W x) (t : ℝ≥0) : Measurable (disp b σ W t) :=
  ((h.hW t).const_mul σ).const_add _

omit [IsProbabilityMeasure P] in
lemma Good.law_disp (h : Good P W x) (t : ℝ≥0) : P.map (disp b σ W t) = jump b σ t := by
  rw [← jump_eq, ← (h.bm.hasLaw_eval t).map_eq, Measure.map_map (by fun_prop) (h.hW t)]
  rfl

lemma Good.law_pair (h : Good P W x) (t : ℝ≥0) :
    P.map (fun ω => (x ω, disp b σ W t ω)) = (P.map x).prod (jump b σ t) := by
  have hxV : IndepFun x (disp b σ W t) P := by
    have hev : Measurable (fun f : ℝ≥0 → ℝ => b * (t : ℝ) + σ * f t) := by fun_prop
    exact h.ind.comp (φ := id) measurable_id hev
  rw [(indepFun_iff_map_prod_eq_prod_map_map h.hx.aemeasurable (h.meas_disp t).aemeasurable).1 hxV,
    h.law_disp]

lemma Good.free_bounds (h : Good P W x) (hi : Init P x m0) {t : ℝ≥0} {y0 r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hbt : |b| * t ≤ r) (h0 : 4 * r ≤ y0) (h1 : 4 * r ≤ 1 - y0)
    (hc : ∀ z, |z - y0| < 4 * r → |m0 z - m0 y0| ≤ ε) {A : Set ℝ} (hAm : MeasurableSet A)
    (hA : A ⊆ Metric.ball y0 r) :
    P.real (Gs x ∩ X b σ W x t ⁻¹' A) ≤ (m0 y0 + ε + 2 * (|σ| * √t) / r ^ 2) * volume.real A ∧
      (m0 y0 - ε) * (1 - P.real {ω | 2 * r ≤ |disp b σ W t ω|}) * volume.real A
        ≤ P.real (Gs x ∩ X b σ W x t ⁻¹' A) := by
  have hXm := h.meas_X (b := b) (σ := σ) t
  have hVm := h.meas_disp (b := b) (σ := σ) t
  have hAfin : volume A ≠ ⊤ := ((measure_mono hA).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  set K : ℝ := 2 * (|σ| * √t) / r ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hM := hi.nonneg y0
  set D : Set Ω := {ω | 2 * r ≤ |disp b σ W t ω|} with hD
  have hDm : MeasurableSet D := measurableSet_le measurable_const (measurable_norm.comp hVm)
  set B : Set ℝ := {v | 2 * r ≤ |v|} with hB
  have hBm : MeasurableSet B := measurableSet_le measurable_const measurable_norm
  have := Measure.isProbabilityMeasure_map (μ := P) h.hx.aemeasurable
  have hpm : Measurable fun ω => (x ω, disp b σ W t ω) := h.hx.prodMk hVm
  have eX : ∀ ω, X b σ W x t ω = x ω + disp b σ W t ω := fun ω => by unfold X disp; ring
  let Q : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.1 + p.2 ∈ A}
  have hQ : MeasurableSet Q := (measurable_fst measurableSet_Ioo).inter ((measurable_fst.add measurable_snd) hAm)
  -- near part, fibres over the displacement
  have near : P ((Gs x ∩ X b σ W x t ⁻¹' A) \ D)
      = ∫⁻ v in Bᶜ, (∫⁻ z in (fun z => z + v) ⁻¹' A, ENNReal.ofReal (m0 z)) ∂(jump b σ t) := by
    have e : (Gs x ∩ X b σ W x t ⁻¹' A) \ D
        = (fun ω => (x ω, disp b σ W t ω)) ⁻¹' (Q ∩ Prod.snd ⁻¹' Bᶜ) := by
      ext ω
      change ((_ ∧ X b σ W x t ω ∈ A) ∧ _) ↔ ((_ ∧ _) ∧ _)
      rw [eX]
      rfl
    rw [e, ← Measure.map_apply hpm (hQ.inter (measurable_snd hBm.compl)), h.law_pair,
      Measure.prod_apply_symm (hQ.inter (measurable_snd hBm.compl)), ← lintegral_indicator hBm.compl]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ Bᶜ
    · rw [indicator_of_mem hv]
      have e2 : (fun z => (z, v)) ⁻¹' (Q ∩ Prod.snd ⁻¹' Bᶜ) = (fun z => z + v) ⁻¹' A := by
        ext z
        refine ⟨fun hz => hz.1.2, fun hz => ⟨⟨?_, hz⟩, hv⟩⟩
        have h3 := hA hz
        have h4 : |v| < 2 * r := not_le.1 hv
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h3
        rw [abs_lt] at h4
        change 0 < z ∧ z < 1
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
      rw [e2, hi.law, withDensity_apply _ ((measurable_add_const v) hAm)]
    · rw [indicator_of_notMem hv]
      have e2 : (fun z => (z, v)) ⁻¹' (Q ∩ Prod.snd ⁻¹' Bᶜ) = ∅ := by
        ext z
        exact ⟨fun hz => hv hz.2, fun hz => hz.elim⟩
      rw [e2, measure_empty]
  have hclose : ∀ v ∈ Bᶜ, ∀ z ∈ (fun z => z + v) ⁻¹' A, |m0 z - m0 y0| ≤ ε := by
    intro v hv z hz
    have h3 := hA hz
    have h4 : |v| < 2 * r := not_le.1 hv
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h3
    rw [abs_lt] at h4
    apply hc
    rw [abs_lt]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hvol : ∀ v : ℝ, volume ((fun z => z + v) ⁻¹' A) = volume A := fun v =>
    measure_preimage_add_right volume v A
  have near_le : P ((Gs x ∩ X b σ W x t ⁻¹' A) \ D) ≤ ENNReal.ofReal (m0 y0 + ε) * volume A := by
    rw [near]
    calc _ ≤ ∫⁻ v in Bᶜ, ENNReal.ofReal (m0 y0 + ε) * volume A ∂(jump b σ t) := by
          refine setLIntegral_mono measurable_const fun v hv => ?_
          calc _ ≤ ∫⁻ z in (fun z => z + v) ⁻¹' A, ENNReal.ofReal (m0 y0 + ε) :=
                setLIntegral_mono measurable_const fun z hz =>
                  ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hclose v hv z hz)).2])
            _ = _ := by rw [setLIntegral_const, hvol]
      _ = ENNReal.ofReal (m0 y0 + ε) * volume A * jump b σ t Bᶜ := setLIntegral_const _ _
      _ ≤ _ := mul_le_of_le_one_right' prob_le_one
  have near_ge : ENNReal.ofReal (m0 y0 - ε) * volume A * P Dᶜ ≤ P ((Gs x ∩ X b σ W x t ⁻¹' A) \ D) := by
    rw [near]
    have e3 : P Dᶜ = jump b σ t Bᶜ := by
      rw [← h.law_disp, Measure.map_apply hVm hBm.compl]; rfl
    rw [e3, ← setLIntegral_const]
    refine setLIntegral_mono' hBm.compl fun v hv => ?_
    rw [← hvol v, ← setLIntegral_const]
    exact setLIntegral_mono' ((measurable_add_const v) hAm) fun z hz =>
      ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hclose v hv z hz)).1])
  have far : P ((Gs x ∩ X b σ W x t ⁻¹' A) ∩ D) ≤ ENNReal.ofReal K * volume A := by
    have hsub : (Gs x ∩ X b σ W x t ⁻¹' A) ∩ D
        ⊆ (fun ω => (x ω, disp b σ W t ω)) ⁻¹' (Q ∩ Prod.snd ⁻¹' B) := by
      rintro ω ⟨⟨a1, a2⟩, a3⟩
      refine ⟨⟨a1, ?_⟩, a3⟩
      change x ω + disp b σ W t ω ∈ A
      rw [← eX]; exact a2
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hpm (hQ.inter (measurable_snd hBm)), h.law_pair,
      Measure.prod_apply (hQ.inter (measurable_snd hBm))]
    calc _ ≤ ∫⁻ _z, ENNReal.ofReal K * volume A ∂(P.map x) := by
          refine lintegral_mono fun z => ?_
          have hs : Prod.mk z ⁻¹' (Q ∩ Prod.snd ⁻¹' B) ⊆ ((fun v => z + v) ⁻¹' A) ∩ B :=
            fun v hv => ⟨hv.1.2, hv.2⟩
          refine (measure_mono hs).trans ((jump_small b σ le_rfl hr hbt fun v hv => hv.2).trans ?_)
          refine mul_le_mul_right ((measure_mono inter_subset_left).trans_eq ?_) _
          rw [measure_preimage_add]
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have rl : P.real ((Gs x ∩ X b σ W x t ⁻¹' A) \ D) ≤ (m0 y0 + ε) * volume.real A := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin) near_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  have rf : P.real ((Gs x ∩ X b σ W x t ⁻¹' A) ∩ D) ≤ K * volume.real A := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin) far
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0] at this
  have rg : (ENNReal.ofReal (m0 y0 - ε)).toReal * volume.real A * P.real Dᶜ
      ≤ P.real ((Gs x ∩ X b σ W x t ⁻¹' A) \ D) := by
    have := ENNReal.toReal_mono (measure_ne_top P _) near_ge
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at this
  constructor
  · have := measureReal_inter_add_sdiff (μ := P) (s := Gs x ∩ X b σ W x t ⁻¹' A) hDm
    rw [← this]
    linarith
  · refine le_trans ?_ (rg.trans (measureReal_mono sdiff_subset))
    rw [probReal_compl_eq_one_sub hDm]
    have a1 : 0 ≤ 1 - P.real D := sub_nonneg.2 measureReal_le_one
    have a2 : m0 y0 - ε ≤ (ENNReal.ofReal (m0 y0 - ε)).toReal := by
      rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    have a3 : 0 ≤ volume.real A := measureReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_right a2 (mul_nonneg a1 a3)]

lemma Good.disp_lim (h : Good P W x) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ≥0 => P.real {ω | r ≤ |disp b σ W t ω|}) (𝓝 0) (𝓝 0) := by
  have hm : ∀ t, MeasurableSet {ω | r ≤ |disp b σ W t ω|} := fun t =>
    measurableSet_le measurable_const (measurable_norm.comp (h.meas_disp t))
  have l2 : Tendsto (fun t : ℝ≥0 => ∫ ω, ({ω | r ≤ |disp b σ W t ω|}).indicator (fun _ => (1 : ℝ)) ω ∂P)
      (𝓝 0) (𝓝 (∫ ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => Eventually.of_forall fun ω => ?_)
      (integrable_const _) (Eventually.of_forall fun ω => ?_)
    · exact (measurable_const.indicator (hm t)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
      exact indicator_le_self' (fun _ _ => zero_le_one) ω
    · refine tendsto_const_nhds.congr' ?_
      have hW := h.cont ω
      have hc : Continuous fun t : ℝ≥0 => |disp b σ W t ω| := by unfold disp; fun_prop
      have h3 := hc.tendsto 0
      have e0 : |disp b σ W 0 ω| = 0 := by simp [disp, h.zero ω]
      rw [e0] at h3
      filter_upwards [h3.eventually (gt_mem_nhds hr)] with t ht
      rw [indicator_of_notMem]
      exact not_le.2 ht
  have e : ∀ t : ℝ≥0, ∫ ω, ({ω | r ≤ |disp b σ W t ω|}).indicator (fun _ => (1 : ℝ)) ω ∂P
      = P.real {ω | r ≤ |disp b σ W t ω|} := fun t => by rw [integral_indicator (hm t)]; simp
  simp only [e] at l2
  simpa using l2

lemma Good.point_lim (h : Good P W x) (hi : Init P x m0) (hσ : 0 < σ) {y0 : ℝ}
    (hy0 : y0 ∈ Ioo (0 : ℝ) 1) (hc : ContinuousAt m0 y0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ t : ℝ≥0 in 𝓝 0, 0 < t → ∀ y ∈ Metric.ball y0 r,
      |U b σ (coef b σ m0) t y - m0 y0| ≤ 3 * ε := by
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hc⟩ := hc ε hε
  set r := min δ (min y0 (1 - y0)) / 4 with hrdef
  have hr : 0 < r := by
    have : 0 < min δ (min y0 (1 - y0)) := lt_min hδ (lt_min hy0.1 (by linarith [hy0.2]))
    positivity
  have r1 : 4 * r ≤ δ := by rw [hrdef]; linarith [min_le_left δ (min y0 (1 - y0))]
  have r2 : 4 * r ≤ y0 := by
    rw [hrdef]; linarith [min_le_right δ (min y0 (1 - y0)), min_le_left y0 (1 - y0)]
  have r3 : 4 * r ≤ 1 - y0 := by
    rw [hrdef]; linarith [min_le_right δ (min y0 (1 - y0)), min_le_right y0 (1 - y0)]
  have hc' : ∀ z, |z - y0| < 4 * r → |m0 z - m0 y0| ≤ ε := fun z hz => by
    have := hc (x := z) (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  have hM := hi.nonneg y0
  have E1 : ∀ᶠ t : ℝ≥0 in 𝓝 0, |b| * t < r := by
    have : Continuous fun t : ℝ≥0 => |b| * (t : ℝ) := by fun_prop
    have h1 := this.tendsto 0
    simp only [NNReal.coe_zero, mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hr)
  have E2' : ∀ᶠ t : ℝ≥0 in 𝓝 0, 2 * (|σ| * √t) / r ^ 2 < ε := by
    have : Continuous fun t : ℝ≥0 => 2 * (|σ| * √(t : ℝ)) / r ^ 2 := by fun_prop
    have h1 := this.tendsto 0
    simp only [NNReal.coe_zero, Real.sqrt_zero, mul_zero, zero_div] at h1
    exact h1.eventually (gt_mem_nhds hε)
  have E3 : ∀ᶠ t : ℝ≥0 in 𝓝 0, m0 y0 * P.real {ω | 2 * r ≤ |disp b σ W t ω|} < ε := by
    have h1 := (h.disp_lim (b := b) (σ := σ) (by linarith : 0 < 2 * r)).const_mul (m0 y0)
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hε)
  refine ⟨r, hr, ?_⟩
  filter_upwards [E1, E2', E3] with t e1 e2 e3 ht y hy
  obtain ⟨hpos, hlaw⟩ := h.intLaw_eq (b := b) hi hσ ht
  have hUc := continuous_U (b := b) hσ (hi.poly (b := b) (σ := σ) h) (by exact_mod_cast ht : (0 : ℝ) < t)
  set u := U b σ (coef b σ m0) t with hu
  have hXm := h.meas_X (b := b) (σ := σ) t
  have hball : Metric.ball y0 r ⊆ Ioo (0 : ℝ) 1 := fun z hz => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    constructor <;> linarith [hz.1, hz.2]
  have hpos_vol : ∀ A : Set ℝ, IsOpen A → y ∈ A → A ⊆ Metric.ball y0 r →
      0 < volume.real A := fun A hA hyA hAs =>
    ENNReal.toReal_pos (hA.measure_pos volume ⟨y, hyA⟩).ne'
      ((measure_mono hAs).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  have hint : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Metric.ball y0 r →
      P.real ((Gs x \ Hs b σ W x t) ∩ X b σ W x t ⁻¹' A) = ∫ z in A, u z := by
    intro A hA hAs
    have a1 : intLaw P b σ W x t A = P ((Gs x \ Hs b σ W x t) ∩ X b σ W x t ⁻¹' A) := by
      unfold intLaw
      rw [Measure.map_apply hXm hA, Measure.restrict_apply (hXm hA), inter_comm]
    have a2 : intLaw P b σ W x t A = ∫⁻ z in A, ENNReal.ofReal (u z) := by
      rw [hlaw, withDensity_apply _ hA, Measure.restrict_restrict hA,
        inter_eq_left.2 (hAs.trans hball)]
    have a3 : ∫ z in A, u z = (∫⁻ z in A, ENNReal.ofReal (u z)).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_mem hA).mono fun z hz => hpos z (hball (hAs hz))) hUc.aestronglyMeasurable
    rw [a3, ← a2, a1]
    rfl
  have hui : ∀ A : Set ℝ, A ⊆ Metric.ball y0 r → IntegrableOn u A := fun A hAs =>
    (hUc.integrableOn_Icc (a := 0) (b := 1)).mono_set ((hAs.trans hball).trans Ioo_subset_Icc_self)
  have hafin : ∀ A : Set ℝ, A ⊆ Metric.ball y0 r → volume A ≠ ⊤ := fun A hAs =>
    ((measure_mono hAs).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  rw [abs_le]
  constructor
  · by_contra hcon
    push Not at hcon
    have hlt : u y < m0 y0 - 3 * ε := by linarith
    set A : Set ℝ := {z | u z < m0 y0 - 3 * ε} ∩ Metric.ball y0 r with hAdef
    have hAo : IsOpen A := (isOpen_lt hUc continuous_const).inter Metric.isOpen_ball
    have hAs : A ⊆ Metric.ball y0 r := inter_subset_right
    have hv := hpos_vol A hAo ⟨hlt, hy⟩ hAs
    have b1 := (h.free_bounds (b := b) (σ := σ) hi hr hε e1.le r2 r3 hc' hAo.measurableSet hAs).2
    have b2 := h.exit_small (b := b) (σ := σ) hr e1.le r2 r3 hAo.measurableSet hAs
    have b3 : ∫ z in A, u z ≤ (m0 y0 - 3 * ε) * volume.real A := by
      have := setIntegral_mono_on (hui A hAs) (integrableOn_const (hafin A hAs)) hAo.measurableSet
        (fun z hz => hz.1.le : ∀ z ∈ A, u z ≤ m0 y0 - 3 * ε)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    rw [← hint A hAo.measurableSet hAs] at b3
    have b4 : P.real (Gs x ∩ X b σ W x t ⁻¹' A) ≤ P.real ((Gs x \ Hs b σ W x t) ∩ X b σ W x t ⁻¹' A)
        + P.real (Hs b σ W x t ∩ X b σ W x t ⁻¹' A) := by
      refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
      by_cases h2 : ω ∈ Hs b σ W x t
      · exact Or.inr ⟨h2, hω.2⟩
      · exact Or.inl ⟨⟨hω.1, h2⟩, hω.2⟩
    set θ := P.real {ω | 2 * r ≤ |disp b σ W t ω|}
    have hθ : 0 ≤ θ := measureReal_nonneg
    have b5 : (m0 y0 - ε) * (1 - θ) * volume.real A
        ≤ (m0 y0 - 3 * ε + 2 * (|σ| * √t) / r ^ 2) * volume.real A := by linarith
    have b6 := le_of_mul_le_mul_right b5 hv
    nlinarith [mul_nonneg hε.le hθ]
  · by_contra hcon
    push Not at hcon
    have hlt : m0 y0 + 3 * ε < u y := by linarith
    set A : Set ℝ := {z | m0 y0 + 3 * ε < u z} ∩ Metric.ball y0 r with hAdef
    have hAo : IsOpen A := (isOpen_lt continuous_const hUc).inter Metric.isOpen_ball
    have hAs : A ⊆ Metric.ball y0 r := inter_subset_right
    have hv := hpos_vol A hAo ⟨hlt, hy⟩ hAs
    have b1 := (h.free_bounds (b := b) (σ := σ) hi hr hε e1.le r2 r3 hc' hAo.measurableSet hAs).1
    have b3 : (m0 y0 + 3 * ε) * volume.real A ≤ ∫ z in A, u z := by
      have := setIntegral_mono_on (integrableOn_const (hafin A hAs)) (hui A hAs) hAo.measurableSet
        (fun z hz => hz.1.le : ∀ z ∈ A, m0 y0 + 3 * ε ≤ u z)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    rw [← hint A hAo.measurableSet hAs] at b3
    have b4 : P.real ((Gs x \ Hs b σ W x t) ∩ X b σ W x t ⁻¹' A) ≤ P.real (Gs x ∩ X b σ W x t ⁻¹' A) :=
      measureReal_mono fun ω hω => ⟨hω.1.1, hω.2⟩
    have b6 := le_of_mul_le_mul_right (b3.trans (b4.trans b1)) hv
    linarith

lemma Good.joint_lim (h : Good P W x) (hi : Init P x m0) (hσ : 0 < σ) {y0 : ℝ}
    (hy0 : y0 ∈ Ioo (0 : ℝ) 1) (hc : ContinuousAt m0 y0) :
    Tendsto (fun p : ℝ × ℝ => U b σ (coef b σ m0) p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y0) (𝓝 (m0 y0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, ht⟩ := h.point_lim (b := b) hi hσ hy0 hc (by linarith : 0 < ε / 4)
  have h2 : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (continuous_real_toNNReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    rwa [Real.toNNReal_zero] at this
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ Metric.ball y0 r,
      |U b σ (coef b σ m0) t y - m0 y0| ≤ 3 * (ε / 4) := by
    filter_upwards [h2.eventually ht, self_mem_nhdsWithin] with t h4 h5
    have h6 : (0 : ℝ) < t := h5
    have := h4 (Real.toNNReal_pos.2 h6)
    rwa [Real.coe_toNNReal t h6.le] at this
  have h4 : ∀ᶠ y in 𝓝 y0, y ∈ Metric.ball y0 r := Metric.ball_mem_nhds y0 hr
  filter_upwards [h3.prod_mk h4] with p hp
  rw [Real.dist_eq]
  have := hp.1 p.2 hp.2
  linarith

end OMA.Aux285378c2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open OMA.S_mo_285378_c2

namespace OMA.Aux285378c2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {x : Ω → ℝ} {b σ : ℝ}

omit [IsProbabilityMeasure P] in
/-- a Brownian motion agrees almost surely, at all times at once, with one that has measurable
coordinates, continuous paths everywhere and starts at `0` everywhere -/
lemma good_version (hB : IsBrownianReal W P) (hx : Measurable x)
    (hi : IndepFun x (fun ω t => W t ω) P) :
    ∃ W' : ℝ≥0 → Ω → ℝ, Good P W' x ∧ ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω := by
  classical
  let V : ℝ≥0 → Ω → ℝ := fun t => (hB.aemeasurable t).mk (W t)
  have hV : ∀ t, Measurable (V t) := fun t => (hB.aemeasurable t).measurable_mk
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) ∧ W 0 ω = 0 ∧ ∀ k, W (d k) ω = V (d k) ω := by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero,
      ae_all_iff.2 fun k => (hB.aemeasurable (d k)).ae_eq_mk] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hout : ∀ ω ∉ N, Continuous (fun t => W t ω) ∧ W 0 ω = 0 ∧ ∀ k, W (d k) ω = V (d k) ω :=
    fun ω hω => by
      by_contra hcon
      exact hω (hN hcon)
  let W' : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else W t ω
  have hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω := by
    have : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with ω hω t
    simp only [W', if_neg hω]
  have hc : ∀ ω, Continuous fun t => W' t ω := fun ω => by
    by_cases hω : ω ∈ N
    · simp only [W', if_pos hω]; exact continuous_const
    · simp only [W', if_neg hω]; exact (hout ω hω).1
  refine ⟨W', ⟨fun t => ?_, hc, fun ω => ?_, hx, ?_, ?_⟩, hae⟩
  · have hk : ∀ n : ℕ, ∃ k, dist (d k) t < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hd t _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      exact ⟨k, by rwa [dist_comm]⟩
    choose k hk using hk
    have hlim : Tendsto (fun n => d (k n)) atTop (𝓝 t) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hk n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine measurable_of_tendsto_metrizable (f := fun n ω => if ω ∈ N then 0 else V (d (k n)) ω)
      (fun n => Measurable.ite hNm measurable_const (hV _)) ?_
    rw [tendsto_pi_nhds]
    intro ω
    have h1 := ((hc ω).tendsto t).comp hlim
    refine h1.congr fun n => ?_
    by_cases hω : ω ∈ N
    · simp only [Function.comp, W', if_pos hω]
    · simp only [Function.comp, W', if_neg hω]; exact (hout ω hω).2.2 _
  · by_cases hω : ω ∈ N
    · simp only [W', if_pos hω]
    · simp only [W', if_neg hω]; exact (hout ω hω).2.1
  · exact hB.toIsPreBrownianReal.congr fun t => by
      filter_upwards [hae] with ω hω using (hω t).symm
  · refine hi.congr (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [hae] with ω hω
    funext t
    exact (hω t).symm

omit [MeasurableSpace Ω] in
lemma Y_congr {W' : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ∀ t, W' t ω = W t ω) (t : ℝ≥0) :
    Y b σ W' x t ω = Y b σ W x t ω := by
  have hX : (fun s => X b σ W' x s ω) = fun s => X b σ W x s ω := funext fun s => by unfold X; rw [h]
  exact congrArg (fun f : ℝ≥0 → ℝ => f (min (t : ℝ≥0∞)
    (⨅ s : {s : ℝ≥0 // 0 < s ∧ f s ∉ Ioo (0 : ℝ) 1}, ((s.1 : ℝ≥0) : ℝ≥0∞))).toNNReal) hX

lemma density_unique {u v : ℝ → ℝ} (hu : ContinuousOn u (Ioo (0 : ℝ) 1))
    (hv : ContinuousOn v (Ioo (0 : ℝ) 1)) (hu0 : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ u y)
    (hv0 : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ v y) (hfin : ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (v y) ≠ ⊤)
    (h : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioo (0 : ℝ) 1 →
      ∫⁻ y in A, ENNReal.ofReal (u y) = ∫⁻ y in A, ENNReal.ofReal (v y)) :
    ∀ y ∈ Ioo (0 : ℝ) 1, u y = v y := by
  have hum : AEMeasurable (fun y => ENNReal.ofReal (u y)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hu.aemeasurable measurableSet_Ioo).ennreal_ofReal
  have hvm : AEMeasurable (fun y => ENNReal.ofReal (v y)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hv.aemeasurable measurableSet_Ioo).ennreal_ofReal
  have hI := h _ measurableSet_Ioo le_rfl
  have hae : (fun y => ENNReal.ofReal (u y)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun y => ENNReal.ofReal (v y) := by
    rw [← withDensity_eq_iff hum hvm (by rw [hI]; exact hfin)]
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
    exact h _ (hA.inter measurableSet_Ioo) inter_subset_right
  have hae2 : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with y hy hm
    have := congrArg ENNReal.toReal hy
    rwa [ENNReal.toReal_ofReal (hu0 y hm), ENNReal.toReal_ofReal (hv0 y hm)] at this
  exact Measure.eqOn_open_of_ae_eq hae2 isOpen_Ioo hu hv

noncomputable def sol (b σ : ℝ) (m0 : ℝ → ℝ) (t y : ℝ) : ℝ :=
  if t ≤ 0 then m0 y else U b σ (coef b σ m0) t y

lemma sol_pos (b σ : ℝ) (m0 : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    sol b σ m0 t = U b σ (coef b σ m0) t := by
  funext y
  exact if_neg (not_le.2 ht)

lemma sol_zero (b σ : ℝ) (m0 : ℝ → ℝ) : sol b σ m0 0 = m0 := by
  funext y
  exact if_pos le_rfl

lemma Good.sol_density {W' : ℝ≥0 → Ω → ℝ} (h : Good P W' x) (hi : Init P x m0) (hσ : 0 < σ)
    (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω) : IsInteriorDensity P b σ W x (sol b σ m0) := by
  have hY : ∀ (t : ℝ≥0) (A : Set ℝ), P (Y b σ W x t ⁻¹' A) = P (Y b σ W' x t ⁻¹' A) := fun t A => by
    apply measure_congr
    filter_upwards [hae] with ω hω
    have := Y_congr (x := x) (b := b) (σ := σ) hω t
    exact propext (by change Y b σ W x t ω ∈ A ↔ Y b σ W' x t ω ∈ A; rw [this])
  constructor
  · intro t y hy
    rcases eq_or_ne t 0 with rfl | ht
    · rw [NNReal.coe_zero, sol_zero]; exact hi.nonneg y
    · have ht' : 0 < t := pos_iff_ne_zero.2 ht
      rw [sol_pos b σ m0 (by exact_mod_cast ht')]
      exact (h.intLaw_eq hi hσ ht').1 y hy
  · intro t A hAm hA
    rw [hY]
    rcases eq_or_ne t 0 with rfl | ht
    · rw [NNReal.coe_zero, sol_zero]; exact h.density_zero hi hAm
    · have ht' : 0 < t := pos_iff_ne_zero.2 ht
      rw [sol_pos b σ m0 (by exact_mod_cast ht')]
      exact h.density_pos hi hσ ht' hAm hA

end OMA.Aux285378c2

open OMA.Aux285378c2

theorem OMA.solution : type_of% @OMA.S_mo_285378_c2.main := by
  intro b σ hσ Ω _ P _ W x m0 hB hx hind hm hm0 hlaw
  obtain ⟨W', h, hae⟩ := good_version hB hx hind
  have hi : Init P x m0 := ⟨hm, hm0, hlaw⟩
  have hp := hi.poly (b := b) (σ := σ) h
  have hd := h.sol_density (b := b) hi hσ hae
  refine ⟨sol b σ m0, hd, fun y _ => by rw [sol_zero], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := (h.l1_lim (b := b) (σ := σ) hi)
    have h2 : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := (continuous_real_toNNReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
      rwa [Real.toNNReal_zero] at this
    have h3 := ENNReal.tendsto_ofReal (h1.comp h2)
    rw [ENNReal.ofReal_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht0
    have h4 := h.l1_bound (b := b) hi hσ ht'
    have hUc := continuous_U (b := b) hσ hp ht0
    rw [Real.coe_toNNReal t ht0.le] at h4
    rw [sol_pos b σ m0 ht0, ← ofReal_integral_eq_lintegral_ofReal]
    · refine ENNReal.ofReal_le_ofReal (h4.trans (le_of_eq ?_))
      simp only [Function.comp, Real.coe_toNNReal t ht0.le]
    · exact (((hUc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self).sub
        (hi.integrable hx).integrableOn).abs
    · exact Eventually.of_forall fun _ => abs_nonneg _
  · intro y0 hy0 hc
    refine (h.joint_lim (b := b) hi hσ hy0 hc).congr' ?_
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [h3.prod_mk (Eventually.of_forall fun _ : ℝ => trivial)] with p hp1
    change _ = sol b σ m0 p.1 p.2
    rw [sol_pos b σ m0 hp1.1]
  · refine (U_smooth (b := b) hσ hp).congr fun p hp1 => ?_
    have hp2 : 0 < p.1 := hp1.1
    change sol b σ m0 p.1 p.2 = U b σ (coef b σ m0) p.1 p.2
    rw [sol_pos b σ m0 hp2]
  · intro t ht y _
    have e : (fun s => sol b σ m0 s y) =ᶠ[𝓝 t] fun s => U b σ (coef b σ m0) s y := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [sol_pos b σ m0 hs]
    rw [e.deriv_eq, sol_pos b σ m0 ht]
    exact U_pde hσ hp ht y
  · intro t ht
    have hUc := continuous_U (b := b) hσ hp ht
    have h0 := U_zero (b := b) hσ hp ht
    have h1 := U_one (b := b) hσ hp ht
    rw [sol_pos b σ m0 ht]
    refine ⟨h0, h1, ?_, ?_⟩
    · have := (hUc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [h0] at this
    · have := (hUc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rwa [h1] at this
  · intro t ht y
    rw [sol_pos b σ m0 ht]
    exact U_hasSum (b := b) hσ hp ht y
  · intro m' hm' hc t ht
    have hUc := continuous_U (b := b) hσ hp ht
    have e : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
    have d1 := hd.1 t.toNNReal
    have d2 := hd.2 t.toNNReal
    have d3 := hm'.1 t.toNNReal
    have d4 := hm'.2 t.toNNReal
    rw [e] at d1 d2 d3 d4
    refine density_unique (hc t ht) (by rw [sol_pos b σ m0 ht]; exact hUc.continuousOn) d3 d1 ?_ ?_
    · rw [← d2 _ measurableSet_Ioo le_rfl]
      exact measure_ne_top P _
    · intro A hAm hA
      rw [← d2 A hAm hA, d4 A hAm hA]
