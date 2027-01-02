import OMAStatements.S_arxiv_2404_11550_c2
import Mathlib

/-!
Proof of arxiv-2404.11550-c2. The counterexample and its proof are the contributor's own; the definitions and the
conjecture are those of V. Fantini and C. Rella, Modular resurgent structures, https://arxiv.org/abs/2404.11550.

Idea. Let chi be the odd character modulo 4 and g(y) = sum over odd a of chi(a) log(1 + q^a), q = exp(2 pi i y).
An Euler-Boole summation formula (theorem `boole`) gives the expansion of g at 0 in every closed subsector of the upper
half-plane. The Fourier series of the Bernoulli polynomials turn its coefficients into b(n) = (n-1)! times a power times
a Dirichlet series, so the Borel transform has simple poles at i pi m / 4 and its Stokes constants are the coefficients of
-4 i L(s + 1, chi) (1 - 2^(-s)) zeta(s). Now multiply the Euler factor at 2 of the L-function of g by E(2^(-s)), where
E(x) = 1 + x U(x) and U(2 x) = (1 - 2 x) U(x), U(1) = 0; then E(2^n) = 1 for every n at least 0. The new q-series is the
sum over k of e(k) g(2^k y), where the e(k) are the coefficients of E; it has the same expansion as g and it is different
from g. One median sum cannot be equal to both.
-/

open Complex Filter Topology Asymptotics OMA.S_arxiv_2404_11550_c2

def Sec (δ : ℝ) : Set ℂ := {z : ℂ | δ * ‖z‖ ≤ z.im}

lemma Sec_smul {δ : ℝ} {z : ℂ} (hz : z ∈ Sec δ) {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) * z ∈ Sec δ := by
  simp only [Sec, Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at *
  nlinarith

lemma Sec_zero (δ : ℝ) : (0 : ℂ) ∈ Sec δ := by simp [Sec]

structure Fam (δ c : ℝ) (f : ℕ → ℂ → ℂ) : Prop where
  deriv : ∀ n, ∀ z ∈ Sec δ, HasDerivAt (f n) (f (n + 1) z) z
  bound : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Sec δ, ‖f n z‖ ≤ C * Real.exp (-(c * ‖z‖))

lemma Fam.shift {δ c : ℝ} {f : ℕ → ℂ → ℂ} (h : Fam δ c f) : Fam δ c (fun n => f (n + 1)) :=
  ⟨fun n => h.deriv (n + 1), fun n => h.bound (n + 1)⟩

noncomputable def eps (n : ℕ) (t : ℝ) : ℝ :=
  2 ^ n / (n + 1).factorial * (bernoulliFun (n + 1) ((t + 1) / 2) - bernoulliFun (n + 1) (t / 2))

lemma eps_zero (t : ℝ) : eps 0 t = 1 / 2 := by
  simp [eps, bernoulliFun_one]; ring

lemma eps_ends (n : ℕ) : eps (n + 1) 0 + eps (n + 1) 1 = 0 := by
  have h := bernoulliFun_eval_one (n + 2)
  simp only [eps]
  rw [if_neg (by omega)] at h
  norm_num at h ⊢
  rw [h]; ring

lemma eps_deriv (n : ℕ) (t : ℝ) : HasDerivAt (eps (n + 1)) (eps n t) t := by
  have h1 : HasDerivAt (fun t : ℝ => bernoulliFun (n + 2) ((t + 1) / 2))
      (((n + 2 : ℕ) : ℝ) * bernoulliFun (n + 1) ((t + 1) / 2) * (1 / 2)) t := by
    have := (hasDerivAt_bernoulliFun (n + 2) ((t + 1) / 2)).comp t
      (((hasDerivAt_id t).add_const 1).div_const 2)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun t : ℝ => bernoulliFun (n + 2) (t / 2))
      (((n + 2 : ℕ) : ℝ) * bernoulliFun (n + 1) (t / 2) * (1 / 2)) t := by
    have := (hasDerivAt_bernoulliFun (n + 2) (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    simpa [Function.comp_def] using this
  have h3 := (h1.sub h2).const_mul ((2 : ℝ) ^ (n + 1) / (n + 2).factorial)
  have e : eps n t = (2 : ℝ) ^ (n + 1) / (n + 2).factorial *
      (((n + 2 : ℕ) : ℝ) * bernoulliFun (n + 1) ((t + 1) / 2) * (1 / 2) -
        ((n + 2 : ℕ) : ℝ) * bernoulliFun (n + 1) (t / 2) * (1 / 2)) := by
    simp only [eps]
    rw [Nat.factorial_succ (n + 1)]
    have : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have h' : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at *
    field_simp
    ring
  rw [e]
  exact h3

noncomputable def Asum (f : ℂ → ℂ) (Y : ℂ) (t : ℝ) : ℂ :=
  ∑' j : ℕ, (-1 : ℂ) ^ j * f (((j : ℂ) + t) * Y)

lemma exp_term_le {c x t : ℝ} (hx : 0 ≤ c * x) (j : ℕ) (ht : 0 ≤ t) :
    Real.exp (-(c * ((j + t) * x))) ≤ Real.exp (-(c * x)) ^ j := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ht hx]

lemma geo_bound {x : ℝ} (hx : 0 < x) : (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have h1 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have h2 : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp; ring
    linarith
  calc (1 - Real.exp (-x))⁻¹ ≤ (x / (1 + x))⁻¹ := inv_anti₀ (by positivity) h2
    _ = 1 + x⁻¹ := by field_simp; ring

section
variable {δ c : ℝ} {f : ℕ → ℂ → ℂ}

lemma term_bound {F : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hF : ∀ z ∈ Sec δ, ‖F z‖ ≤ C * Real.exp (-(c * ‖z‖))) {Y : ℂ} (hY : Y ∈ Sec δ) (j : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : ‖F (((j : ℂ) + t) * Y)‖ ≤ C * Real.exp (-(c * ‖Y‖)) ^ j := by
  have h0 : 0 ≤ (j : ℝ) + t := by positivity
  have h1 : ((j : ℂ) + t) * Y = (((j : ℝ) + t : ℝ) : ℂ) * Y := by push_cast; ring
  rw [h1]
  refine (hF _ (Sec_smul hY h0)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (exp_term_le (by positivity) j ht) hC

lemma exp_lt_one' (hc : 0 < c) {Y : ℂ} (h0 : Y ≠ 0) : Real.exp (-(c * ‖Y‖)) < 1 := by
  rw [Real.exp_lt_one_iff]
  have := norm_pos_iff.mpr h0
  nlinarith [mul_pos hc this]

lemma Asum_summable {F : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hF : ∀ z ∈ Sec δ, ‖F z‖ ≤ C * Real.exp (-(c * ‖z‖))) {Y : ℂ} (hY : Y ∈ Sec δ) (h0 : Y ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : Summable (fun j : ℕ => (-1 : ℂ) ^ j * F (((j : ℂ) + t) * Y)) := by
  refine Summable.of_norm_bounded (g := fun j : ℕ => C * Real.exp (-(c * ‖Y‖)) ^ j)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le (exp_lt_one' hc h0)).mul_left C) (fun j => ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact term_bound hC hc hF hY j ht

lemma Asum_split {F : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hF : ∀ z ∈ Sec δ, ‖F z‖ ≤ C * Real.exp (-(c * ‖z‖))) {Y : ℂ} (hY : Y ∈ Sec δ) (h0 : Y ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : Asum F Y t = F (t * Y) - ∑' j : ℕ, (-1 : ℂ) ^ j * F (((j : ℂ) + 1 + t) * Y) := by
  rw [Asum, (Asum_summable hC hc hF hY h0 ht).tsum_eq_zero_add, sub_eq_add_neg, ← tsum_neg]
  congr 1
  · simp
  · refine tsum_congr (fun j => ?_)
    push_cast
    rw [pow_succ]; ring

lemma Asum_base {F : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hF : ∀ z ∈ Sec δ, ‖F z‖ ≤ C * Real.exp (-(c * ‖z‖))) {Y : ℂ} (hY : Y ∈ Sec δ) (h0 : Y ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : ‖Asum F Y t‖ ≤ C * (1 + c⁻¹) * (1 + ‖Y‖⁻¹) := by
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-(c * ‖Y‖))).le (exp_lt_one' hc h0)).mul_left C
  have h1 : ‖Asum F Y t‖ ≤ C * (1 - Real.exp (-(c * ‖Y‖)))⁻¹ := by
    refine tsum_of_norm_bounded hg (fun j => ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact term_bound hC hc hF hY j ht
  have hY' := norm_pos_iff.mpr h0
  have h2 := geo_bound (mul_pos hc hY')
  rw [mul_inv] at h2
  have h3 : 0 < c⁻¹ := by positivity
  have h4 : 0 < ‖Y‖⁻¹ := by positivity
  calc _ ≤ C * (1 - Real.exp (-(c * ‖Y‖)))⁻¹ := h1
    _ ≤ C * ((1 + c⁻¹) * (1 + ‖Y‖⁻¹)) := mul_le_mul_of_nonneg_left (by nlinarith) hC
    _ = _ := by ring

lemma Asum_deriv (hc : 0 < c) (hf : Fam δ c f) {Y : ℂ} (hY : Y ∈ Sec δ) (h0 : Y ≠ 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt (Asum (f 0) Y) (Y * Asum (f 1) Y t) (Set.Icc 0 1) t := by
  obtain ⟨C, hC, hF⟩ := hf.bound 0
  obtain ⟨C1, hC1, hF1⟩ := hf.bound 1
  have key : ∀ (a : ℝ) (s : ℝ), 0 ≤ a + s → HasDerivAt (fun s : ℝ => f 0 (((a : ℂ) + s) * Y))
      (Y * f 1 (((a : ℂ) + s) * Y)) s := by
    intro a s has
    have hm : ((a : ℂ) + s) * Y ∈ Sec δ := by
      have := Sec_smul hY has
      push_cast at this; exact this
    have h1 := hf.deriv 0 _ hm
    have h2 : HasDerivAt (fun w : ℂ => ((a : ℂ) + w) * Y) Y (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).const_add (a : ℂ)).mul_const Y
    have h3 := (h1.comp (s : ℂ) h2).comp_ofReal
    simpa [Function.comp_def, mul_comm] using h3
  have htail : HasDerivAt (fun s : ℝ => ∑' j : ℕ, (-1 : ℂ) ^ j * f 0 (((j : ℂ) + 1 + s) * Y))
      (∑' j : ℕ, (-1 : ℂ) ^ j * (Y * f 1 (((j : ℂ) + 1 + t) * Y))) t := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-1 : ℝ) 2)
      (u := fun j : ℕ => ‖Y‖ * (C1 * Real.exp (-(c * ‖Y‖)) ^ j))
      (g := fun (j : ℕ) (s : ℝ) => (-1 : ℂ) ^ j * f 0 (((j : ℂ) + 1 + s) * Y))
      (g' := fun (j : ℕ) (s : ℝ) => (-1 : ℂ) ^ j * (Y * f 1 (((j : ℂ) + 1 + s) * Y))) (y₀ := 0)
      (((summable_geometric_of_lt_one (Real.exp_pos _).le (exp_lt_one' hc h0)).mul_left C1).mul_left _)
      isOpen_Ioo isPreconnected_Ioo ?_ ?_ ?_ ?_ ?_
    · intro j s hs
      have := (key ((j : ℝ) + 1) s (by have := hs.1; have : (0:ℝ) ≤ j := by positivity
                                       linarith)).const_mul ((-1 : ℂ) ^ j)
      push_cast at this; exact this
    · intro j s hs
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := term_bound hC1 hc hF1 hY j (t := 1 + s) (by have := hs.1; linarith)
      push_cast at this
      rw [add_assoc]; exact this
    · norm_num
    · have := Asum_summable hC hc hF hY h0 (t := 1) (by norm_num)
      simpa using this
    · constructor <;> linarith [ht.1, ht.2]
  have h1 := (key 0 t (by linarith [ht.1])).sub htail
  have h2 : Y * f 1 (((0 : ℝ) + t : ℂ) * Y) - ∑' j : ℕ, (-1 : ℂ) ^ j * (Y * f 1 (((j : ℂ) + 1 + t) * Y))
      = Y * Asum (f 1) Y t := by
    rw [Asum_split hC1 hc hF1 hY h0 ht.1, mul_sub, ← tsum_mul_left]
    congr 1
    · simp
    · exact tsum_congr (fun j => by ring)
  rw [h2] at h1
  refine h1.hasDerivWithinAt.congr (fun s hs => ?_) ?_
  · rw [Asum_split hC hc hF hY h0 hs.1]; simp
  · rw [Asum_split hC hc hF hY h0 ht.1]; simp

lemma Asum_ends (hc : 0 < c) (hf : Fam δ c f) {Y : ℂ} (hY : Y ∈ Sec δ) (h0 : Y ≠ 0) :
    Asum (f 0) Y 0 + Asum (f 0) Y 1 = f 0 0 := by
  obtain ⟨C, hC, hF⟩ := hf.bound 0
  rw [Asum_split hC hc hF hY h0 le_rfl]
  simp [Asum]

theorem boole (hc : 0 < c) (N : ℕ) : ∀ f : ℕ → ℂ → ℂ, Fam δ c f → ∃ C : ℝ, 0 ≤ C ∧ ∀ Y ∈ Sec δ, Y ≠ 0 →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Asum (f 0) Y t - ∑ n ∈ Finset.range N, (eps n t : ℂ) * f n 0 * Y ^ n‖ ≤ C * (‖Y‖ ^ N * (1 + ‖Y‖⁻¹)) := by
  induction N with
  | zero =>
    intro f hf
    obtain ⟨C, hC, hF⟩ := hf.bound 0
    refine ⟨C * (1 + c⁻¹), by positivity, fun Y hY h0 t ht => ?_⟩
    simpa using Asum_base hC hc hF hY h0 ht.1
  | succ N ih =>
    intro f hf
    obtain ⟨C, hC, h⟩ := ih _ hf.shift
    refine ⟨2 * C, by positivity, fun Y hY h0 t ht => ?_⟩
    set D : ℝ → ℂ := fun t => Asum (f 0) Y t - ∑ n ∈ Finset.range (N + 1), (eps n t : ℂ) * f n 0 * Y ^ n with hD
    have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt D
        (Y * (Asum (f 1) Y s - ∑ n ∈ Finset.range N, (eps n s : ℂ) * f (n + 1) 0 * Y ^ n)) (Set.Icc 0 1) s := by
      intro s hs
      have hpoly : HasDerivAt (fun s : ℝ => ∑ n ∈ Finset.range (N + 1), (eps n s : ℂ) * f n 0 * Y ^ n)
          (∑ n ∈ Finset.range N, (eps n s : ℂ) * f (n + 1) 0 * Y ^ (n + 1)) s := by
        simp only [Finset.sum_range_succ' _ N, eps_zero]
        refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun n _ => ?_)
        exact (((eps_deriv n s).ofReal_comp).mul_const _).mul_const _
      have := (Asum_deriv hc hf hY h0 hs).sub hpoly.hasDerivWithinAt
      have e : Y * (Asum (f 1) Y s - ∑ n ∈ Finset.range N, (eps n s : ℂ) * f (n + 1) 0 * Y ^ n) =
          Y * Asum (f 1) Y s - ∑ n ∈ Finset.range N, (eps n s : ℂ) * f (n + 1) 0 * Y ^ (n + 1) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun n _ => by rw [pow_succ]; ring
      rw [e]
      exact this
    have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖Y * (Asum (f 1) Y s - ∑ n ∈ Finset.range N, (eps n s : ℂ) * f (n + 1) 0 * Y ^ n)‖
          ≤ C * (‖Y‖ ^ (N + 1) * (1 + ‖Y‖⁻¹)) := by
      intro s hs
      rw [norm_mul]
      calc _ ≤ ‖Y‖ * (C * (‖Y‖ ^ N * (1 + ‖Y‖⁻¹))) :=
            mul_le_mul_of_nonneg_left (h Y hY h0 s hs) (norm_nonneg _)
        _ = _ := by rw [pow_succ]; ring
    set K := C * (‖Y‖ ^ (N + 1) * (1 + ‖Y‖⁻¹)) with hK
    have hK0 : 0 ≤ K := by positivity
    have hmv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖D s - D 0‖ ≤ K := by
      intro s hs
      have := norm_image_sub_le_of_norm_deriv_le_segment' hder (fun x hx => hM x (Set.Ico_subset_Icc_self hx)) s hs
      nlinarith [hs.1, hs.2]
    have hends : D 0 + D 1 = 0 := by
      have e1 := Asum_ends hc hf hY h0
      have e2 : ∀ u v w x : ℂ, u - v + (w - x) = (u + w) - (v + x) := fun _ _ _ _ => by ring
      simp only [hD]
      rw [e2, e1, ← Finset.sum_add_distrib, Finset.sum_range_succ']
      have : ∀ n ∈ Finset.range N, (eps (n + 1) 0 : ℂ) * f (n + 1) 0 * Y ^ (n + 1)
          + (eps (n + 1) 1 : ℂ) * f (n + 1) 0 * Y ^ (n + 1) = 0 := by
        intro n _
        have := eps_ends n
        have h' : (eps (n + 1) 0 : ℂ) + eps (n + 1) 1 = 0 := by exact_mod_cast this
        linear_combination (f (n + 1) 0 * Y ^ (n + 1)) * h'
      rw [Finset.sum_eq_zero this]
      simp only [eps_zero]; push_cast; ring
    have h1 := hmv 1 (by simp)
    have h2 : ‖D 0‖ ≤ K := by
      have : D 1 - D 0 = -(2 * D 0) := by linear_combination hends
      rw [this, norm_neg, norm_mul] at h1
      norm_num at h1
      nlinarith [norm_nonneg (D 0)]
    have h3 := hmv t ht
    calc ‖D t‖ = ‖(D t - D 0) + D 0‖ := by ring_nf
      _ ≤ ‖D t - D 0‖ + ‖D 0‖ := norm_add_le _ _
      _ ≤ 2 * K := by linarith
      _ = _ := by rw [hK]; ring

theorem boole' (hc : 0 < c) (hf : Fam δ c f) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y ∈ Sec δ, Y ≠ 0 →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Asum (f 0) Y t - ∑ n ∈ Finset.range N, (eps n t : ℂ) * f n 0 * Y ^ n‖ ≤ C * ‖Y‖ ^ N := by
  obtain ⟨C1, hC1, h1⟩ := boole hc N f hf
  obtain ⟨C2, hC2, h2⟩ := boole hc (N + 1) f hf
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(eps N t : ℂ) * f N 0‖ ≤ E := by
    have hcont : Continuous (fun t : ℝ => (eps N t : ℂ) * f N 0) := by
      have : Continuous (eps N) := by
        rcases N with _ | n
        · have : eps 0 = fun _ => 1 / 2 := funext eps_zero
          rw [this]; exact continuous_const
        · exact continuous_iff_continuousAt.mpr fun t => (eps_deriv n t).continuousAt
      fun_prop
    exact isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 (by simp))
  refine ⟨2 * C1 + 2 * C2 + E, by positivity, fun Y hY h0 t ht => ?_⟩
  have hp := norm_pos_iff.mpr h0
  have hpN : 0 < ‖Y‖ ^ N := by positivity
  rcases le_total 1 ‖Y‖ with h | h
  · refine (h1 Y hY h0 t ht).trans ?_
    have : ‖Y‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    have h5 : ‖Y‖ ^ N * (1 + ‖Y‖⁻¹) ≤ ‖Y‖ ^ N * 2 := mul_le_mul_of_nonneg_left (by linarith) hpN.le
    nlinarith [mul_le_mul_of_nonneg_left h5 hC1, mul_nonneg hC2 hpN.le, mul_nonneg hE0 hpN.le]
  · have e := h2 Y hY h0 t ht
    rw [Finset.sum_range_succ] at e
    have h6 : ‖Y‖ ^ (N + 1) * (1 + ‖Y‖⁻¹) ≤ ‖Y‖ ^ N * 2 := by
      have : ‖Y‖ ^ (N + 1) * (1 + ‖Y‖⁻¹) = ‖Y‖ ^ N * (‖Y‖ + 1) := by rw [pow_succ]; field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hpN.le
    have h7 : ‖(eps N t : ℂ) * f N 0 * Y ^ N‖ ≤ E * ‖Y‖ ^ N := by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (hE t ht) hpN.le
    calc _ = ‖(Asum (f 0) Y t - (∑ n ∈ Finset.range N, (eps n t : ℂ) * f n 0 * Y ^ n
              + (eps N t : ℂ) * f N 0 * Y ^ N)) + (eps N t : ℂ) * f N 0 * Y ^ N‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ C2 * (‖Y‖ ^ N * 2) + E * ‖Y‖ ^ N := add_le_add (e.trans (mul_le_mul_of_nonneg_left h6 hC2)) h7
      _ ≤ _ := by nlinarith [mul_nonneg hC1 hpN.le]
end

noncomputable def ee (z : ℂ) : ℂ := cexp (2 * Real.pi * I * z)
noncomputable def uu (z : ℂ) : ℂ := ee z / (1 + ee z)
noncomputable def PP : ℕ → Polynomial ℂ
  | 0 => Polynomial.C (2 * Real.pi * I) * Polynomial.X
  | n + 1 => Polynomial.derivative (PP n) * (Polynomial.C (2 * Real.pi * I) * Polynomial.X * (1 - Polynomial.X))
noncomputable def FF : ℕ → ℂ → ℂ
  | 0 => fun z => Complex.log (1 + ee z)
  | n + 1 => fun z => (PP n).eval (uu z)
noncomputable def GG (n : ℕ) (z : ℂ) : ℂ := (2 * Real.pi * I) ^ n * ee z

lemma norm_ee (z : ℂ) : ‖ee z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [ee, Complex.norm_exp]; congr 1; simp

lemma re_ee (z : ℂ) : (ee z).re = Real.exp (-(2 * Real.pi * z.im)) * Real.cos (2 * Real.pi * z.re) := by
  rw [ee, Complex.exp_re]; congr 2 <;> simp

lemma ee_zero : ee 0 = 1 := by simp [ee]

lemma ee_deriv (z : ℂ) : HasDerivAt ee (2 * Real.pi * I * ee z) z := by
  have h2 : HasDerivAt ee (cexp (2 * Real.pi * I * z) * (2 * Real.pi * I * 1)) z :=
    ((hasDerivAt_id z).const_mul (2 * Real.pi * I : ℂ)).cexp
  have e : 2 * Real.pi * I * ee z = cexp (2 * Real.pi * I * z) * (2 * Real.pi * I * 1) := by rw [ee]; ring
  rw [e]; exact h2

lemma Sec_im {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ Sec δ) : 0 ≤ z.im :=
  le_trans (by positivity) hz

lemma norm_ee_le {δ : ℝ} {z : ℂ} (hz : z ∈ Sec δ) : ‖ee z‖ ≤ Real.exp (-(2 * Real.pi * δ * ‖z‖)) := by
  rw [norm_ee]
  apply Real.exp_le_exp.mpr
  have hz' : δ * ‖z‖ ≤ z.im := hz
  nlinarith [mul_le_mul_of_nonneg_left hz' Real.two_pi_pos.le]

lemma lower {δ : ℝ} (hδ : 0 < δ) : ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ Sec δ, κ ≤ (1 + ee z).re := by
  have hlt : Real.exp (-(2 * Real.pi * (δ / 4))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := Real.pi_pos
    have : 0 < 2 * Real.pi * (δ / 4) := by positivity
    linarith
  refine ⟨1 - Real.exp (-(2 * Real.pi * (δ / 4))), by linarith, fun z hz => ?_⟩
  have hz' : δ * ‖z‖ ≤ z.im := hz
  rw [Complex.add_re, Complex.one_re]
  rcases le_total (δ / 4) z.im with h | h
  · have h1 : -‖ee z‖ ≤ (ee z).re := by
      have := Complex.abs_re_le_norm (ee z)
      linarith [neg_abs_le (ee z).re]
    have h2 : ‖ee z‖ ≤ Real.exp (-(2 * Real.pi * (δ / 4))) := by
      rw [norm_ee]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left h Real.two_pi_pos.le]
    linarith
  · have h1 : |z.re| ≤ 1 / 4 := by
      have := Complex.abs_re_le_norm z
      have h3 : ‖z‖ ≤ 1 / 4 := by
        by_contra h4
        push Not at h4
        nlinarith
      linarith
    have h2 : 0 ≤ Real.cos (2 * Real.pi * z.re) := by
      apply Real.cos_nonneg_of_mem_Icc
      have := abs_le.mp h1
      constructor <;> nlinarith [Real.pi_pos]
    rw [re_ee]
    have := mul_nonneg (Real.exp_pos (-(2 * Real.pi * z.im))).le h2
    linarith [Real.exp_pos (-(2 * Real.pi * (δ / 4)))]

lemma uu_deriv {z : ℂ} (h : 1 + ee z ≠ 0) :
    HasDerivAt uu (2 * Real.pi * I * uu z * (1 - uu z)) z := by
  have h1 := (ee_deriv z).div ((ee_deriv z).const_add 1) h
  have e : 2 * Real.pi * I * uu z * (1 - uu z) =
      (2 * Real.pi * I * ee z * (1 + ee z) - ee z * (2 * Real.pi * I * ee z)) / (1 + ee z) ^ 2 := by
    rw [uu]; field_simp
  rw [e]; exact h1

lemma PP_eval_zero (n : ℕ) : (PP n).eval 0 = 0 := by
  cases n <;> simp [PP]

lemma FF_fam {δ : ℝ} (hδ : 0 < δ) : Fam δ (2 * Real.pi * δ) FF := by
  obtain ⟨κ, hκ, hl⟩ := lower hδ
  have hne : ∀ z ∈ Sec δ, 1 + ee z ≠ 0 := by
    intro z hz h
    have := hl z hz
    rw [h] at this; simp at this; linarith
  have hnorm : ∀ z ∈ Sec δ, κ ≤ ‖1 + ee z‖ := fun z hz => (hl z hz).trans (Complex.re_le_norm _)
  have hle1 : ∀ z ∈ Sec δ, ‖ee z‖ ≤ 1 := by
    intro z hz
    refine (norm_ee_le hz).trans ?_
    rw [Real.exp_le_one_iff]
    have := Real.pi_pos
    have : 0 ≤ 2 * Real.pi * δ * ‖z‖ := by positivity
    linarith
  have huu : ∀ z ∈ Sec δ, ‖uu z‖ ≤ κ⁻¹ * ‖ee z‖ := by
    intro z hz
    rw [uu, norm_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hκ (hnorm z hz)) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · intro n z hz
    have hu := uu_deriv (hne z hz)
    rcases n with _ | n
    · have h1 : HasDerivAt (fun z => Complex.log (1 + ee z)) (2 * Real.pi * I * ee z / (1 + ee z)) z :=
        ((ee_deriv z).const_add 1).clog (Or.inl (lt_of_lt_of_le hκ (hl z hz)))
      have e : FF 1 z = 2 * Real.pi * I * ee z / (1 + ee z) := by
        simp [FF, PP, uu, mul_div_assoc]
      rw [e]; exact h1
    · have h1 := ((PP n).hasDerivAt (uu z)).comp z hu
      have e : FF (n + 2) z = (Polynomial.derivative (PP n)).eval (uu z) * (2 * Real.pi * I * uu z * (1 - uu z)) := by
        simp [FF, PP]
      rw [e]; exact h1
  · intro n
    rcases n with _ | n
    · have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 2 ∩ {w : ℂ | κ ≤ w.re}) :=
        (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := Complex.log)
        (fun w hw => (continuousAt_clog (Or.inl (lt_of_lt_of_le hκ hw.2))).continuousWithinAt)
      have hmem : ∀ z ∈ Sec δ, 1 + ee z ∈ Metric.closedBall (0 : ℂ) 2 ∩ {w : ℂ | κ ≤ w.re} := by
        intro z hz
        refine ⟨?_, hl z hz⟩
        rw [mem_closedBall_zero_iff]
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]; linarith [hle1 z hz]
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hmem 0 (Sec_zero δ)))
      refine ⟨2 * M + 3 / 2, by positivity, fun z hz => ?_⟩
      have h2 : ‖FF 0 z‖ ≤ (2 * M + 3 / 2) * ‖ee z‖ := by
        rcases le_total ‖ee z‖ (1 / 2) with h | h
        · have := Complex.norm_log_one_add_half_le_self h
          simp only [FF]
          nlinarith [norm_nonneg (ee z)]
        · have := hM _ (hmem z hz)
          simp only [FF]
          nlinarith [norm_nonneg (ee z)]
      exact h2.trans (mul_le_mul_of_nonneg_left (norm_ee_le hz) (by positivity))
    · obtain ⟨Q, hQ⟩ : Polynomial.X ∣ PP n := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, PP_eval_zero]
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) κ⁻¹).exists_bound_of_continuousOn
        (f := fun w => Q.eval w) Q.continuous.continuousOn
      have hκ' : 0 < κ⁻¹ := by positivity
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [hκ.le]))
      refine ⟨κ⁻¹ * M, by positivity, fun z hz => ?_⟩
      have h1 := huu z hz
      have h2 : ‖Q.eval (uu z)‖ ≤ M := hM _ (by
        rw [mem_closedBall_zero_iff]
        exact h1.trans (by nlinarith [hle1 z hz]))
      have h3 : FF (n + 1) z = uu z * Q.eval (uu z) := by
        simp only [FF]; rw [hQ]; simp
      rw [h3, norm_mul]
      calc ‖uu z‖ * ‖Q.eval (uu z)‖ ≤ (κ⁻¹ * ‖ee z‖) * M := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = κ⁻¹ * M * ‖ee z‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_ee_le hz) (by positivity)

lemma GG_fam {δ : ℝ} : Fam δ (2 * Real.pi * δ) GG := by
  refine ⟨fun n z _ => ?_, fun n => ⟨‖(2 * Real.pi * I : ℂ) ^ n‖, norm_nonneg _, fun z hz => ?_⟩⟩
  · have := (ee_deriv z).const_mul ((2 * Real.pi * I : ℂ) ^ n)
    have e : GG (n + 1) z = (2 * Real.pi * I : ℂ) ^ n * (2 * Real.pi * I * ee z) := by
      rw [GG, pow_succ]; ring
    rw [e]; exact this
  · rw [GG, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_ee_le hz) (norm_nonneg _)

theorem taylor_fam {δ c : ℝ} (hc : 0 < c) (N : ℕ) : ∀ f : ℕ → ℂ → ℂ, Fam δ c f → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Sec δ,
    ‖f 0 z - ∑ n ∈ Finset.range N, f n 0 / n.factorial * z ^ n‖ ≤ C * ‖z‖ ^ N := by
  induction N with
  | zero =>
    intro f hf
    obtain ⟨C, hC, hF⟩ := hf.bound 0
    refine ⟨C, hC, fun z hz => ?_⟩
    have := hF z hz
    have h1 : Real.exp (-(c * ‖z‖)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ c * ‖z‖ := by positivity
      linarith
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero]
    exact this.trans (mul_le_mul_of_nonneg_left h1 hC)
  | succ N ih =>
    intro f hf
    obtain ⟨C, hC, h⟩ := ih _ hf.shift
    refine ⟨C, hC, fun z hz => ?_⟩
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun s : ℝ => f 0 (s * z) - ∑ n ∈ Finset.range (N + 1), f n 0 / n.factorial * ((s : ℂ) * z) ^ n)
        (z * (f 1 (s * z) - ∑ n ∈ Finset.range N, f (n + 1) 0 / n.factorial * ((s : ℂ) * z) ^ n)) (Set.Icc 0 1) s := by
      intro s hs
      have h2 : HasDerivAt (fun w : ℂ => w * z) z (s : ℂ) := by
        simpa using (hasDerivAt_id (s : ℂ)).mul_const z
      have h1 := (hf.deriv 0 _ (Sec_smul hz hs.1)).comp (s : ℂ) h2
      have h3 : HasDerivAt (fun w : ℂ => ∑ n ∈ Finset.range (N + 1), f n 0 / n.factorial * (w * z) ^ n)
          (∑ n ∈ Finset.range N, z * (f (n + 1) 0 / n.factorial * ((s : ℂ) * z) ^ n)) (s : ℂ) := by
        simp only [Finset.sum_range_succ' _ N, pow_zero]
        refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun n _ => ?_)
        have h4 := ((h2.pow (n + 1)).const_mul (f (n + 1) 0 / ((n + 1).factorial : ℂ)))
        have e : z * (f (n + 1) 0 / n.factorial * ((s : ℂ) * z) ^ n) =
            f (n + 1) 0 / ((n + 1).factorial : ℂ) * (((n + 1 : ℕ) : ℂ) * (s * z) ^ (n + 1 - 1) * z) := by
          rw [Nat.factorial_succ]
          have a1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
          have a2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
          rw [Nat.cast_mul, Nat.add_sub_cancel]
          field_simp
        rw [e]; exact h4
      have h5 := (h1.sub h3).comp_ofReal.hasDerivWithinAt (s := Set.Icc 0 1)
      have e : z * (f 1 (s * z) - ∑ n ∈ Finset.range N, f (n + 1) 0 / n.factorial * ((s : ℂ) * z) ^ n) =
          f 1 (s * z) * z - ∑ n ∈ Finset.range N, z * (f (n + 1) 0 / n.factorial * ((s : ℂ) * z) ^ n) := by
        rw [mul_sub, Finset.mul_sum, mul_comm z (f 1 _)]
      rw [e]; exact h5
    have hb : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ‖z * (f 1 (s * z) - ∑ n ∈ Finset.range N, f (n + 1) 0 / n.factorial * ((s : ℂ) * z) ^ n)‖ ≤ C * ‖z‖ ^ (N + 1) := by
      intro s hs
      have h6 := h _ (Sec_smul hz hs.1)
      have h7 : ‖(s : ℂ) * z‖ ≤ ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
        nlinarith [norm_nonneg z, hs.2]
      rw [norm_mul, pow_succ]
      have h8 : ‖(s : ℂ) * z‖ ^ N ≤ ‖z‖ ^ N := pow_le_pow_left₀ (norm_nonneg _) h7 N
      calc _ ≤ ‖z‖ * (C * ‖z‖ ^ N) :=
            mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h8 hC)) (norm_nonneg _)
        _ = _ := by ring
    have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (by simp)
    simpa [Finset.sum_range_succ'] using this

lemma coeff_unique {c : ℕ → ℂ} (h : ∀ N, ∃ C : ℝ, ∀ z ∈ Sec 1, z ≠ 0 →
    ‖∑ n ∈ Finset.range N, c n * z ^ n‖ ≤ C * ‖z‖ ^ N) (n : ℕ) : c n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨C, hC⟩ := h (n + 1)
    have key : ∀ t : ℝ, 0 < t → ‖c n‖ ≤ C * t := by
      intro t ht
      have hn : ‖(t : ℂ) * I‖ = t := by simp [abs_of_pos ht]
      have hmem : (t : ℂ) * I ∈ Sec 1 := by
        show 1 * ‖(t : ℂ) * I‖ ≤ ((t : ℂ) * I).im
        rw [hn]; simp
      have h1 := hC _ hmem (by simp [ht.ne'])
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by rw [ih k (Finset.mem_range.mp hk), zero_mul]),
        zero_add, norm_mul, norm_pow, hn, pow_succ] at h1
      have : 0 < t ^ n := by positivity
      nlinarith
    have hle : ‖c n‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun e he => ?_
      have hp : 0 < |C| + 1 := by positivity
      have := key (e / (|C| + 1)) (by positivity)
      refine this.trans ?_
      rw [zero_add, mul_div_assoc', div_le_iff₀ hp]
      nlinarith [le_abs_self C]
    exact norm_le_zero_iff.mp hle

lemma FF_coeff (n : ℕ) : FF (n + 1) 0 = 2 * Real.pi * I * n.factorial * eps n 1 * (2 * Real.pi * I) ^ n := by
  have hc : 0 < 2 * Real.pi * (1 : ℝ) := by positivity
  have hA : ∀ z ∈ Sec 1, z ≠ 0 → FF 1 z = 2 * Real.pi * I * Asum (GG 0) z 1 := by
    intro z hz h0
    have hlt : ‖ee z‖ < 1 := (norm_ee_le hz).trans_lt (exp_lt_one' hc h0)
    have h1 : Asum (GG 0) z 1 = ∑' j : ℕ, ee z * (-ee z) ^ j := by
      refine tsum_congr fun j => ?_
      simp only [GG, pow_zero, one_mul, ee]
      rw [neg_pow (cexp _), ← Complex.exp_nat_mul, mul_left_comm (cexp _) ((-1 : ℂ) ^ j), ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_norm_lt_one (by rwa [norm_neg])]
    simp only [FF, PP, uu]
    simp [div_eq_mul_inv]
  have h := coeff_unique (c := fun n => FF (n + 1) 0 / n.factorial - 2 * Real.pi * I * (eps n 1 * (2 * Real.pi * I) ^ n)) (by
    intro N
    obtain ⟨C1, hC1, h1⟩ := taylor_fam hc N _ (FF_fam one_pos).shift
    obtain ⟨C2, hC2, h2⟩ := boole' hc (GG_fam (δ := 1)) N
    refine ⟨C1 + ‖(2 * Real.pi * I : ℂ)‖ * C2, fun z hz h0 => ?_⟩
    have e1 := h1 z hz
    have e2 := h2 z hz h0 1 (by simp)
    have e : ∑ n ∈ Finset.range N, (FF (n + 1) 0 / n.factorial - 2 * Real.pi * I * (eps n 1 * (2 * Real.pi * I) ^ n)) * z ^ n
        = 2 * Real.pi * I * (Asum (GG 0) z 1 - ∑ n ∈ Finset.range N, (eps n 1 : ℂ) * GG n 0 * z ^ n)
          - (FF 1 z - ∑ n ∈ Finset.range N, FF (n + 1) 0 / n.factorial * z ^ n) := by
      rw [hA z hz h0, mul_sub, Finset.mul_sum]
      have : ∀ a b c : ℂ, a - b - (a - c) = c - b := fun _ _ _ => by ring
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [GG, ee_zero]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul_of_nonneg_left e2 (norm_nonneg (2 * Real.pi * I : ℂ))
    linarith) n
  have a1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h' := sub_eq_zero.mp h
  rw [div_eq_iff a1] at h'
  rw [h']; ring

/-- chi4 as a complex sequence -/
noncomputable def x4 (n : ℕ) : ℂ := if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1
noncomputable def o2 (n : ℕ) : ℂ := if n % 2 = 0 then 0 else 1
noncomputable def al (n : ℕ) : ℂ := if n % 2 = 0 then -1 else 1
noncomputable def sh (f : ℕ → ℂ) (n : ℕ) : ℂ := f n / n
noncomputable def TT : ℕ → ℂ := LSeries.convolution (sh x4) o2
noncomputable def RR : ℕ → ℂ := LSeries.convolution x4 (sh al)

lemma x4_norm (n : ℕ) : ‖x4 n‖ ≤ 1 := by unfold x4; split_ifs <;> simp
lemma o2_norm (n : ℕ) : ‖o2 n‖ ≤ 1 := by unfold o2; split_ifs <;> simp
lemma al_norm (n : ℕ) : ‖al n‖ ≤ 1 := by unfold al; split_ifs <;> simp
lemma sh_norm {f : ℕ → ℂ} (h : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) : ‖sh f n‖ ≤ 1 := by
  rcases n with _ | n
  · simp [sh]
  · rw [sh, norm_div, Complex.norm_natCast]
    exact div_le_one_of_le₀ ((h _).trans (by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])) (by positivity)

lemma bdd_summable {f : ℕ → ℂ} (h : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable f s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => h n) hs

lemma TT_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable TT s :=
  (bdd_summable (sh_norm x4_norm) hs).convolution (bdd_summable o2_norm hs)

noncomputable def XX (k : ℕ) : ℂ := LSeries (sh x4) (2 * k : ℕ)
noncomputable def YY (k : ℕ) : ℂ := LSeries o2 (2 * k : ℕ)

lemma TT_L {k : ℕ} (hk : k ≠ 0) : LSeries TT (2 * k : ℕ) = XX k * YY k := by
  have : 1 < ((2 * k : ℕ) : ℂ).re := by
    rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < 2 * k)
  exact LSeries_convolution' (bdd_summable (sh_norm x4_norm) this) (bdd_summable o2_norm this)

lemma sin_diff (m : ℕ) : ((Real.sin (2 * Real.pi * m * (3 / 4)) - Real.sin (2 * Real.pi * m * (1 / 4)) : ℝ) : ℂ) = -2 * x4 m := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ m = 4 * q + r := ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have e1 : 2 * Real.pi * ((4 * q + r : ℕ) : ℝ) * (3 / 4) = r * (3 * Real.pi / 2) + ((3 * q : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  have e2 : 2 * Real.pi * ((4 * q + r : ℕ) : ℝ) * (1 / 4) = r * (Real.pi / 2) + (q : ℕ) * (2 * Real.pi) := by
    push_cast; ring
  rw [e1, e2, Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  interval_cases r
  · simp [x4, show (4 * q) % 2 = 0 by omega]
  · have : x4 (4 * q + 1) = 1 := by
      rw [x4, if_neg (by omega), if_pos (by omega)]
    rw [this]; simp [h3]; norm_num
  · have : x4 (4 * q + 2) = 0 := by rw [x4, if_pos (by omega)]
    rw [this]
    have a1 : ((2 : ℕ) : ℝ) * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by push_cast; ring
    have a2 : ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi := by push_cast; ring
    rw [a1, a2, Real.sin_add_two_pi, Real.sin_pi]; simp
  · have : x4 (4 * q + 3) = -1 := by
      rw [x4, if_neg (by omega), if_neg (by omega)]
    rw [this]
    have a1 : ((3 : ℕ) : ℝ) * (3 * Real.pi / 2) = Real.pi / 2 + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have a2 : ((3 : ℕ) : ℝ) * (Real.pi / 2) = 3 * Real.pi / 2 := by push_cast; ring
    rw [a1, a2, Real.sin_add_nat_mul_two_pi, h3, Real.sin_pi_div_two]; norm_num

lemma cos_diff (m : ℕ) : ((Real.cos (2 * Real.pi * m * 1) - Real.cos (2 * Real.pi * m * 2⁻¹) : ℝ) : ℂ) = 2 * o2 m := by
  have e1 : 2 * Real.pi * (m : ℝ) * 1 = 0 + m * (2 * Real.pi) := by ring
  have e2 : 2 * Real.pi * (m : ℝ) * 2⁻¹ = m * Real.pi := by ring
  rw [e1, e2, Real.cos_add_nat_mul_two_pi, Real.cos_zero, Real.cos_nat_mul_pi]
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, o2, if_pos (Nat.even_iff.mp h)]; simp
  · rw [h.neg_one_pow, o2, if_neg (by have := Nat.odd_iff.mp h; omega)]; norm_num

lemma LS_val {f : ℕ → ℂ} {k : ℕ} {v : ℂ} (hk : k ≠ 0) (h : HasSum (fun m : ℕ => f m / (m : ℂ) ^ k) v) :
    LSeries f (k : ℂ) = v := by
  refine HasSum.tsum_eq (h.congr_fun fun m => ?_)
  rcases m with _ | m
  · simp [hk]
  · rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), Complex.cpow_natCast]

lemma XX_val {k : ℕ} (hk : k ≠ 0) : (eps (2 * k) (1 / 2) : ℂ) =
    2 ^ (2 * k) * 4 * (-1) ^ k / (2 * Real.pi) ^ (2 * k + 1) * XX k := by
  have h1 := (hasSum_one_div_nat_pow_mul_sin hk (x := 3 / 4) (by constructor <;> norm_num)).sub
    (hasSum_one_div_nat_pow_mul_sin hk (x := 1 / 4) (by constructor <;> norm_num))
  have h2 := (Complex.hasSum_ofReal.mpr h1).mul_left (-1 / 2 : ℂ)
  have h3 : XX k = -1 / 2 * (((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k + 1) / 2 / (2 * k + 1).factorial *
      bernoulliFun (2 * k + 1) (3 / 4) - (-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k + 1) / 2 / (2 * k + 1).factorial *
      bernoulliFun (2 * k + 1) (1 / 4) : ℝ) : ℂ) := by
    refine LS_val (by omega) (h2.congr_fun fun m => ?_)
    have := sin_diff m
    rcases m with _ | m
    · simp [sh, x4]
    · rw [← mul_sub, Complex.ofReal_mul, this, sh, pow_succ]
      have : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
      push_cast at *
      field_simp
  rw [h3, eps]
  have hf : ((2 * k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 := by norm_num
  have e2 : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  rw [e1, e2]
  have hs : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  push_cast
  rw [pow_succ (-1 : ℂ) k]
  field_simp
  linear_combination (-4 * ((bernoulliFun (2 * k + 1) (3 / 4) : ℂ) - bernoulliFun (2 * k + 1) (1 / 4))) * hs

lemma YY_val {k : ℕ} (hk : k ≠ 0) : (eps (2 * k - 1) 1 : ℂ) =
    2 ^ (2 * k - 1) * 4 * (-1) ^ (k + 1) / (2 * Real.pi) ^ (2 * k) * YY k := by
  have h1 := (hasSum_one_div_nat_pow_mul_cos hk (x := 1) (by constructor <;> norm_num)).sub
    (hasSum_one_div_nat_pow_mul_cos hk (x := 2⁻¹) (by constructor <;> norm_num))
  have h2 := (Complex.hasSum_ofReal.mpr h1).mul_left (1 / 2 : ℂ)
  have h3 : YY k = 1 / 2 * (((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / (2 * k).factorial *
      bernoulliFun (2 * k) 1 - (-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / (2 * k).factorial *
      bernoulliFun (2 * k) 2⁻¹ : ℝ) : ℂ) := by
    refine LS_val (by omega) (h2.congr_fun fun m => ?_)
    have := cos_diff m
    rw [← mul_sub, Complex.ofReal_mul, this]
    push_cast; ring
  rw [h3, eps]
  have hf : ((2 * k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e0 : 2 * k - 1 + 1 = 2 * k := by omega
  have e1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  have e2 : (1 : ℝ) / 2 = 2⁻¹ := by norm_num
  rw [e0, e1, e2]
  have hs : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  push_cast
  rw [pow_succ (-1 : ℂ) k]
  field_simp
  linear_combination (-4 * ((bernoulliFun (2 * k) 1 : ℂ) - bernoulliFun (2 * k) (1 / 2))) * hs

lemma eps_odd {k : ℕ} (hk : k ≠ 0) : eps (2 * k - 1) (1 / 2) = 0 := by
  have e0 : 2 * k - 1 + 1 = 2 * k := by omega
  have := bernoulliFun_eval_one_sub (k := 2 * k) (x := 1 / 4)
  rw [eps, e0]
  norm_num at this ⊢
  right
  rw [this]; simp

/-- the coefficients of the expansion -/
noncomputable def bb (n : ℕ) : ℂ := eps n (1 / 2) * 2 ^ n * FF n 0

lemma bb_odd {k : ℕ} (hk : k ≠ 0) : bb (2 * k - 1) = 0 := by rw [bb, eps_odd hk]; simp

lemma bb_even {k : ℕ} (hk : k ≠ 0) : bb (2 * k) / ((2 * k - 1).factorial : ℂ) =
    (-1) ^ (k + 1) * (4 / Real.pi) ^ (2 * k + 1) * LSeries TT (2 * k : ℕ) := by
  have e0 : 2 * k = (2 * k - 1) + 1 := by omega
  have hF : FF (2 * k) 0 = 2 * Real.pi * I * (2 * k - 1).factorial * eps (2 * k - 1) 1 * (2 * Real.pi * I) ^ (2 * k - 1) := by
    conv_lhs => rw [e0]
    exact FF_coeff _
  have hf : ((2 * k - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [TT_L hk, bb, hF, XX_val hk, YY_val hk]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [e1] at hf ⊢
  have hs : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  have hI : 2 * Real.pi * I * (2 * Real.pi * I) ^ (2 * j + 1) = (2 * (Real.pi : ℂ)) ^ (2 * (j + 1)) * ((-1) ^ j * (-1)) := by
    rw [← pow_succ', show 2 * j + 1 + 1 = 2 * (j + 1) by ring, mul_pow (2 * (Real.pi : ℂ)) I, pow_mul I, I_sq, pow_succ]
  have h8 : (4 / (Real.pi : ℂ)) ^ (2 * (j + 1) + 1) = (2 ^ (2 * j)) ^ 3 * 512 / ((2 * (Real.pi : ℂ)) ^ (2 * (j + 1)) * (2 * Real.pi)) := by
    have hP : (2 * (Real.pi : ℂ)) ^ (2 * (j + 1)) * (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hp)) (mul_ne_zero two_ne_zero hp)
    rw [eq_div_iff hP, ← pow_succ, ← mul_pow]
    have : 4 / (Real.pi : ℂ) * (2 * Real.pi) = 2 ^ 3 := by field_simp; norm_num
    rw [this, ← pow_mul, ← pow_mul, show (512 : ℂ) = 2 ^ 9 by norm_num, ← pow_add]
    congr 1; ring
  have hP : (2 * (Real.pi : ℂ)) ^ (2 * (j + 1)) ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hp)
  have e2 : (2 : ℂ) ^ (2 * (j + 1)) = 2 ^ (2 * j) * 4 := by rw [mul_add, pow_add]; norm_num
  have e3 : ∀ f E Y : ℂ, 2 * Real.pi * I * f * (E * Y) * (2 * Real.pi * I) ^ (2 * j + 1) =
      f * (E * Y) * ((2 * (Real.pi : ℂ)) ^ (2 * (j + 1)) * ((-1) ^ j * (-1))) := by
    intro f E Y; rw [← hI]; ring
  rw [e3, h8, e2, pow_succ (2 * (Real.pi : ℂ)) (2 * (j + 1)), pow_succ (-1 : ℂ) (j + 1), pow_succ (-1 : ℂ) j,
    pow_succ (2 : ℂ) (2 * j)]
  generalize (2 * (Real.pi : ℂ)) ^ (2 * (j + 1)) = P at hP ⊢
  generalize (-1 : ℂ) ^ j = s at hs ⊢
  generalize (2 : ℂ) ^ (2 * j) = a
  generalize ((2 * j + 1).factorial : ℂ) = f at hf ⊢
  field_simp
  linear_combination (512 * s * a ^ 3 * XX (j + 1) * YY (j + 1)) * hs

noncomputable def aa (m : ℕ) : ℝ := Real.pi * m / 4
noncomputable def tm (m : ℕ) (ζ : ℂ) : ℂ := 4 / Real.pi * (TT m * (ζ / (ζ ^ 2 + (aa m : ℂ) ^ 2)))
noncomputable def BB (ζ : ℂ) : ℂ := ∑' m : ℕ, tm m ζ

lemma TT_zero : TT 0 = 0 := LSeries.convolution_map_zero _ _

lemma TT_norm_summable : Summable (fun m : ℕ => ‖TT m‖ / (m : ℝ) ^ 2) := by
  have h := (TT_summable (s := 2) (by norm_num)).norm
  refine h.congr fun m => ?_
  rcases m with _ | m
  · simp
  · rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), norm_div]
    congr 1
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, norm_pow, Complex.norm_natCast]

lemma aa_ge {m : ℕ} (hm : m ≠ 0) : 3 / 4 < aa m := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  rw [aa]; nlinarith [Real.pi_gt_three]

lemma aa_sq (m : ℕ) : aa m ^ 2 = Real.pi ^ 2 / 16 * (m : ℝ) ^ 2 := by rw [aa]; ring

lemma BB_series {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 2) :
    HasSum (fun n : ℕ => bb (n + 1) / (n.factorial : ℂ) * ζ ^ n) (BB ζ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set F : ℕ × ℕ → ℂ := fun p =>
    4 / Real.pi * (TT p.1 * ((-1) ^ p.2 * ζ ^ (2 * p.2 + 1) / (aa p.1 : ℂ) ^ (2 * p.2 + 2))) with hF
  have hFs : Summable F := by
    have h1 : Summable (fun p : ℕ × ℕ => (4 / Real.pi * (16 / Real.pi ^ 2) * (‖TT p.1‖ / (p.1 : ℝ) ^ 2)) * (4 / 9 : ℝ) ^ p.2) :=
      (TT_norm_summable.mul_left _).mul_of_nonneg (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        (fun m => by positivity) (fun k => by positivity)
    refine Summable.of_norm_bounded h1 ?_
    rintro ⟨m, k⟩
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hF, TT_zero]
    · have ha := aa_ge hm
      have ha0 : 0 < aa m := by linarith
      have hmp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      simp only [hF, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hpi, abs_of_pos ha0]
      rw [show ‖(4 : ℂ)‖ = 4 by norm_num]
      have e1 : ‖ζ‖ ^ (2 * k + 1) ≤ (‖ζ‖ ^ 2) ^ k := by
        rw [pow_succ, pow_mul]
        have : 0 ≤ (‖ζ‖ ^ 2) ^ k := by positivity
        nlinarith [norm_nonneg ζ]
      have e2 : ‖ζ‖ ^ 2 / aa m ^ 2 ≤ 4 / 9 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg ζ]
      have e3 : ‖ζ‖ ^ (2 * k + 1) / aa m ^ (2 * k + 2) ≤ (4 / 9) ^ k * (16 / Real.pi ^ 2 / (m : ℝ) ^ 2) := by
        calc ‖ζ‖ ^ (2 * k + 1) / aa m ^ (2 * k + 2) ≤ (‖ζ‖ ^ 2) ^ k / aa m ^ (2 * k + 2) := by gcongr
          _ = (‖ζ‖ ^ 2 / aa m ^ 2) ^ k * (1 / aa m ^ 2) := by
            rw [pow_add, pow_mul, div_pow]; field_simp
          _ ≤ (4 / 9) ^ k * (1 / aa m ^ 2) := by gcongr
          _ = _ := by rw [aa_sq]; field_simp
      calc 4 / Real.pi * (‖TT m‖ * (‖ζ‖ ^ (2 * k + 1) / aa m ^ (2 * k + 2)))
          ≤ 4 / Real.pi * (‖TT m‖ * ((4 / 9) ^ k * (16 / Real.pi ^ 2 / (m : ℝ) ^ 2))) := by gcongr
        _ = _ := by ring
  have hrow : ∀ m, HasSum (fun k => F (m, k)) (tm m ζ) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [hF, tm, TT_zero, zero_mul, mul_zero]; exact hasSum_zero
    · have ha := aa_ge hm
      have ha0 : (aa m : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < aa m).ne'
      have hr : ‖-(ζ ^ 2 / (aa m : ℂ) ^ 2)‖ < 1 := by
        rw [norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_lt_one (by positivity)]
        nlinarith [norm_nonneg ζ]
      have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left (4 / Real.pi * (TT m * (ζ / (aa m : ℂ) ^ 2)))
      have hne : ζ ^ 2 + (aa m : ℂ) ^ 2 ≠ 0 := by
        intro h
        have h' : ζ ^ 2 = -(aa m : ℂ) ^ 2 := by linear_combination h
        rw [h', neg_div, div_self (pow_ne_zero _ ha0)] at hr
        norm_num at hr
      have e : tm m ζ = 4 / Real.pi * (TT m * (ζ / (aa m : ℂ) ^ 2)) * (1 - -(ζ ^ 2 / (aa m : ℂ) ^ 2))⁻¹ := by
        rw [tm]
        have : 1 - -(ζ ^ 2 / (aa m : ℂ) ^ 2) = (ζ ^ 2 + (aa m : ℂ) ^ 2) / (aa m : ℂ) ^ 2 := by field_simp; ring
        rw [this, inv_div]; field_simp
      rw [e]
      refine hg.congr_fun fun k => ?_
      simp only [hF]
      rw [neg_pow (ζ ^ 2 / (aa m : ℂ) ^ 2), div_pow, pow_add, pow_add, pow_mul, pow_mul]; field_simp
  have hcol : ∀ k, HasSum (fun m => F (m, k)) (bb (2 * k + 1 + 1) / ((2 * k + 1).factorial : ℂ) * ζ ^ (2 * k + 1)) := by
    intro k
    have hb := bb_even (Nat.succ_ne_zero k)
    have i1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have i2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    simp only [Nat.succ_eq_add_one] at hb
    rw [i1] at hb
    have hs : 1 < ((2 * (k + 1) : ℕ) : ℂ).re := by
      rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < 2 * (k + 1))
    have hL := (TT_summable hs).hasSum.mul_left ((-1) ^ (k + 1 + 1) * (4 / (Real.pi : ℂ)) ^ (2 * (k + 1) + 1) * ζ ^ (2 * k + 1))
    rw [← i2, hb]
    have e : (-1) ^ (k + 1 + 1) * (4 / (Real.pi : ℂ)) ^ (2 * (k + 1) + 1) * LSeries TT ((2 * (k + 1) : ℕ) : ℂ) * ζ ^ (2 * k + 1)
        = (-1) ^ (k + 1 + 1) * (4 / (Real.pi : ℂ)) ^ (2 * (k + 1) + 1) * ζ ^ (2 * k + 1) * LSeries TT ((2 * (k + 1) : ℕ) : ℂ) := by ring
    rw [e]
    refine hL.congr_fun fun m => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hF, TT_zero]
    · have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      rw [LSeries.term_of_ne_zero hm, Complex.cpow_natCast]
      simp only [hF, aa]
      push_cast
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 + 1 = (2 * k + 2) + 1 by ring, pow_succ (4 / (Real.pi : ℂ)),
        div_pow, div_pow, mul_pow]
      have : (-1 : ℂ) ^ (k + 1 + 1) = (-1) ^ k := by rw [pow_succ, pow_succ]; ring
      rw [this]
      field_simp
  have h1 := hFs.hasSum.prod_fiberwise hrow
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hFs.hasSum).prod_fiberwise (g := fun k => bb (2 * k + 1 + 1) / ((2 * k + 1).factorial : ℂ) * ζ ^ (2 * k + 1)) (fun k => hcol k)
  have h3 : BB ζ = ∑' p, F p := h1.tsum_eq
  rw [h3]
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simpa using h
  refine (hinj.hasSum_iff (f := fun n : ℕ => bb (n + 1) / (n.factorial : ℂ) * ζ ^ n) ?_).mp h2
  intro n hn
  have hev : n % 2 = 0 := by
    by_contra h
    exact hn ⟨n / 2, by show 2 * (n / 2) + 1 = n; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
  have := bb_odd (Nat.succ_ne_zero j)
  rw [show 2 * (j.succ) - 1 = 2 * j + 1 by omega] at this
  simp [this]

lemma tm_analytic {m : ℕ} {ζ : ℂ} (h : m = 0 ∨ ζ ^ 2 + (aa m : ℂ) ^ 2 ≠ 0) : AnalyticAt ℂ (tm m) ζ := by
  rcases h with rfl | h
  · have : tm 0 = fun _ => 0 := by funext z; simp [tm, TT_zero]
    rw [this]; exact analyticAt_const
  · unfold tm; fun_prop (disch := assumption)

lemma tm_bound {R : ℝ} {m : ℕ} (hm : m ≠ 0) (hR : 2 * R ≤ aa m) {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    ζ ^ 2 + (aa m : ℂ) ^ 2 ≠ 0 ∧
    ‖tm m ζ‖ ≤ 4 / Real.pi * (R * (4 / 3) * (16 / Real.pi ^ 2)) * (‖TT m‖ / (m : ℝ) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR0 : 0 < R := (norm_nonneg ζ).trans_lt hζ
  have ha0 : 0 < aa m := by linarith
  have hmp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : 3 / 4 * aa m ^ 2 ≤ ‖ζ ^ 2 + (aa m : ℂ) ^ 2‖ := by
    have := norm_sub_norm_le ((aa m : ℂ) ^ 2) (-ζ ^ 2)
    rw [norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_neg_eq_add, add_comm ((aa m : ℂ) ^ 2)] at this
    nlinarith [norm_nonneg ζ]
  have h2 : 0 < 3 / 4 * aa m ^ 2 := by positivity
  refine ⟨fun h => by rw [h, norm_zero] at h1; linarith, ?_⟩
  rw [tm, norm_mul, norm_div, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi,
    show ‖(4 : ℂ)‖ = 4 by norm_num]
  calc 4 / Real.pi * (‖TT m‖ * (‖ζ‖ / ‖ζ ^ 2 + (aa m : ℂ) ^ 2‖))
      ≤ 4 / Real.pi * (‖TT m‖ * (R / (3 / 4 * aa m ^ 2))) := by gcongr
    _ = _ := by rw [aa_sq]; field_simp

lemma BB_split {R : ℝ} (_hR : 0 < R) : ∃ M0 : ℕ, ∀ M ≥ M0,
    DifferentiableOn ℂ (fun ζ => ∑' m : ℕ, tm (m + M) ζ) (Metric.ball 0 R) ∧
    ∀ ζ ∈ Metric.ball (0 : ℂ) R, BB ζ = ∑ m ∈ Finset.range M, tm m ζ + ∑' m : ℕ, tm (m + M) ζ := by
  refine ⟨⌈8 * R / 3⌉₊ + 1, fun M hM => ?_⟩
  have hM' : ∀ m : ℕ, 2 * R ≤ aa (m + M) := by
    intro m
    have h1 : 8 * R / 3 ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈8 * R / 3⌉₊ ≤ M))
    rw [aa]; push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [Real.pi_gt_three]
  have hne : ∀ m : ℕ, m + M ≠ 0 := fun m => by omega
  have hsum : Summable (fun m : ℕ => 4 / Real.pi * (R * (4 / 3) * (16 / Real.pi ^ 2)) * (‖TT (m + M)‖ / ((m + M : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff M).mpr TT_norm_summable).mul_left _
  refine ⟨?_, fun ζ hζ => ?_⟩
  · refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun m ζ hζ => ?_) Metric.isOpen_ball
      (fun m ζ hζ => (tm_bound (hne m) (hM' m) (mem_ball_zero_iff.mp hζ)).2)
    exact (tm_analytic (Or.inr (tm_bound (hne m) (hM' m) (mem_ball_zero_iff.mp hζ)).1)).differentiableAt.differentiableWithinAt
  · have hs : Summable (fun m => tm (m + M) ζ) := Summable.of_norm_bounded hsum
      (fun m => (tm_bound (hne m) (hM' m) (mem_ball_zero_iff.mp hζ)).2)
    have hs' : Summable (fun m => tm m ζ) := (summable_nat_add_iff (f := fun m => tm m ζ) M).mp hs
    exact (hs'.sum_add_tsum_nat_add M).symm

noncomputable def AA : ℂ := I * Real.pi / 4

lemma fac (m : ℕ) (ζ : ℂ) : ζ ^ 2 + (aa m : ℂ) ^ 2 = (ζ - AA * (m : ℤ)) * (ζ - AA * ((-(m : ℤ) : ℤ))) := by
  rw [aa, AA]; push_cast
  linear_combination ((Real.pi : ℂ) ^ 2 * m ^ 2 / 16) * I_sq

lemma BB_analytic {ζ : ℂ} (h : ∀ m : ℤ, m ≠ 0 → ζ ≠ AA * m) : AnalyticAt ℂ BB ζ := by
  obtain ⟨M, hM⟩ := BB_split (R := ‖ζ‖ + 1) (by positivity)
  obtain ⟨h1, h2⟩ := hM M le_rfl
  have hz : ζ ∈ Metric.ball (0 : ℂ) (‖ζ‖ + 1) := by rw [mem_ball_zero_iff]; linarith
  have hnh := Metric.isOpen_ball.mem_nhds hz
  have h3 : AnalyticAt ℂ (fun ζ => ∑ m ∈ Finset.range M, tm m ζ + ∑' m : ℕ, tm (m + M) ζ) ζ := by
    refine AnalyticAt.add ?_ (h1.analyticAt hnh)
    refine Finset.analyticAt_fun_sum _ fun m _ => tm_analytic ?_
    rcases eq_or_ne m 0 with hm | hm
    · exact Or.inl hm
    · right
      rw [fac]
      exact mul_ne_zero (sub_ne_zero.mpr (h _ (by exact_mod_cast hm))) (sub_ne_zero.mpr (h _ (by simpa using hm)))
  refine h3.congr ?_
  filter_upwards [hnh] with w hw using (h2 w hw).symm

noncomputable def SS (m : ℤ) : ℂ := -4 * I * TT m.natAbs

lemma AA_ne : AA ≠ 0 := by
  rw [AA]
  exact div_ne_zero (mul_ne_zero I_ne_zero (by exact_mod_cast Real.pi_ne_zero)) (by norm_num)

lemma BB_pole (m : ℤ) (hm : m ≠ 0) : ∃ h : ℂ → ℂ, AnalyticAt ℂ h (AA * m) ∧
    ∀ᶠ ζ in 𝓝[≠] (AA * m), BB ζ = - SS m / (2 * Real.pi * I * (ζ - AA * m)) + h ζ := by
  set p : ℂ := AA * m with hp
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hp0 : p ≠ 0 := mul_ne_zero AA_ne hmc
  obtain ⟨M0, hM⟩ := BB_split (R := ‖p‖ + 1) (by positivity)
  obtain ⟨h1, h2⟩ := hM (max M0 (m.natAbs + 1)) (le_max_left _ _)
  set M := max M0 (m.natAbs + 1)
  have hmem : m.natAbs ∈ Finset.range M := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hz : p ∈ Metric.ball (0 : ℂ) (‖p‖ + 1) := by rw [mem_ball_zero_iff]; linarith
  have hnh := Metric.isOpen_ball.mem_nhds hz
  have hm2 : ∀ k : ℕ, ∀ ζ : ℂ, ζ ^ 2 + (aa k : ℂ) ^ 2 = ζ ^ 2 - AA ^ 2 * k ^ 2 := by
    intro k ζ; rw [aa, AA]; push_cast
    linear_combination (Real.pi : ℂ) ^ 2 * k ^ 2 / 16 * I_sq
  have habs : ((m.natAbs : ℂ)) ^ 2 = (m : ℂ) ^ 2 := by
    rw [Nat.cast_natAbs, ← Int.cast_pow, sq_abs, Int.cast_pow]
  refine ⟨fun ζ => (2 / Real.pi * TT m.natAbs) / (ζ + p) + (∑ k ∈ (Finset.range M).erase m.natAbs, tm k ζ + ∑' k : ℕ, tm (k + M) ζ), ?_, ?_⟩
  · refine AnalyticAt.add ?_ (AnalyticAt.add ?_ (h1.analyticAt hnh))
    · have : p + p ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hp0
      fun_prop (disch := assumption)
    · refine Finset.analyticAt_fun_sum _ fun k hk => tm_analytic ?_
      rcases eq_or_ne k 0 with hk0 | hk0
      · exact Or.inl hk0
      · right
        rw [hm2, hp, mul_pow, ← habs, ← mul_sub]
        refine mul_ne_zero (pow_ne_zero _ AA_ne) ?_
        intro h
        have h3 : (m.natAbs : ℂ) ^ 2 = (k : ℂ) ^ 2 := sub_eq_zero.mp h
        have h4 : m.natAbs ^ 2 = k ^ 2 := by exact_mod_cast h3
        exact (Finset.mem_erase.mp hk).1 (Nat.pow_left_injective (n := 2) (by norm_num) h4).symm
  · have hne2 : ∀ᶠ ζ in 𝓝 p, ζ + p ≠ 0 := by
      have : ContinuousAt (fun ζ : ℂ => ζ + p) p := by fun_prop
      refine this.eventually_ne ?_
      rw [← two_mul]; exact mul_ne_zero two_ne_zero hp0
    filter_upwards [nhdsWithin_le_nhds hnh, nhdsWithin_le_nhds hne2, self_mem_nhdsWithin] with ζ h3 h4 h5
    have h5' : ζ - p ≠ 0 := sub_ne_zero.mpr h5
    rw [h2 ζ h3, ← Finset.add_sum_erase _ _ hmem]
    have e : tm m.natAbs ζ = - SS m / (2 * Real.pi * I * (ζ - p)) + (2 / Real.pi * TT m.natAbs) / (ζ + p) := by
      have hd : ζ ^ 2 + (aa m.natAbs : ℂ) ^ 2 = (ζ - p) * (ζ + p) := by
        rw [hm2, habs, hp]; ring
      rw [tm, hd, SS]
      have hI := I_ne_zero
      field_simp
      ring
    rw [e]; ring

lemma ray_den {φ : ℝ} {t : ℝ} (m : ℕ) :
    aa m ^ 2 * |Real.sin (2 * φ)| ≤ ‖((t : ℂ) * cexp (I * φ)) ^ 2 + (aa m : ℂ) ^ 2‖ := by
  have h1 : ‖cexp (((-(2 * φ) : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h2 : ((t : ℂ) * cexp (I * φ)) ^ 2 * cexp (((-(2 * φ) : ℝ) : ℂ) * I) = ((t ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    have : ((2 : ℕ) : ℂ) * (I * φ) + ((-(2 * φ) : ℝ) : ℂ) * I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]; push_cast; ring
  have h3 : (((t : ℂ) * cexp (I * φ)) ^ 2 + (aa m : ℂ) ^ 2) * cexp (((-(2 * φ) : ℝ) : ℂ) * I)
      = ((t ^ 2 : ℝ) : ℂ) + ((aa m ^ 2 : ℝ) : ℂ) * cexp (((-(2 * φ) : ℝ) : ℂ) * I) := by
    rw [add_mul, h2]; push_cast; ring
  rw [← mul_one ‖_ + _‖, ← h1, ← norm_mul, h3]
  refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, zero_add,
    abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (aa m))]

lemma BB_ray {φ : ℝ} (hφ : Real.sin (2 * φ) ≠ 0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t →
    AnalyticAt ℂ BB (t * cexp (I * φ)) ∧ ‖BB (t * cexp (I * φ))‖ ≤ K * t := by
  have hs : 0 < |Real.sin (2 * φ)| := abs_pos.mpr hφ
  have hpi : 0 < Real.pi := Real.pi_pos
  set c := 4 / Real.pi * (16 / Real.pi ^ 2 / |Real.sin (2 * φ)|) with hc
  have hsum : Summable (fun m : ℕ => c * (‖TT m‖ / (m : ℝ) ^ 2)) := TT_norm_summable.mul_left _
  refine ⟨∑' m : ℕ, c * (‖TT m‖ / (m : ℝ) ^ 2), tsum_nonneg fun m => by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · refine BB_analytic fun m hm h => ?_
    have h1 := ray_den (φ := φ) (t := t) m.natAbs
    have h2 := aa_ge (Int.natAbs_ne_zero.mpr hm)
    have h3 : 0 < aa m.natAbs ^ 2 * |Real.sin (2 * φ)| := by positivity
    rw [h] at h1
    have : (AA * (m : ℂ)) ^ 2 + (aa m.natAbs : ℂ) ^ 2 = 0 := by
      have habs : ((m.natAbs : ℂ)) ^ 2 = (m : ℂ) ^ 2 := by
        rw [Nat.cast_natAbs, ← Int.cast_pow, sq_abs, Int.cast_pow]
      rw [aa, AA]; push_cast
      linear_combination ((Real.pi : ℂ) ^ 2 * m ^ 2 / 16) * I_sq + (Real.pi : ℂ) ^ 2 / 16 * habs
    rw [this, norm_zero] at h1
    linarith
  · rw [← tsum_mul_right]
    refine tsum_of_norm_bounded (hsum.mul_right t).hasSum fun m => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [tm, TT_zero]
    · have hmp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have h2 := aa_ge hm
      have h1 := ray_den (φ := φ) (t := t) m
      have h3 : 0 < aa m ^ 2 * |Real.sin (2 * φ)| := by positivity
      have h4 : ‖(t : ℂ) * cexp (I * φ)‖ = t := by
        rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      rw [tm, norm_mul, norm_div, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi,
        show ‖(4 : ℂ)‖ = 4 by norm_num, h4]
      calc 4 / Real.pi * (‖TT m‖ * (t / ‖((t : ℂ) * cexp (I * φ)) ^ 2 + (aa m : ℂ) ^ 2‖))
          ≤ 4 / Real.pi * (‖TT m‖ * (t / (aa m ^ 2 * |Real.sin (2 * φ)|))) := by gcongr
        _ = _ := by rw [aa_sq, hc]; field_simp

section Conv

lemma ee_mul_nat (n : ℕ) (y : ℂ) : ee ((n : ℂ) * y) = ee y ^ n := by
  rw [ee, ee, ← Complex.exp_nat_mul]; congr 1; ring

lemma norm_ee_lt {y : ℂ} (hy : 0 < y.im) : ‖ee y‖ < 1 := by
  rw [norm_ee, Real.exp_lt_one_iff]
  have := Real.pi_pos
  have : 0 < 2 * Real.pi * y.im := by positivity
  linarith

lemma qS_eq {R : ℕ → ℂ} (hR : R 0 = 0) {y S : ℂ} (h : HasSum (fun n => R n * ee y ^ n) S) : qSeries R y = S := by
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one, Finset.sum_singleton, hR, zero_mul, sub_zero] at h1
  refine HasSum.tsum_eq (h1.congr_fun fun m => ?_)
  rw [← ee_mul_nat, ee]; congr 2; ring

noncomputable def c0 (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

lemma conv_series {f g : ℕ → ℂ} {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hf : ∀ n, n ≠ 0 → ‖f n‖ ≤ Mf * n)
    (hg : ∀ n, n ≠ 0 → ‖g n‖ ≤ Mg) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun p : ℕ × ℕ => c0 f p.1 * c0 g p.2 * x ^ (p.1 * p.2)) ∧
    HasSum (fun n => (LSeries.convolution f g) n * x ^ n) (∑' p : ℕ × ℕ, c0 f p.1 * c0 g p.2 * x ^ (p.1 * p.2)) := by
  have hs : Summable (fun p : ℕ × ℕ => c0 f p.1 * c0 g p.2 * x ^ (p.1 * p.2)) := by
    have h1 : Summable (fun a : ℕ => Mf * ((a : ℝ) * ‖x‖ ^ (a - 1))) := by
      refine Summable.mul_left _ ((summable_nat_add_iff 1).mp ?_)
      have a1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖x‖) (by rwa [norm_norm])
      have a2 := summable_geometric_of_lt_one (norm_nonneg x) hx
      refine (a1.add a2).congr fun n => ?_
      rw [Nat.add_sub_cancel]; push_cast; ring
    have h2 : Summable (fun b : ℕ => Mg * ‖x‖ ^ b) := (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left _
    refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun a => by positivity) (fun b => by positivity)) ?_
    rintro ⟨a, b⟩
    simp only [c0]
    split_ifs with ha hb hb
    · simp; positivity
    · simp; positivity
    · simp; positivity
    · rw [norm_mul, norm_mul, norm_pow]
      have h3 : ‖x‖ ^ (a * b) ≤ ‖x‖ ^ (a - 1) * ‖x‖ ^ b := by
        rw [← pow_add]
        refine pow_le_pow_of_le_one (norm_nonneg x) hx.le ?_
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; nlinarith
      calc _ ≤ (Mf * a) * Mg * (‖x‖ ^ (a - 1) * ‖x‖ ^ b) := by
            gcongr
            · exact hf a ha
            · exact hg b hb
        _ = _ := by ring
  refine ⟨hs, ?_⟩
  have h := hs.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1 * p.2)
  refine h.congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.convolution_map_zero, zero_mul]
    symm
    have : ∀ p : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {0}, c0 f p.val.1 * c0 g p.val.2 * x ^ (p.val.1 * p.val.2) = 0 := by
      rintro ⟨⟨a, b⟩, hp⟩
      have hp' : a * b = 0 := hp
      rcases Nat.mul_eq_zero.mp hp' with h | h <;> simp [c0, h]
    simp [this]
  · rw [show (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n} = n.divisorsAntidiagonal by ext; simp [hn],
      Finset.tsum_subtype' n.divisorsAntidiagonal fun p => c0 f p.1 * c0 g p.2 * x ^ (p.1 * p.2),
      LSeries.convolution_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have ⟨h1, h2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    rw [c0, c0, if_neg h1, if_neg h2, (Nat.mem_divisorsAntidiagonal.mp hp).1]

lemma RR_zero : RR 0 = 0 := LSeries.convolution_map_zero _ _

lemma RR_series {x : ℂ} (hx : ‖x‖ < 1) : HasSum (fun n => RR n * x ^ n)
    (∑' j : ℕ, (-1 : ℂ) ^ j * Complex.log (1 + x ^ (2 * j + 1))) := by
  obtain ⟨hs, h⟩ := conv_series (f := x4) (g := sh al) zero_le_one zero_le_one
    (fun n hn => (x4_norm n).trans (by rw [one_mul]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
    (fun n _ => sh_norm al_norm n) hx
  have hrow : ∀ a : ℕ, HasSum (fun b => c0 x4 a * c0 (sh al) b * x ^ (a * b)) (x4 a * Complex.log (1 + x ^ a)) := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [c0, x4]; simp [hasSum_zero]
    · have h1 : ‖x ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx ha
      refine ((Complex.hasSum_taylorSeries_log h1).mul_left (x4 a)).congr_fun fun b => ?_
      rw [c0, if_neg ha, c0]
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · rw [if_neg hb, sh, pow_mul, al]
        rcases Nat.even_or_odd b with he | ho
        · rw [if_pos (Nat.even_iff.mp he), he.add_one.neg_one_pow]; ring
        · rw [if_neg (by have := Nat.odd_iff.mp ho; omega), ho.add_one.neg_one_pow]; ring
  have h2 := hs.hasSum.prod_fiberwise hrow
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simpa using h
  have h3 := (hinj.hasSum_iff (f := fun a => x4 a * Complex.log (1 + x ^ a)) (by
    intro n hn
    have hev : n % 2 = 0 := by
      by_contra h
      exact hn ⟨n / 2, by show 2 * (n / 2) + 1 = n; omega⟩
    simp [x4, hev])).mpr h2
  have h4 : ∀ j : ℕ, x4 (2 * j + 1) = (-1) ^ j := by
    intro j
    rw [x4, if_neg (by omega)]
    rcases Nat.even_or_odd j with he | ho
    · rw [if_pos (by have := Nat.even_iff.mp he; omega), he.neg_one_pow]
    · rw [if_neg (by have := Nat.odd_iff.mp ho; omega), ho.neg_one_pow]
  have h5 : HasSum (fun j : ℕ => (-1 : ℂ) ^ j * Complex.log (1 + x ^ (2 * j + 1)))
      (∑' p : ℕ × ℕ, c0 x4 p.1 * c0 (sh al) p.2 * x ^ (p.1 * p.2)) := by
    refine h3.congr_fun fun j => ?_
    simp [h4]
  rw [h5.tsum_eq]
  exact h

lemma RR_qS {y : ℂ} (hy : 0 < y.im) : qSeries RR y = Asum (FF 0) (2 * y) (1 / 2 : ℝ) := by
  rw [qS_eq RR_zero (RR_series (norm_ee_lt hy)), Asum]
  refine tsum_congr fun j => ?_
  rw [FF, ← ee_mul_nat]
  congr 4; push_cast; ring

lemma RR_norm (n : ℕ) : ‖RR n‖ ≤ n := by
  rw [RR, LSeries.convolution_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ n.divisorsAntidiagonal, ‖x4 p.1 * sh al p.2‖ ≤ ∑ p ∈ n.divisorsAntidiagonal, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [norm_mul]
        exact mul_le_one₀ (x4_norm _) (norm_nonneg _) (sh_norm al_norm _)
    _ = ∑ i ∈ n.divisors, (1 : ℝ) := Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ))
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n

/-- coefficients of the flat Euler factor -/
noncomputable def uq : ℕ → ℝ
  | 0 => 1
  | k + 1 => -2 * uq k / (2 ^ (k + 1) - 1)
noncomputable def eq2 : ℕ → ℝ
  | 0 => 1
  | k + 1 => uq k
noncomputable def om (b : ℕ) : ℂ := if b = 2 ^ (Nat.log 2 b) then ((eq2 (Nat.log 2 b) : ℝ) : ℂ) else 0
noncomputable def RR2 : ℕ → ℂ := LSeries.convolution RR om

lemma two_pow_sub (k : ℕ) : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) - 1 := by
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rw [pow_succ]; linarith

lemma uq_summable {x : ℝ} (hx : 0 ≤ x) : Summable (fun k : ℕ => uq k * x ^ k) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop ⌈4 * x⌉₊] with k hk
  have h1 : 4 * x ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have h2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  have h3 := two_pow_sub k
  have h4 : (0 : ℝ) < 2 ^ (k + 1) - 1 := lt_of_lt_of_le (by positivity) h3
  have e : uq (k + 1) * x ^ (k + 1) = (uq k * x ^ k) * (-(2 * x / (2 ^ (k + 1) - 1))) := by
    rw [uq]; field_simp; ring
  rw [e, norm_mul, norm_neg, Real.norm_eq_abs (2 * x / _), abs_of_nonneg (by positivity), mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [div_le_iff₀ h4]; linarith

lemma uq_rec {x : ℝ} (hx : 0 ≤ x) : ∑' k : ℕ, uq k * (2 * x) ^ k = (1 - 2 * x) * ∑' k : ℕ, uq k * x ^ k := by
  have h1 := uq_summable hx
  have h2 := uq_summable (x := 2 * x) (by positivity)
  have h3 : ∀ k, uq (k + 1) * (2 * x) ^ (k + 1) = uq (k + 1) * x ^ (k + 1) + -2 * x * (uq k * x ^ k) := by
    intro k
    have h4 : (0 : ℝ) < 2 ^ (k + 1) - 1 := lt_of_lt_of_le (by positivity) (two_pow_sub k)
    rw [uq, mul_pow, pow_succ x]; field_simp; ring
  rw [h2.tsum_eq_zero_add, tsum_congr h3, ((summable_nat_add_iff 1).mpr h1).tsum_add (h1.mul_left _), tsum_mul_left]
  have h5 := h1.tsum_eq_zero_add
  simp only [pow_zero] at h5 ⊢
  linarith

lemma uq_zero (n : ℕ) : ∑' k : ℕ, uq k * ((2 : ℝ) ^ n) ^ k = 0 := by
  induction n with
  | zero =>
    have := uq_rec (x := 1 / 2) (by norm_num)
    norm_num at this ⊢
    exact this
  | succ n ih =>
    have := uq_rec (x := 2 ^ n) (by positivity)
    rw [ih, mul_zero] at this
    rw [pow_succ', this]

lemma eq2_moment (n : ℕ) : HasSum (fun k : ℕ => eq2 k * ((2 : ℝ) ^ k) ^ n) 1 := by
  have h1 := (uq_summable (x := 2 ^ n) (by positivity)).hasSum
  rw [uq_zero] at h1
  have h2 := h1.mul_left ((2 : ℝ) ^ n)
  refine (hasSum_nat_add_iff' 1).mp ?_
  have e : (1 : ℝ) - ∑ i ∈ Finset.range 1, eq2 i * ((2 : ℝ) ^ i) ^ n = (2 : ℝ) ^ n * 0 := by simp [eq2]
  rw [e]
  refine h2.congr_fun fun k => ?_
  rw [eq2, ← pow_mul, ← pow_mul]; ring

lemma eq2_abs (n : ℕ) : Summable (fun k : ℕ => |eq2 k| * ((2 : ℝ) ^ k) ^ n) := by
  refine (eq2_moment n).summable.norm.congr fun k => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ k) ^ n)]

lemma om_pow (k : ℕ) : om (2 ^ k) = ((eq2 k : ℝ) : ℂ) := by
  rw [om, Nat.log_pow (by norm_num), if_pos rfl]

lemma om_off {n : ℕ} (h : n ∉ Set.range (fun k : ℕ => 2 ^ k)) : om n = 0 := by
  rw [om, if_neg]; intro h'; exact h ⟨_, h'.symm⟩

lemma two_inj : Function.Injective (fun k : ℕ => 2 ^ k) := Nat.pow_right_injective le_rfl

lemma om_moment (n : ℕ) : HasSum (fun b : ℕ => om b * (b : ℂ) ^ n) 1 := by
  refine (two_inj.hasSum_iff (fun b hb => by rw [om_off hb, zero_mul])).mp ?_
  have := Complex.hasSum_ofReal.mpr (eq2_moment n)
  rw [Complex.ofReal_one] at this
  refine this.congr_fun fun k => ?_
  simp only [Function.comp_def, om_pow]; push_cast; rfl

lemma om_abs (n : ℕ) : Summable (fun b : ℕ => ‖om b‖ * (b : ℝ) ^ n) := by
  refine (two_inj.summable_iff (fun b hb => by rw [om_off hb, norm_zero, zero_mul])).mp ?_
  refine (eq2_abs n).congr fun k => ?_
  simp only [Function.comp_def, om_pow, Complex.norm_real, Real.norm_eq_abs]; push_cast; rfl

lemma om_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ b, ‖om b‖ ≤ M := by
  have h := om_abs 0
  simp only [pow_zero, mul_one] at h
  exact ⟨∑' b, ‖om b‖, tsum_nonneg fun _ => norm_nonneg _, fun b => h.le_tsum b fun _ _ => norm_nonneg _⟩

lemma om_zero : om 0 = 0 := by simp [om]
lemma om_one : om 1 = 1 := by simpa [eq2] using om_pow 0
lemma om_two : om 2 = 1 := by simpa [eq2, uq] using om_pow 1

lemma RR2_zero : RR2 0 = 0 := LSeries.convolution_map_zero _ _

lemma RR2_hasSum {x : ℂ} (hx : ‖x‖ < 1) : ∃ S, HasSum (fun n => RR2 n * x ^ n) S ∧
    HasSum (fun b : ℕ => om b * ∑' n, RR n * (x ^ b) ^ n) S := by
  obtain ⟨M, hM0, hM⟩ := om_bdd
  obtain ⟨hs, h⟩ := conv_series (f := RR) (g := om) zero_le_one hM0
    (fun n hn => by rw [one_mul]; exact RR_norm n) (fun n _ => hM n) hx
  refine ⟨_, h, ?_⟩
  have h1 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum)
  refine h1.prod_fiberwise fun b => ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [om_zero, zero_mul]
    refine hasSum_zero.congr_fun fun a => ?_
    simp [c0]
  · have h2 : ‖x ^ b‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx hb
    refine ((RR_series h2).summable.hasSum.mul_left (om b)).congr_fun fun a => ?_
    simp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap]
    rw [c0, c0, if_neg hb, mul_comm a b, pow_mul]
    rcases eq_or_ne a 0 with rfl | ha
    · simp [RR_zero]
    · rw [if_neg ha]; ring

lemma RR2_qS {y : ℂ} (hy : 0 < y.im) : HasSum (fun b : ℕ => om b * qSeries RR (b * y)) (qSeries RR2 y) := by
  obtain ⟨S, h1, h2⟩ := RR2_hasSum (norm_ee_lt hy)
  rw [qS_eq RR2_zero h1]
  refine h2.congr_fun fun b => ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simp [om_zero]
  · congr 1
    have hby : 0 < ((b : ℂ) * y).im := by
      have : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
      simpa using mul_pos this hy
    rw [← ee_mul_nat]
    exact (qS_eq RR_zero (RR_series (norm_ee_lt hby)).summable.hasSum)

lemma RR2_ne : ∃ y : ℂ, 0 < y.im ∧ qSeries RR2 y ≠ qSeries RR y := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ x : ℂ, ‖x‖ < 1 → HasSum (fun n => (RR2 n - RR n) * x ^ n) 0 := by
    intro x hx
    obtain ⟨S, h1, -⟩ := RR2_hasSum hx
    have h2 := RR_series hx
    have h3 := h1.sub h2
    have h4 : S = ∑' j : ℕ, (-1 : ℂ) ^ j * Complex.log (1 + x ^ (2 * j + 1)) := by
      rcases eq_or_ne x 0 with rfl | hx0
      · have a1 : HasSum (fun n => RR2 n * (0 : ℂ) ^ n) 0 := by
          refine hasSum_zero.congr_fun fun n => ?_
          rcases eq_or_ne n 0 with rfl | hn
          · simp [RR2_zero]
          · simp [hn]
        have a2 : HasSum (fun n => RR n * (0 : ℂ) ^ n) 0 := by
          refine hasSum_zero.congr_fun fun n => ?_
          rcases eq_or_ne n 0 with rfl | hn
          · simp [RR_zero]
          · simp [hn]
        rw [h1.unique a1]; exact (h2.unique a2).symm
      · have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        set y : ℂ := Complex.log x / (2 * Real.pi * I) with hy
        have e1 : ee y = x := by
          rw [ee, hy, mul_div_cancel₀ _ (by simp [hpc, I_ne_zero]), Complex.exp_log hx0]
        have hyim : 0 < y.im := by
          by_contra h
          push Not at h
          have h5 := norm_ee y
          rw [e1] at h5
          have : 1 ≤ ‖x‖ := by
            rw [h5]; apply Real.one_le_exp
            nlinarith [Real.pi_pos]
          linarith
        have h6 := hcon y hyim
        rw [← e1] at h1 h2 ⊢
        rw [← qS_eq RR2_zero h1, h6]
        exact qS_eq RR_zero h2
    rw [h4, sub_self] at h3
    exact h3.congr_fun fun n => by ring
  have hp : HasFPowerSeriesAt (0 : ℂ → ℂ) (FormalMultilinearSeries.ofScalars ℂ (fun n => RR2 n - RR n)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz'
    refine (hz z (mem_ball_zero_iff.mp hz')).congr_fun fun n => ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  have h0 := hp.eq_zero
  have h2 := congrArg (fun p => FormalMultilinearSeries.coeff p 2) h0
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h2
  have e1 : (2 : ℕ).divisorsAntidiagonal = {(1, 2), (2, 1)} := by decide
  have e2 : RR 1 = 1 := by
    have : (1 : ℕ).divisorsAntidiagonal = {(1, 1)} := by decide
    simp only [RR, LSeries.convolution_def, this]; simp [x4, sh, al]
  have e3 : RR2 2 = RR 2 + 1 := by
    simp only [RR2, LSeries.convolution_def, e1]
    rw [Finset.sum_pair (by decide), om_one, om_two, e2]; ring
  rw [e3] at h2
  have h4 : FormalMultilinearSeries.coeff (0 : FormalMultilinearSeries ℂ ℂ ℂ) 2 = 0 := rfl
  rw [h4] at h2
  have h3 : (1 : ℂ) = 0 := by linear_combination h2
  exact one_ne_zero h3

noncomputable def Ph4 : ZMod 4 → ℂ := fun j => ((ZMod.χ₄ j : ℤ) : ℂ)
noncomputable def Phal : ZMod 2 → ℂ := fun j => if j = 0 then -1 else 1
noncomputable def Pho : ZMod 2 → ℂ := fun j => if j = 0 then 0 else 1

lemma x4_eq (n : ℕ) : x4 n = Ph4 (n : ZMod 4) := by
  rw [Ph4, ZMod.χ₄_nat_eq_if_mod_four, x4]; split_ifs <;> simp

lemma al_eq (n : ℕ) : al n = Phal (n : ZMod 2) := by
  simp only [Phal, al, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

lemma o2_eq (n : ℕ) : o2 n = Pho (n : ZMod 2) := by
  simp only [Pho, o2, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

lemma LS_ZMod {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) {f : ℕ → ℂ} (h : ∀ n, f n = Φ (n : ZMod N)) {s : ℂ}
    (hs : 1 < s.re) : LSeries f s = ZMod.LFunction Φ s := by
  rw [ZMod.LFunction_eq_LSeries Φ hs]
  congr 1
  funext n; exact h n

lemma LS_shift (f : ℕ → ℂ) (s : ℂ) : LSeries (sh f) s = LSeries f (s + 1) := by
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hn', Complex.cpow_one, sh,
      div_div, mul_comm]

lemma mero {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (s : ℂ) : MeromorphicAt (ZMod.LFunction Φ) s := by
  have hd : ∀ z : ℂ, z ≠ 1 → DifferentiableAt ℂ (ZMod.LFunction Φ) z := fun z hz =>
    ZMod.differentiableAt_LFunction Φ z (Or.inl hz)
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  rcases eq_or_ne s 1 with rfl | hs
  · have hres := ZMod.LFunction_residue_one Φ
    set c := (∑ j, Φ j / (N : ℂ)) with hc
    set h := Function.update (fun s : ℂ => (s - 1) * ZMod.LFunction Φ s) 1 (∑ j, Φ j / (N : ℂ)) with hh
    have ha : AnalyticAt ℂ h 1 := by
      refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have h1 : DifferentiableAt ℂ (fun s : ℂ => (s - 1) * ZMod.LFunction Φ s) z :=
          (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s - 1) z).mul (hd z hz)
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact Function.update_of_ne hw _ _
      · exact continuousAt_update_same.mpr hres
    have h2 : MeromorphicAt (fun s : ℂ => h s / (s - 1)) 1 :=
      ha.meromorphicAt.div (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - 1) 1).meromorphicAt
    refine h2.congr ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    rw [hh, Function.update_of_ne hz]; field_simp
  · have : DifferentiableOn ℂ (ZMod.LFunction Φ) {1}ᶜ := fun z hz => (hd z hz).differentiableWithinAt
    exact (this.analyticAt (hopen.mem_nhds hs)).meromorphicAt

lemma mero_shift {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (s : ℂ) :
    MeromorphicAt (fun s => ZMod.LFunction Φ (s + 1)) s :=
  (mero Φ (s + 1)).comp_analyticAt (g := fun s => s + 1) (by fun_prop)

def MF (f : ℕ → ℂ) : Prop := f 1 = 1 ∧ ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m * f n

lemma MF.conv {f g : ℕ → ℂ} (hf : MF f) (hg : MF g) :
    (LSeries.convolution f g) 1 = 1 ∧ ∀ m n : ℕ, m.Coprime n → (LSeries.convolution f g) (m * n) = (LSeries.convolution f g) m * (LSeries.convolution f g) n := by
  have key : ∀ f : ℕ → ℂ, MF f → (toArithmeticFunction f).IsMultiplicative := by
    intro f hf
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by simpa [toArithmeticFunction] using hf.1, fun {m n} hm hn hmn => ?_⟩
    have := hf.2 m n hm hn hmn
    simpa [toArithmeticFunction, hm, hn] using this
  have h := (key f hf).mul (key g hg)
  exact ⟨h.map_one, fun m n hmn => h.map_mul_of_coprime hmn⟩

lemma MF_x4 : MF x4 := by
  refine ⟨by simp [x4], fun m n _ _ _ => ?_⟩
  rw [x4_eq, x4_eq, x4_eq, Ph4]; push_cast; rw [map_mul]; push_cast; rfl

lemma MF_o2 : MF o2 := by
  refine ⟨by simp [o2], fun m n _ _ _ => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;>
    simp [o2, Nat.mul_mod, h, h']

lemma MF_al : MF al := by
  refine ⟨by simp [al], fun m n _ _ hmn => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rcases Nat.mod_two_eq_zero_or_one n with h' | h'
  · exfalso
    have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero h')
    rw [hmn] at this; omega
  all_goals simp [al, Nat.mul_mod, h, h']

lemma MF.sh {f : ℕ → ℂ} (hf : MF f) : MF (sh f) := by
  refine ⟨by simp [_root_.sh, hf.1], fun m n hm hn hmn => ?_⟩
  rw [_root_.sh, _root_.sh, _root_.sh, hf.2 m n hm hn hmn]; push_cast; rw [mul_div_mul_comm]

lemma MF_om : MF om := by
  refine ⟨om_one, fun m n hm hn hmn => ?_⟩
  by_cases h1 : m ∈ Set.range (fun k : ℕ => 2 ^ k)
  · by_cases h2 : n ∈ Set.range (fun k : ℕ => 2 ^ k)
    · obtain ⟨i, rfl⟩ := h1
      obtain ⟨j, rfl⟩ := h2
      rcases i with _ | i
      · simp [om_one]
      · rcases j with _ | j
        · simp [om_one]
        · exfalso
          have := Nat.dvd_gcd (Dvd.intro_left (2 ^ i) (pow_succ 2 i).symm) (Dvd.intro_left (2 ^ j) (pow_succ 2 j).symm)
          simp only at hmn
          rw [hmn] at this; omega
    · rw [om_off h2, mul_zero, om_off]
      rintro ⟨k, hk⟩
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left m hk.symm : n ∣ 2 ^ k)
      exact h2 ⟨j, hj.symm⟩
  · rw [om_off h1, zero_mul, om_off]
    rintro ⟨k, hk⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro n hk.symm : m ∣ 2 ^ k)
    exact h1 ⟨j, hj.symm⟩

lemma om_LS (s : ℂ) : LSeriesSummable om s := by
  refine Summable.of_norm_bounded (om_abs ⌈-s.re⌉₊) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [om_zero]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hp : (0 : ℝ) < n := by linarith
    rw [LSeries.norm_term_eq, if_neg hn, div_eq_mul_inv, ← Real.rpow_neg hp.le, ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)) (norm_nonneg _)

lemma om_mero (s : ℂ) : MeromorphicAt (LSeries om) s := by
  refine (LSeries_analyticOnNhd om s ?_).meromorphicAt
  have h := (om_LS (s - 1)).abscissaOfAbsConv_le
  refine lt_of_le_of_lt h ?_
  exact_mod_cast (by simp : (s - 1).re < s.re)

lemma RR_LS {s : ℂ} (hs : 1 < s.re) : LSeriesSummable RR s ∧
    LSeries RR s = ZMod.LFunction Ph4 s * ZMod.LFunction Phal (s + 1) := by
  have h1 := bdd_summable x4_norm hs
  have h2 := bdd_summable (sh_norm al_norm) hs
  refine ⟨h1.convolution h2, ?_⟩
  have hs' : 1 < (s + 1).re := by simp; linarith
  rw [RR, LSeries_convolution' h1 h2, LS_shift, LS_ZMod Ph4 x4_eq hs, LS_ZMod Phal al_eq hs']

lemma TT_LS {s : ℂ} (hs : 1 < s.re) : LSeries TT s = ZMod.LFunction Ph4 (s + 1) * ZMod.LFunction Pho s := by
  have h1 := bdd_summable (sh_norm x4_norm) hs
  have h2 := bdd_summable o2_norm hs
  have hs' : 1 < (s + 1).re := by simp; linarith
  rw [TT, LSeries_convolution' h1 h2, LS_shift, LS_ZMod Ph4 x4_eq hs', LS_ZMod Pho o2_eq hs]

lemma RR_isL : IsLFunction 1 RR := by
  obtain ⟨h1, h2⟩ := MF_x4.conv MF_al.sh
  refine ⟨⟨RR, h1, h2, fun m _ => (one_mul _).symm⟩, 1, fun s => ZMod.LFunction Ph4 s * ZMod.LFunction Phal (s + 1),
    fun s hs => ⟨(RR_LS hs).1, (RR_LS hs).2.symm⟩, fun s => (mero _ s).mul (mero_shift _ s)⟩

lemma RR2_isL : IsLFunction 1 RR2 := by
  obtain ⟨h1, h2⟩ := MF_x4.conv MF_al.sh
  have hR : MF RR := ⟨h1, fun m n _ _ h => h2 m n h⟩
  obtain ⟨h3, h4⟩ := hR.conv MF_om
  refine ⟨⟨RR2, h3, h4, fun m _ => (one_mul _).symm⟩, 1,
    fun s => ZMod.LFunction Ph4 s * ZMod.LFunction Phal (s + 1) * LSeries om s,
    fun s hs => ⟨(RR_LS hs).1.convolution (om_LS s), ?_⟩, fun s => ((mero _ s).mul (mero_shift _ s)).mul (om_mero s)⟩
  rw [RR2, LSeries_convolution' (RR_LS hs).1 (om_LS s), (RR_LS hs).2]

lemma TT_isL (c : ℂ) {a : ℕ → ℂ} (ha : ∀ m, a m = c * TT m) : IsLFunction c a := by
  obtain ⟨h1, h2⟩ := MF_x4.sh.conv MF_o2
  have e : a = c • TT := by funext m; rw [ha, Pi.smul_apply, smul_eq_mul]
  refine ⟨⟨TT, h1, h2, fun m _ => ha m⟩, 1, fun s => c * (ZMod.LFunction Ph4 (s + 1) * ZMod.LFunction Pho s),
    fun s hs => ⟨?_, ?_⟩, fun s => (MeromorphicAt.const c s).mul ((mero_shift _ s).mul (mero _ s))⟩
  · rw [e]; exact (TT_summable hs).smul c
  · rw [e, LSeries_smul, TT_LS hs]

end Conv

lemma RR_bound {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℂ, 0 < y.im → δ * ‖y‖ ≤ y.im →
    ‖qSeries RR y - ∑ n ∈ Finset.range N, bb n * y ^ n‖ ≤ C * ‖y‖ ^ N := by
  have hc : 0 < 2 * Real.pi * δ := by have := Real.pi_pos; positivity
  obtain ⟨C, hC, h⟩ := boole' hc (FF_fam hδ) N
  refine ⟨C * 2 ^ N, by positivity, fun y hy hs => ?_⟩
  have h0 : (2 : ℂ) * y ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    rintro rfl; simp at hy
  have hmem : (2 : ℂ) * y ∈ Sec δ := by
    have := Sec_smul (show y ∈ Sec δ from hs) (r := 2) (by norm_num)
    simpa using this
  have h1 := h _ hmem h0 (1 / 2) (by constructor <;> norm_num)
  rw [RR_qS hy]
  have e : ∑ n ∈ Finset.range N, bb n * y ^ n = ∑ n ∈ Finset.range N, (eps n (1 / 2) : ℂ) * FF n 0 * (2 * y) ^ n :=
    Finset.sum_congr rfl fun n _ => by rw [bb, mul_pow]; ring
  rw [e]
  refine h1.trans (le_of_eq ?_)
  rw [norm_mul, mul_pow]; norm_num; ring

lemma RR2_bound {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℂ, 0 < y.im → δ * ‖y‖ ≤ y.im →
    ‖qSeries RR2 y - ∑ n ∈ Finset.range N, bb n * y ^ n‖ ≤ C * ‖y‖ ^ N := by
  obtain ⟨C, hC, h⟩ := RR_bound hδ N
  have hs := (om_abs N).mul_left C
  refine ⟨∑' b : ℕ, C * (‖om b‖ * (b : ℝ) ^ N), tsum_nonneg fun b => by positivity, fun y hy hsec => ?_⟩
  have h1 := RR2_qS hy
  have h2 : HasSum (fun b : ℕ => om b * ∑ n ∈ Finset.range N, bb n * ((b : ℂ) * y) ^ n)
      (∑ n ∈ Finset.range N, bb n * y ^ n) := by
    have := hasSum_sum (s := Finset.range N) (fun n _ => (om_moment n).mul_left (bb n * y ^ n))
    simp only [mul_one] at this
    refine this.congr_fun fun b => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [mul_pow]; ring
  have h3 := h1.sub h2
  rw [← h3.tsum_eq, ← tsum_mul_right]
  refine tsum_of_norm_bounded (hs.mul_right _).hasSum fun b => ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simp [om_zero]
  · have hbp : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
    have i1 : ((b : ℂ) * y).im = b * y.im := by simp
    have i2 : ‖(b : ℂ) * y‖ = b * ‖y‖ := by rw [norm_mul, Complex.norm_natCast]
    have h4 := h ((b : ℂ) * y) (by rw [i1]; positivity) (by rw [i1, i2]; nlinarith)
    rw [← mul_sub, norm_mul]
    calc _ ≤ ‖om b‖ * (C * ‖(b : ℂ) * y‖ ^ N) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ = _ := by rw [i2, mul_pow]; ring

lemma asym_of_bound {R : ℕ → ℂ} (h : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℂ, 0 < y.im → δ * ‖y‖ ≤ y.im →
    ‖qSeries R y - ∑ n ∈ Finset.range N, bb n * y ^ n‖ ≤ C * ‖y‖ ^ N) : IsAsymptoticExpansion (qSeries R) bb := by
  intro δ hδ N
  obtain ⟨C, -, hC⟩ := h δ hδ N
  refine IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC y hy.1 hy.2

lemma lap_int {φ : ℝ} (hφ : Real.sin (2 * φ) ≠ 0) {y : ℂ} (hre : 0 < (cexp (I * φ) / y).re) :
    MeasureTheory.IntegrableOn (laplaceIntegrand BB φ y) (Set.Ioi 0) := by
  obtain ⟨K, hK, h⟩ := BB_ray hφ
  have h1 := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) one_pos hre).const_mul K
  refine MeasureTheory.Integrable.mono' h1 ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have h2 : ContinuousAt BB ((t : ℂ) * cexp (I * φ)) := (h t ht).1.continuousAt
    have h3 : ContinuousAt (fun t : ℝ => BB ((t : ℂ) * cexp (I * φ))) t :=
      ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) * cexp (I * φ)) h2 (by fun_prop)
    have h4 : ContinuousAt (fun t : ℝ => cexp (-((t : ℂ) * cexp (I * φ)) / y)) t := by fun_prop
    exact ((h4.mul h3).mul continuousAt_const).continuousWithinAt
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have h2 := (h t ht).2
    have h3 : ‖cexp (I * φ)‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
    have h4 : ‖cexp (-((t : ℂ) * cexp (I * φ)) / y)‖ = Real.exp (-(cexp (I * φ) / y).re * t) := by
      rw [Complex.norm_exp]; congr 1
      have : -((t : ℂ) * cexp (I * φ)) / y = ((-t : ℝ) : ℂ) * (cexp (I * φ) / y) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]; ring
    rw [laplaceIntegrand, norm_mul, norm_mul, h3, h4, mul_one, Real.rpow_one]
    calc _ ≤ Real.exp (-(cexp (I * φ) / y).re * t) * (K * t) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by ring

lemma ev_int {y : ℂ} (hy : 0 < y.im) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    MeasureTheory.IntegrableOn (laplaceIntegrand BB (Real.pi / 2 + ε) y) (Set.Ioi 0) ∧
    MeasureTheory.IntegrableOn (laplaceIntegrand BB (Real.pi / 2 - ε) y) (Set.Ioi 0) := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hv : 0 < (cexp (I * ((Real.pi / 2 : ℝ) : ℂ)) / y).re := by
    have : cexp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
      rw [mul_comm]; push_cast; exact Complex.exp_pi_div_two_mul_I
    rw [this, Complex.div_re]
    have : 0 < Complex.normSq y := Complex.normSq_pos.mpr hy0
    simp only [I_re, I_im, zero_mul, zero_div, one_mul, zero_add]
    positivity
  have c1 : ContinuousAt (fun ε : ℝ => (cexp (I * ((Real.pi / 2 + ε : ℝ) : ℂ)) / y).re) 0 := by fun_prop
  have c2 : ContinuousAt (fun ε : ℝ => (cexp (I * ((Real.pi / 2 - ε : ℝ) : ℂ)) / y).re) 0 := by fun_prop
  have e1 := c1.eventually (lt_mem_nhds (by simpa using hv))
  have e2 := c2.eventually (lt_mem_nhds (by simpa using hv))
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < Real.pi / 2 by have := Real.pi_pos; positivity))] with ε h1 h2 h3 h4
  have h3' : 0 < ε := h3
  have h4' : ε < Real.pi / 2 := h4
  have hs : 0 < Real.sin (2 * ε) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨lap_int ?_ h1, lap_int ?_ h2⟩
  · rw [show 2 * (Real.pi / 2 + ε) = 2 * ε + Real.pi by ring, Real.sin_add_pi]; linarith
  · rw [show 2 * (Real.pi / 2 - ε) = Real.pi - 2 * ε by ring, Real.sin_pi_sub]; exact hs.ne'

lemma BB_struct : HasModularResurgentStructure bb AA SS BB := by
  have hc : (-4 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  refine ⟨AA_ne, ⟨?_, fun ζ h => BB_analytic h⟩, BB_pole, ⟨-4 * I, hc, TT_isL _ fun m => ?_⟩,
    ⟨-(-4 * I), neg_ne_zero.mpr hc, TT_isL _ fun m => ?_⟩⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with ζ hζ
    exact BB_series (mem_ball_zero_iff.mp hζ).le
  · simp [SS]
  · simp [SS]

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11550_c2.main := by
  intro hconj
  obtain ⟨y, hy, hne⟩ := RR2_ne
  have hpi := Real.pi_pos
  have hexp : cexp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
    rw [mul_comm]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hexp' : cexp (-(I * ((Real.pi / 2 : ℝ) : ℂ))) = -I := by
    rw [Complex.exp_neg, hexp, Complex.inv_I]
  have hA : AA = ‖AA‖ * cexp (I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    have : ‖AA‖ = Real.pi / 4 := by
      rw [AA, norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hpi.le]; norm_num
    rw [this, hexp, AA]; push_cast; ring
  have hre : ∀ y : ℂ, 0 < y.im → 0 < (cexp (-(I * ((Real.pi / 2 : ℝ) : ℂ))) * y).re := by
    intro y hy; rw [hexp']; simpa using hy
  have key : ∀ R : ℕ → ℂ, IsLFunction 1 R → IsAsymptoticExpansion (qSeries R) bb →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), medianSum (bb 0) BB (Real.pi / 2) ε y = qSeries R y := fun R h1 h2 =>
    hconj R bb AA (Real.pi / 2) SS BB h1 h2 BB_struct (by positivity) (by linarith) hA
      (fun y hy _ => ev_int hy) y hy (hre y hy)
  have k1 := key RR RR_isL (asym_of_bound fun δ hδ N => RR_bound hδ N)
  have k2 := key RR2 RR2_isL (asym_of_bound fun δ hδ N => RR2_bound hδ N)
  obtain ⟨ε, h1, h2⟩ := (k1.and k2).exists
  exact hne (h2.symm.trans h1)
