import OMAStatements.S_mo_326854_c2

open Set Filter Topology Metric
open OMA.S_mo_326854_c2
noncomputable section
namespace Tychonoff

/- The time coefficients come from the holomorphic extension off the origin.
   Only their restrictions to positive real times will be differentiated. -/
def seed (z : ℂ) := Complex.exp (-(z⁻¹ ^ 2))

def a (n : ℕ) (t : ℝ) := if 0 < t then (iteratedDeriv n seed (t : ℂ)).re else 0

lemma analytic_seed {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ seed z := by
  exact (((analyticAt_id.inv hz).pow 2).neg).cexp

lemma da (n : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (a n) (a (n+1) t) t := by
  have h (m : ℕ) : AnalyticAt ℂ (iteratedDeriv m seed) (t : ℂ) := by
    induction m with
    | zero => simpa using analytic_seed (z := (t : ℂ)) (by exact_mod_cast ht.ne')
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
  rw [a, if_pos ht, iteratedDeriv_succ]
  apply (h n).differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs using if_pos hs

lemma away {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z - t‖ ≤ t / 4) :
    3 * t / 4 ≤ ‖z‖ := by
  have h := norm_sub_norm_le (t : ℂ) z
  rw [Complex.norm_of_nonneg ht.le, norm_sub_rev] at h
  linarith

/- On |z-t| = t/4, the point t/z lies within 1/3 of 1. -/
lemma seed_bound {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z - t‖ = t / 4) :
    ‖seed z‖ ≤ Real.exp (-(1/t)^2 / 4) := by
  have h := away ht hz.le
  have hz' : 0 < ‖z‖ := by linarith
  have hn := norm_pos_iff.mp hz'
  let w : ℂ := (t : ℂ) / z
  have hw : ‖w - 1‖ ≤ 1 / 3 := by
    rw [show w - 1 = ((t : ℂ) - z) / z by unfold w; field_simp,
      norm_div, norm_sub_rev, hz, div_le_iff₀ hz']
    linarith
  have hr := (Complex.abs_re_le_norm (w - 1)).trans hw
  have hi := (Complex.abs_im_le_norm (w - 1)).trans hw
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    abs_le] at hr hi
  have hw2 : 1 / 4 ≤ (w ^ 2).re := by
    rw [sq, Complex.mul_re]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (sub_nonneg.mpr hi.1),
      sq_nonneg (w.re - 2/3)]
  have he : z⁻¹ ^ 2 = (↑((1/t)^2 : ℝ) : ℂ) * w ^ 2 := by
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    unfold w
    push_cast
    field_simp
  change ‖Complex.exp (-(z⁻¹ ^ 2))‖ ≤ _
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, he, Complex.re_ofReal_mul]
  nlinarith [mul_le_mul_of_nonneg_left hw2 (sq_nonneg (1/t))]

lemma a_bound (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖a n t‖ ≤ n.factorial * Real.exp (-(1/t)^2 / 4) * (4/t)^n := by
  rw [a, if_pos ht, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hd : DifferentiableOn ℂ seed (closedBall (t : ℂ) (t/4)) := by
    intro z hz
    have h := away ht (mem_closedBall_iff_norm.mp hz)
    exact (analytic_seed (norm_pos_iff.mp (by linarith : 0 < ‖z‖))).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by positivity : 0 < t/4) (hd.diffContOnCl_ball Subset.rfl)
    (fun _ hz => seed_bound ht (mem_sphere_iff_norm.mp hz))
  rw [div_eq_mul_inv, ← inv_pow, inv_div] at h
  exact h

lemma fact (n : ℕ) : (n+1).factorial * n.factorial ≤ (2*n).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by omega, Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n), Nat.factorial_succ (n+1), Nat.factorial_succ n]
    calc
      _ = (n+2) * (n+1) * ((n+1).factorial * n.factorial) := by
        rw [Nat.factorial_succ n]; ring
      _ ≤ (2*n+2) * (2*n+1) * (2*n).factorial := by gcongr <;> omega
      _ = _ := by ring

/- S 0 0 is the solution, S 1 1 its spatial derivative, and S 1 0
   both the time derivative and the second spatial derivative. -/
def term (k j : ℕ) (t x : ℝ) (n : ℕ) :=
  a (n+k) t * x^(2*n+j) / (2*n+j).factorial

def S (k j : ℕ) (t x : ℝ) := ∑' n, term k j t x n

def major (k j : ℕ) (B M E : ℝ) (n : ℕ) :=
  (E * B^k * M^j) * ((B * M^2)^n / n.factorial)

lemma major_sum (k j : ℕ) (B M E : ℝ) :
    HasSum (major k j B M E) (E * B^k * M^j * Real.exp (B * M^2)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (B * M^2)).mul_left _

lemma bound {k : ℕ} (hk : k ≤ 1) (j : ℕ) {t x B M E : ℝ} (ht : 0 < t)
    (hb : 4/t ≤ B) (hm : |x| ≤ M) (he : Real.exp (-(1/t)^2 / 4) ≤ E) (n : ℕ) :
    ‖term k j t x n‖ ≤ major k j B M E n := by
  have hB : 0 ≤ B := le_trans (by positivity) hb
  have hM := (abs_nonneg x).trans hm
  have hE := (Real.exp_pos _).le.trans he
  have hf : ((n+k).factorial : ℝ) * n.factorial ≤ (2*n+j).factorial := by
    exact_mod_cast (calc
      (n+k).factorial * n.factorial ≤ (n+1).factorial * n.factorial :=
        Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))
      _ ≤ (2*n).factorial := fact n
      _ ≤ (2*n+j).factorial := Nat.factorial_le (by omega))
  have ha : ‖a (n+k) t‖ ≤ (n+k).factorial * E * B^(n+k) := by
    refine (a_bound _ ht).trans ?_
    gcongr
  rw [term, norm_div, norm_mul, norm_pow, Real.norm_eq_abs x, Real.norm_natCast]
  calc
    _ ≤ ((n+k).factorial * E * B^(n+k)) * M^(2*n+j) / (2*n+j).factorial := by gcongr
    _ ≤ ((n+k).factorial * E * B^(n+k)) * M^(2*n+j) /
        (((n+k).factorial : ℝ) * n.factorial) := by gcongr
    _ = major k j B M E n := by
      unfold major
      rw [pow_add, pow_add, pow_mul, mul_pow]
      have hf' : ((n+k).factorial : ℝ) ≠ 0 := by positivity
      field_simp

lemma local_bound {k : ℕ} (hk : k ≤ 1) (j : ℕ) {t x d M : ℝ}
    (hd : 0 < d) (ht : d < t) (hx : x ∈ Ioo (-M) M) (n : ℕ) :
    ‖term k j t x n‖ ≤ major k j (4/d) M 1 n := by
  apply bound hk j (hd.trans ht) (by gcongr) (abs_lt.mpr hx).le
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (1/t)])

lemma summ {k : ℕ} (hk : k ≤ 1) (j : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (term k j t x) :=
  .of_norm_bounded (major_sum k j (4/t) |x| (Real.exp (-(1/t)^2 / 4))).summable
    (bound hk j ht le_rfl le_rfl le_rfl)

lemma box (x : ℝ) : x ∈ Ioo (-(|x| + 1)) (|x| + 1) :=
  abs_lt.mp (by linarith)

lemma continuous_pos {k : ℕ} (hk : k ≤ 1) (j : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => S k j p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t,x⟩ hp
  have ht : 0 < t := hp.1
  let U := Ioi (t/2) ×ˢ Ioo (-(|x| + 1)) (|x| + 1)
  have hu : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hmem : (t,x) ∈ U := ⟨half_lt_self ht, box x⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => S k j p.1 p.2) U := by
    refine continuousOn_tsum (f := fun n (p : ℝ × ℝ) => term k j p.1 p.2 n) ?_
      (major_sum k j (4/(t/2)) (|x|+1) 1).summable
      (fun n p h => local_bound hk j (half_pos ht) h.1 h.2 n)
    intro n p h
    have ha := (da (n+k) ((half_pos ht).trans h.1)).continuousAt
    exact (((ha.comp continuousAt_fst).mul (continuousAt_snd.pow _)).div_const _).continuousWithinAt
  exact (hc.continuousAt (hu.mem_nhds hmem)).continuousWithinAt

lemma dt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => S 0 0 s x) (S 1 0 t x) t := by
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n s => term 0 0 s x n) (g' := fun n s => term 1 0 s x n)
    (major_sum 1 0 (4/(t/2)) (|x|+1) 1).summable isOpen_Ioi isPreconnected_Ioi ?_
    (fun n s hs => local_bound le_rfl 0 (half_pos ht) hs (box x) n)
    (half_lt_self ht) (summ (by decide : 0 ≤ 1) 0 ht x) (half_lt_self ht)
  intro n s hs
  exact ((da n ((half_pos ht).trans hs)).mul_const _).div_const _

lemma monomial (c x : ℝ) (m : ℕ) :
    HasDerivAt (fun y : ℝ => c * y^(m+1) / (m+1).factorial)
      (c * x^m / m.factorial) x := by
  convert! ((hasDerivAt_pow (m+1) x).const_mul c).div_const ((m+1).factorial : ℝ) using 1
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

lemma dx {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (S 0 0 t) (S 1 1 t x) x := by
  have split : S 0 0 t = fun y => a 0 t + ∑' n, term 0 0 t y (n+1) := by
    funext y
    rw [S, (summ (by decide : 0 ≤ 1) 0 ht y).tsum_eq_zero_add]
    simp [term]
  rw [split]
  apply HasDerivAt.const_add
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => term 0 0 t y (n+1)) (g' := fun n y => term 1 1 t y n)
    (major_sum 1 1 (4/(t/2)) (|x|+1) 1).summable isOpen_Ioo isPreconnected_Ioo ?_
    (fun n y hy => local_bound le_rfl 1 (half_pos ht) (half_lt_self ht) hy n)
    (box x) ((summable_nat_add_iff 1).mpr (summ (by decide : 0 ≤ 1) 0 ht x)) (box x)
  intro n y _
  simp only [term, Nat.add_zero, show 2 * (n+1) = 2*n+1+1 by omega]
  exact monomial _ _ _

lemma dxx {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (S 1 1 t) (S 1 0 t x) x := by
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => term 1 1 t y n) (g' := fun n y => term 1 0 t y n)
    (major_sum 1 0 (4/(t/2)) (|x|+1) 1).summable isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => monomial (a (n+1) t) y (2*n))
    (fun n y hy => local_bound le_rfl 0 (half_pos ht) (half_lt_self ht) hy n)
    (box x) (summ le_rfl 1 ht x) (box x)

lemma initial (x : ℝ) : S 0 0 0 x = 0 := by simp [S, term, a]

/- Keeping the Gaussian factor in the Cauchy estimate gives a bound
   tending to zero jointly as (t,x) approaches any point (0,x₀). -/
lemma boundary_bound {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖S 0 0 t x‖ ≤ t * Real.exp ((4*x^2 + 1)^2) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [initial]
  have hsum := tsum_of_norm_bounded
    (major_sum 0 0 (4/t) |x| (Real.exp (-(1/t)^2 / 4)))
    (bound (by decide : 0 ≤ 1) 0 h le_rfl le_rfl le_rfl)
  simp only [pow_zero, mul_one, sq_abs, ← Real.exp_add] at hsum
  refine hsum.trans ?_
  rw [mul_comm t, ← div_le_iff₀ h, div_eq_mul_one_div]
  calc
    _ ≤ Real.exp (-(1/t)^2 / 4 + 4/t * x^2) * Real.exp (1/t) := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1/t)]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp, show 4/t = 4*(1/t) by ring]
      nlinarith only [sq_nonneg (1/t / 2 - (4*x^2 + 1))]

lemma continuous_closed :
    ContinuousOn (fun p : ℝ × ℝ => S 0 0 p.1 p.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨t,x⟩ hp
  rcases (show 0 ≤ t from hp.1).eq_or_lt with h | h
  · subst t
    change Tendsto (fun p : ℝ × ℝ => S 0 0 p.1 p.2)
      (𝓝[Ici 0 ×ˢ univ] (0,x)) (𝓝 (S 0 0 0 x))
    rw [initial, tendsto_zero_iff_norm_tendsto_zero]
    have hc : Continuous (fun p : ℝ × ℝ => p.1 * Real.exp ((4*p.2^2 + 1)^2)) := by fun_prop
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun p : ℝ × ℝ => p.1 * Real.exp ((4*p.2^2 + 1)^2)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp using boundary_bound hp.1 p.2
    · have hh := hc.continuousWithinAt (s := Ici (0:ℝ) ×ˢ univ) (x := (0,x))
      simpa [ContinuousWithinAt] using hh
  · exact ((continuous_pos (by decide : 0 ≤ 1) 0).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (t,x) ∈ Ioi 0 ×ˢ univ from
        ⟨h, mem_univ _⟩))).continuousWithinAt

lemma nonzero : S 0 0 1 0 ≠ 0 := by
  rw [S, (summ (by decide : 0 ≤ 1) 0 one_pos 0).tsum_eq_zero_add]
  have tail (n : ℕ) : term 0 0 1 0 (n+1) = 0 := by
    simp [term, zero_pow (show 2*(n+1) ≠ 0 by omega)]
  simp only [tail, tsum_zero, add_zero]
  have he := Complex.ofReal_exp (-1)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at he
  simp [term, a, seed]
  rw [← he, Complex.ofReal_re]
  exact (Real.exp_pos _).ne'

lemma classical_solution : IsClassicalSolution (S 0 0) := by
  have hx {t : ℝ} (ht : 0 < t) : deriv (S 0 0 t) = S 1 1 t :=
    funext fun x => (dx ht x).deriv
  have hxx {t : ℝ} (ht : 0 < t) (x : ℝ) :
      HasDerivAt (deriv (S 0 0 t)) (S 1 0 t x) x := by
    rw [hx ht]
    exact dxx ht x
  refine ⟨continuous_closed, initial, fun t ht x =>
    ⟨(dt ht x).differentiableAt, (dx ht x).differentiableAt, (hxx ht x).differentiableAt⟩,
    ?_, ?_, ?_, ?_⟩
  · exact (continuous_pos le_rfl 0).congr fun p hp => (dt hp.1 p.2).deriv
  · exact (continuous_pos le_rfl 1).congr fun p hp => (dx hp.1 p.2).deriv
  · exact (continuous_pos le_rfl 0).congr fun p hp => (hxx hp.1 p.2).deriv
  · intro t ht x
    rw [(dt ht x).deriv, (hxx ht x).deriv, σ, μ, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring

end Tychonoff

theorem OMA.solution : type_of% @OMA.S_mo_326854_c2.main := by
  refine ⟨?_, Tychonoff.S 0 0, Tychonoff.classical_solution, 1, 0, one_pos, Tychonoff.nonzero⟩
  simp [IsClassicalSolution, φ, continuousOn_const]

end

