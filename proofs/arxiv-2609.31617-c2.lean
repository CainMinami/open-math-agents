import OMAStatements.S_arxiv_2609_31617_c2
import Mathlib

/-!
Proof of arxiv-2609.31617-c2. Source of the result: Benjy Firester, Raphael Tsiamis, Zihui Zhao,
https://arxiv.org/abs/2609.31617 (Theorem 1.1, Lemma 4.1 and the inequality after Proposition 4.3).

Both cones have the form `C |x| F(h(x)/|x|^2)`, where `h` is the squared length of the first `k`
coordinates (`k = 2` and `k = 1`) and `F` is the hypergeometric series with parameters
`((n-1)/2, -1/2; k/2)`, cut off at its first zero. Harmonicity and the gradient are computed from
the hypergeometric equation, the densities by Fubini. The comparison of the densities is uniform
in `n`: the density of the first cone is at most `0.804` and that of the second one is larger
than `0.804` for `n ≥ 6` (`0.81` for `n = 5`), by truncated series and a rational tail bound whose
numerators are polynomials with positive coefficients.
-/

open MeasureTheory Filter Topology OMA.S_arxiv_2609_31617_c2

namespace OnePhaseDensity


/-- hypergeometric coefficients -/
noncomputable def hc (α c : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => hc α c j * ((α + j) * (j - 1/2) / ((c + j) * (j + 1)))

/-- derived coefficients -/
def dco (a : ℕ → ℝ) : ℕ → ℝ := fun j => (j+1) * a (j+1)

/-- power series sum -/
noncomputable def ps (a : ℕ → ℝ) (z : ℝ) : ℝ := ∑' j, a j * z ^ j

/-- summability at every radius below one -/
def Good (a : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun j => |a j| * r ^ j

theorem Good.dc {a : ℕ → ℝ} (h : Good a) : Good (dco a) := by
  intro r hr0 hr1
  obtain ⟨s, hs1, hs2⟩ := exists_between hr1
  have hs0 : 0 < s := lt_of_le_of_lt hr0 hs1
  have h1 := (summable_nat_add_iff 1).2 (h s hs0.le hs2)
  have hq0 : 0 ≤ r / s := div_nonneg hr0 hs0.le
  have hq1 : r / s < 1 := (div_lt_one hs0).2 hs1
  have h2 : Tendsto (fun j : ℕ => ((j:ℝ)) * (r/s)^j) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hq0 hq1
  have h3 : Tendsto (fun j : ℕ => (r/s)^j) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have h4 : Tendsto (fun j : ℕ => ((j:ℝ)+1) * (r/s)^j) atTop (𝓝 0) := by
    have := h2.add h3
    simp only [add_zero] at this
    refine this.congr fun j => by ring
  have h5 : ∀ᶠ j : ℕ in atTop, ((j:ℝ)+1) * (r/s)^j ≤ s := (h4.eventually_lt_const hs0).mono fun _ h => h.le
  refine Summable.of_norm_bounded_eventually_nat h1 ?_
  filter_upwards [h5] with j hj
  have hsj : 0 < s ^ j := pow_pos hs0 j
  have e : r ^ j = (r/s)^j * s^j := by rw [div_pow, div_mul_cancel₀ _ hsj.ne']
  have : 0 ≤ |dco a j| * r^j := by positivity
  rw [Real.norm_of_nonneg this]
  simp only [dco]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (j:ℝ)+1), e, pow_succ]
  have : |a (j+1)| * (((j:ℝ)+1) * (r/s)^j) * s^j ≤ |a (j+1)| * s * s^j := by gcongr
  nlinarith [this]

theorem Good.summable {a : ℕ → ℝ} (h : Good a) {z : ℝ} (hz : |z| < 1) : Summable fun j => a j * z ^ j := by
  refine Summable.of_norm ?_
  refine (h |z| (abs_nonneg _) hz).congr fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]

theorem Good.hasDerivAt {a : ℕ → ℝ} (h : Good a) {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (ps a) (ps (dco a) z) z := by
  obtain ⟨s, hs1, hs2⟩ := exists_between hz
  have hs0 : 0 < s := lt_of_le_of_lt (abs_nonneg _) hs1
  have hu := h.dc s hs0.le hs2
  have key : HasDerivAt (fun y => ∑' j, a (j+1) * y^(j+1)) (∑' j, dco a j * z^j) z := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun j y => a (j+1) * y^(j+1))
      (g' := fun j y => dco a j * y^j) (u := fun j => |dco a j| * s^j) (t := Set.Ioo (-s) s) (y₀ := 0)
      hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ (by simp [hs0]) ?_ (abs_lt.1 hs1)
    · intro j y _
      have := ((hasDerivAt_pow (j+1) y).const_mul (a (j+1)))
      refine this.congr_deriv ?_
      simp only [dco]; push_cast; ring
    · intro j y hy
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have := abs_lt.2 hy
      gcongr
    · simp
  have h2 : ps a =ᶠ[𝓝 z] fun y => a 0 + ∑' j, a (j+1) * y^(j+1) := by
    have : ∀ᶠ y in 𝓝 z, |y| < 1 := (continuous_abs.tendsto z).eventually_lt_const hz
    filter_upwards [this] with y hy
    unfold ps
    rw [(h.summable hy).tsum_eq_zero_add]; simp
  exact (key.const_add (a 0)).congr_of_eventuallyEq h2

theorem hc_good {α c : ℝ} (hα : 0 < α) (hc' : 0 < c) : Good (hc α c) := by
  intro r hr0 hr1
  rcases hr0.eq_or_lt with h0 | h0
  · refine summable_of_ne_finset_zero (s := {0}) ?_
    intro j hj
    have : j ≠ 0 := by simpa using hj
    simp [← h0, this]
  have hne : ∀ j, hc α c j ≠ 0 := by
    intro j
    induction j with
    | zero => simp [hc]
    | succ j ih =>
      have h1 : (α + j) ≠ 0 := by positivity
      have h3 : (c + j) * ((j:ℝ)+1) ≠ 0 := by positivity
      have h2 : ((j:ℝ) - 1/2) ≠ 0 := by
        intro h
        have h' : (2 * j : ℝ) = 1 := by linarith
        have : 2 * j = 1 := by exact_mod_cast h'
        omega
      simp only [hc]
      exact mul_ne_zero ih (div_ne_zero (mul_ne_zero h1 h2) h3)
  refine summable_of_ratio_test_tendsto_lt_one (l := r) hr1 (Eventually.of_forall fun j => ?_) ?_
  · exact mul_ne_zero (abs_ne_zero.2 (hne j)) (pow_pos h0 j).ne'
  · have e : ∀ j : ℕ, ‖|hc α c (j+1)| * r^(j+1)‖ / ‖|hc α c j| * r^j‖
        = |(α + j) / (c + j) * (((j:ℝ) - 1/2) / (j+1))| * r := by
      intro j
      have h1 : |hc α c j| ≠ 0 := abs_ne_zero.2 (hne j)
      have h2 : r^j ≠ 0 := (pow_pos h0 j).ne'
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      simp only [hc]
      rw [abs_mul, pow_succ, div_mul_div_comm]
      field_simp
    simp_rw [e]
    have t1 : Tendsto (fun j : ℕ => (α + j) / (c + j)) atTop (𝓝 1) := by
      have := tendsto_add_mul_div_add_mul_atTop_nhds α c (1:ℝ) (d := 1) one_ne_zero
      simpa using this
    have t2 : Tendsto (fun j : ℕ => ((j:ℝ) - 1/2) / (j+1)) atTop (𝓝 1) := by
      have := tendsto_add_mul_div_add_mul_atTop_nhds (-1/2) 1 (1:ℝ) (d := 1) one_ne_zero
      simp only [one_mul, div_one] at this
      refine this.congr fun j => by ring
    have := ((t1.mul t2).abs).mul_const r
    simpa using this

theorem hc_ode {α c : ℝ} (hα : 0 < α) (hc' : 0 < c) {z : ℝ} (hz : |z| < 1) :
    z * (1 - z) * ps (dco (dco (hc α c))) z + (c - (α + 1/2) * z) * ps (dco (hc α c)) z
      + α / 2 * ps (hc α c) z = 0 := by
  have g := hc_good hα hc'
  have s0 := g.summable hz
  have s1 := g.dc.summable hz
  have s2 := g.dc.dc.summable hz
  set a := hc α c with ha
  -- shifted series
  have e1 : z * ps (dco a) z = ∑' j : ℕ, (j:ℝ) * a j * z^j := by
    have hs : Summable fun j : ℕ => (j:ℝ) * a j * z^j := by
      rw [← summable_nat_add_iff 1]
      refine (s1.mul_left z).congr fun j => by simp only [dco]; push_cast; ring
    rw [hs.tsum_eq_zero_add]
    simp only [ps, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact tsum_congr fun j => by simp only [dco]; push_cast; ring
  have e2 : z * ps (dco (dco a)) z = ∑' j : ℕ, (j:ℝ) * (j+1) * a (j+1) * z^j := by
    have hs : Summable fun j : ℕ => (j:ℝ) * (j+1) * a (j+1) * z^j := by
      rw [← summable_nat_add_iff 1]
      refine (s2.mul_left z).congr fun j => by simp only [dco]; push_cast; ring
    rw [hs.tsum_eq_zero_add]
    simp only [ps, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact tsum_congr fun j => by simp only [dco]; push_cast; ring
  have e3 : z * (z * ps (dco (dco a)) z) = ∑' j : ℕ, (j:ℝ) * (j-1) * a j * z^j := by
    have hs : Summable fun j : ℕ => (j:ℝ) * (j-1) * a j * z^j := by
      rw [← summable_nat_add_iff 2]
      refine (s2.mul_left (z^2)).congr fun j => by simp only [dco]; push_cast; ring
    rw [← hs.sum_add_tsum_nat_add 2]
    simp only [ps, ← tsum_mul_left]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_mul, zero_add,
      Nat.cast_one, sub_self, mul_zero, add_zero]
    exact tsum_congr fun j => by simp only [dco]; push_cast; ring
  have hs1 : Summable fun j : ℕ => (j:ℝ) * a j * z^j := by
    rw [← summable_nat_add_iff 1]
    refine (s1.mul_left z).congr fun j => by simp only [dco]; push_cast; ring
  have hs2 : Summable fun j : ℕ => (j:ℝ) * (j+1) * a (j+1) * z^j := by
    rw [← summable_nat_add_iff 1]
    refine (s2.mul_left z).congr fun j => by simp only [dco]; push_cast; ring
  have hs3 : Summable fun j : ℕ => (j:ℝ) * (j-1) * a j * z^j := by
    rw [← summable_nat_add_iff 2]
    refine (s2.mul_left (z^2)).congr fun j => by simp only [dco]; push_cast; ring
  have : z * (1 - z) * ps (dco (dco a)) z + (c - (α + 1/2) * z) * ps (dco a) z + α / 2 * ps a z
      = z * ps (dco (dco a)) z - z * (z * ps (dco (dco a)) z) + c * ps (dco a) z
        - (α+1/2) * (z * ps (dco a) z) + α/2 * ps a z := by ring
  rw [this, e1, e3, e2]
  simp only [ps]
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← hs2.tsum_sub hs3,
    ← (hs2.sub hs3).tsum_add (s1.mul_left c),
    ← ((hs2.sub hs3).add (s1.mul_left c)).tsum_sub (hs1.mul_left (α+1/2)),
    ← (((hs2.sub hs3).add (s1.mul_left c)).sub (hs1.mul_left (α+1/2))).tsum_add (s0.mul_left (α/2))]
  convert tsum_zero with j
  have h3 : (c + j) ≠ 0 := by positivity
  have h4 : ((j:ℝ)+1) ≠ 0 := by positivity
  have : a (j+1) = a j * ((α + j) * (j - 1/2) / ((c + j) * (j + 1))) := by rw [ha]; rfl
  simp only [dco]
  rw [this]
  field_simp
  ring

theorem hc_neg {α c : ℝ} (hα : 0 < α) (hc' : 0 < c) : ∀ j, hc α c (j+1) < 0 := by
  intro j
  induction j with
  | zero =>
    simp only [hc, Nat.cast_zero, add_zero, zero_sub, zero_add, one_mul, mul_one]
    apply div_neg_of_neg_of_pos _ hc'
    nlinarith
  | succ j ih =>
    rw [hc]
    refine mul_neg_of_neg_of_pos ih ?_
    push_cast
    have : (0:ℝ) < (j:ℝ) + 1 - 1/2 := by have : (0:ℝ) ≤ j := j.cast_nonneg
                                         linarith
    positivity

theorem ps_zero (a : ℕ → ℝ) : ps a 0 = a 0 := by
  unfold ps
  rw [tsum_eq_single 0]
  · simp
  · intro j hj; simp [hj]

theorem hc_deriv_neg {α c : ℝ} (hα : 0 < α) (hc' : 0 < c) {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1) :
    ps (dco (hc α c)) z < 0 := by
  have hz' : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have s := (hc_good hα hc').dc.summable hz'
  have hneg : ∀ j, dco (hc α c) j < 0 := fun j => by
    unfold dco; exact mul_neg_of_pos_of_neg (by positivity) (hc_neg hα hc' j)
  have := s.neg.tsum_pos (fun j => by
    have := mul_nonneg (neg_nonneg.2 (hneg j).le) (pow_nonneg hz0 j); linarith) 0
      (by have := hneg 0; simpa using this)
  rw [tsum_neg] at this
  unfold ps; linarith

theorem hc_upper {α c : ℝ} (hα : 0 < α) (hc' : 0 < c) {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1) (J : ℕ) :
    ps (hc α c) z ≤ ∑ j ∈ Finset.range (J+1), hc α c j * z^j := by
  have hz' : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have s := (hc_good hα hc').summable hz'
  have := (s.sum_add_tsum_nat_add (J+1))
  unfold ps
  rw [← this]
  have : ∑' i, hc α c (i + (J+1)) * z^(i+(J+1)) ≤ 0 := tsum_nonpos fun i =>
    mul_nonpos_of_nonpos_of_nonneg (hc_neg hα hc' (i+J)).le (pow_nonneg hz0 _)
  linarith

/-- geometric control of the tail, from index `4` -/
theorem hc_lower {α c : ℝ} (hα : 1 ≤ α) (hc' : 1/2 ≤ c) {z r : ℝ} (hz0 : 0 ≤ z) (hz : z < 1)
    (hr1 : r < 1) (hr : (α + 4) / 5 * z ≤ r) :
    (∑ j ∈ Finset.range 4, hc α c j * z^j) + hc α c 4 * z^4 / (1 - r) ≤ ps (hc α c) z := by
  have hα0 : 0 < α := by linarith
  have hc0 : 0 < c := by linarith
  have hz' : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have s := (hc_good hα0 hc0).summable hz'
  have hb : ∀ i : ℕ, hc α c 4 * z^4 * r^i ≤ hc α c (i+4) * z^(i+4) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have e : hc α c (i+1+4) * z^(i+1+4) = (hc α c (i+4) * z^(i+4)) *
          ((α + (i+4:ℕ)) * ((i+4:ℕ) - 1/2) / ((c + (i+4:ℕ)) * ((i+4:ℕ) + 1)) * z) := by
        rw [show i+1+4 = (i+4)+1 by ring, hc]; ring
      rw [e, pow_succ r i, ← mul_assoc]
      have hn : hc α c (i+4) * z^(i+4) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hc_neg hα0 hc0 (i+3)).le (pow_nonneg hz0 _)
      have hq : (α + (i+4:ℕ)) * ((i+4:ℕ) - 1/2) / ((c + (i+4:ℕ)) * ((i+4:ℕ) + 1)) * z ≤ r := by
        refine le_trans ?_ hr
        refine mul_le_mul_of_nonneg_right ?_ hz0
        have hi : (0:ℝ) ≤ i := i.cast_nonneg
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : ((i:ℝ)+4 - 1/2) ≤ c + (i+4) := by linarith
        have h2 : (α + (i+4)) * 5 ≤ (α+4) * (i+4+1) := by nlinarith
        have h3 : 0 ≤ (α + ((i:ℝ)+4)) * 5 := by positivity
        calc (α + ((i:ℝ)+4)) * ((i:ℝ)+4 - 1/2) * 5 = ((α + ((i:ℝ)+4)) * 5) * ((i:ℝ)+4 - 1/2) := by ring
          _ ≤ ((α + ((i:ℝ)+4)) * 5) * (c + (i+4)) := by gcongr
          _ ≤ ((α+4) * (i+4+1)) * (c + (i+4)) := by gcongr
          _ = _ := by ring
      have hq0 : 0 ≤ (α + (i+4:ℕ)) * ((i+4:ℕ) - 1/2) / ((c + (i+4:ℕ)) * ((i+4:ℕ) + 1)) * z := by
        have hi : (0:ℝ) ≤ i := i.cast_nonneg
        have : (0:ℝ) ≤ ((i+4:ℕ):ℝ) - 1/2 := by push_cast; linarith
        positivity
      calc hc α c 4 * z^4 * r^i * r ≤ hc α c (i+4) * z^(i+4) * r := by gcongr
        _ ≤ _ := mul_le_mul_of_nonpos_left hq hn
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left (hc α c 4 * z^4)
  have := hg.tsum_le_tsum hb ((summable_nat_add_iff 4).2 s)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv] at this
  have e := s.sum_add_tsum_nat_add 4
  unfold ps
  rw [← e]
  linarith

theorem line1 {F F1 : ℝ → ℝ} {r x H δ : ℝ} (hr : 0 < r) (hF : HasDerivAt F (F1 (H/r^2)) (H/r^2)) :
    HasDerivAt (fun s => √(r^2+(2*s*x+s^2)) * F ((H+δ*(2*s*x+s^2))/(r^2+(2*s*x+s^2))))
      ((x/r)*(F (H/r^2)+2*(δ-H/r^2)*F1 (H/r^2))) 0 := by
  have h0 : HasDerivAt (fun s : ℝ => 2*s*x+s^2) (2*x) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const x).add (hasDerivAt_pow 2 (0:ℝ))
    refine this.congr_deriv ?_
    simp
  have hN : HasDerivAt (fun s : ℝ => r^2+(2*s*x+s^2)) (2*x) 0 := h0.const_add _
  have hM : HasDerivAt (fun s : ℝ => H+δ*(2*s*x+s^2)) (δ*(2*x)) 0 := (h0.const_mul δ).const_add _
  have hs := hN.sqrt (by simp; positivity)
  have hz := hM.div hN (by simp; positivity)
  have hF' : HasDerivAt F (F1 (H/r^2)) ((H+δ*(2*0*x+0^2))/(r^2+(2*0*x+0^2))) := by simpa using hF
  have hc := HasDerivAt.comp (0:ℝ) hF' hz
  have := hs.mul hc
  refine this.congr_deriv ?_
  have e : √(r^2) = r := Real.sqrt_sq hr.le
  simp [e]
  field_simp

theorem line2 {F F1 F2 : ℝ → ℝ} {r x H δ : ℝ} (hr : 0 < r) (hF : HasDerivAt F (F1 (H/r^2)) (H/r^2))
    (hF1 : HasDerivAt F1 (F2 (H/r^2)) (H/r^2)) :
    HasDerivAt (fun s => ((x+s)/√(r^2+(2*s*x+s^2))) * (F ((H+δ*(2*s*x+s^2))/(r^2+(2*s*x+s^2)))
        + 2*(δ-(H+δ*(2*s*x+s^2))/(r^2+(2*s*x+s^2)))*F1 ((H+δ*(2*s*x+s^2))/(r^2+(2*s*x+s^2)))))
      ((1/r)*(F (H/r^2)+2*(δ-H/r^2)*F1 (H/r^2)) + x^2/r^3*(-F (H/r^2) - 4*(δ-H/r^2)*F1 (H/r^2)
        + 4*(δ-H/r^2)^2*F2 (H/r^2))) 0 := by
  have h0 : HasDerivAt (fun s : ℝ => 2*s*x+s^2) (2*x) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const x).add (hasDerivAt_pow 2 (0:ℝ))
    refine this.congr_deriv ?_
    simp
  have hN : HasDerivAt (fun s : ℝ => r^2+(2*s*x+s^2)) (2*x) 0 := h0.const_add _
  have hM : HasDerivAt (fun s : ℝ => H+δ*(2*s*x+s^2)) (δ*(2*x)) 0 := (h0.const_mul δ).const_add _
  have hs := hN.sqrt (by simp; positivity)
  have hz := hM.div hN (by simp; positivity)
  have hx : HasDerivAt (fun s : ℝ => x + s) 1 0 := (hasDerivAt_id (0:ℝ)).const_add x
  have hq := hx.div hs (by simp; positivity)
  have hF' : HasDerivAt F (F1 (H/r^2)) ((H+δ*(2*0*x+0^2))/(r^2+(2*0*x+0^2))) := by simpa using hF
  have hF1' : HasDerivAt F1 (F2 (H/r^2)) ((H+δ*(2*0*x+0^2))/(r^2+(2*0*x+0^2))) := by simpa using hF1
  have hc := HasDerivAt.comp (0:ℝ) hF' hz
  have hc1 := HasDerivAt.comp (0:ℝ) hF1' hz
  have := hq.mul (hc.add (((hz.const_sub δ).const_mul 2).mul hc1))
  refine this.congr_deriv ?_
  have e : √(r^2) = r := Real.sqrt_sq hr.le
  simp [e]
  field_simp
  ring

/-- indicator of the first `k` indices -/
def dl (k : ℕ) {n : ℕ} (i : Fin n) : ℝ := if i.val < k then 1 else 0

theorem headSq_eq {n k : ℕ} (x : EuclideanSpace ℝ (Fin n)) : headSq k x = ∑ i, dl k i * x i ^ 2 := by
  unfold headSq dl
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem headSq_line {n k : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (s : ℝ) :
    headSq k (y + s • EuclideanSpace.single i (1:ℝ)) = headSq k y + dl k i * (2*s*y i+s^2) := by
  rw [← sub_eq_iff_eq_add', headSq_eq, headSq_eq, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj; simp [hj]
  · simp

theorem normSq_line {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (s : ℝ) :
    ‖y + s • EuclideanSpace.single i (1:ℝ)‖^2 = ‖y‖^2 + (2*s*y i+s^2) := by
  rw [← sub_eq_iff_eq_add', EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj; simp [hj]
  · simp

theorem headSq_nonneg {n k : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ headSq k x :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

theorem headSq_cont {n k : ℕ} : ContDiff ℝ 2 (headSq (n := n) k) := by
  have : headSq (n := n) k = fun x => ∑ i, dl k i * x i ^ 2 := funext headSq_eq
  rw [this]
  fun_prop

/-- a smooth profile on `(-1,1)` solving the hypergeometric equation -/
structure Prof (k n : ℕ) (F F1 F2 : ℝ → ℝ) : Prop where
  h0 : ∀ z, |z| < 1 → HasDerivAt F (F1 z) z
  h1 : ∀ z, |z| < 1 → HasDerivAt F1 (F2 z) z
  h2 : ∀ z, |z| < 1 → ContinuousAt F2 z
  ode : ∀ z, |z| < 1 → z*(1-z)*F2 z + (k/2 - n/2*z)*F1 z + (n-1)/4*F z = 0

theorem Prof.cd {k n : ℕ} {F F1 F2 : ℝ → ℝ} (P : Prof k n F F1 F2) {z : ℝ} (hz : |z| < 1) :
    ContDiffAt ℝ 2 F z := by
  have ho : IsOpen {z : ℝ | |z| < 1} := isOpen_lt continuous_abs continuous_const
  have c1 : ContDiffOn ℝ 1 F1 {z : ℝ | |z| < 1} := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen ho]
    refine ⟨fun z hz => (P.h1 z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    intro z hz
    exact ((P.h2 z hz).continuousWithinAt).congr (fun y hy => (P.h1 y hy).deriv) (P.h1 z hz).deriv
  have c2 : ContDiffOn ℝ 2 F {z : ℝ | |z| < 1} := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen ho]
    refine ⟨fun z hz => (P.h0 z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact c1.congr fun y hy => (P.h0 y hy).deriv
  exact c2.contDiffAt (ho.mem_nhds hz)

/-- homogeneous extension -/
noncomputable def uF {n : ℕ} (k : ℕ) (F : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ * F (headSq k x / ‖x‖^2)

/-- candidate partial derivative -/
noncomputable def gF {n : ℕ} (k : ℕ) (F F1 : ℝ → ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (x i / ‖x‖) * (F (headSq k x / ‖x‖^2) + 2*(dl k i - headSq k x / ‖x‖^2) * F1 (headSq k x / ‖x‖^2))

theorem zabs {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (h : headSq k x < ‖x‖^2) :
    |headSq k x / ‖x‖^2| < 1 := by
  have : 0 < ‖x‖^2 := by positivity
  rw [abs_of_nonneg (div_nonneg (headSq_nonneg x) this.le), div_lt_one this]
  exact h

theorem uF_cd {n k : ℕ} {F F1 F2 : ℝ → ℝ} (P : Prof k n F F1 F2) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (h : headSq k x < ‖x‖^2) : ContDiffAt ℝ 2 (uF k F) x := by
  unfold uF
  refine (contDiffAt_norm ℝ hx).mul ?_
  refine ContDiffAt.comp x (P.cd (zabs hx h)) ?_
  exact headSq_cont.contDiffAt.div (contDiff_norm_sq ℝ).contDiffAt (by positivity)

theorem uF_line {n k : ℕ} {F F1 F2 : ℝ → ℝ} (P : Prof k n F F1 F2) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (h : headSq k x < ‖x‖^2) (i : Fin n) :
    fderiv ℝ (uF k F) x (EuclideanSpace.single i 1) = gF k F F1 i x := by
  have hd := ((uF_cd P hx h).differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single i (1:ℝ))
  have h1 := line1 (x := x i) (δ := dl k i) (norm_pos_iff.2 hx) (P.h0 _ (zabs hx h))
  refine HasDerivAt.unique (hd) ?_
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [uF]
  rw [headSq_line, normSq_line, ← normSq_line x i s, Real.sqrt_sq (norm_nonneg _)]

theorem gF_line {n k : ℕ} {F F1 F2 : ℝ → ℝ} (P : Prof k n F F1 F2) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (h : headSq k x < ‖x‖^2) (i : Fin n) :
    HasDerivAt (fun s : ℝ => gF k F F1 i (x + s • EuclideanSpace.single i (1:ℝ)))
     ((1/‖x‖)*(F (headSq k x/‖x‖^2)+2*(dl k i-headSq k x/‖x‖^2)*F1 (headSq k x/‖x‖^2))
      + (x i)^2/‖x‖^3*(-F (headSq k x/‖x‖^2) - 4*(dl k i-headSq k x/‖x‖^2)*F1 (headSq k x/‖x‖^2)
        + 4*(dl k i-headSq k x/‖x‖^2)^2*F2 (headSq k x/‖x‖^2))) 0 := by
  have h1 := line2 (F2 := F2) (x := x i) (δ := dl k i) (norm_pos_iff.2 hx) (P.h0 _ (zabs hx h)) (P.h1 _ (zabs hx h))
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [gF]
  rw [headSq_line, normSq_line, ← normSq_line x i s, Real.sqrt_sq (norm_nonneg _)]
  simp

theorem region_open {n k : ℕ} : IsOpen {x : EuclideanSpace ℝ (Fin n) | x ≠ 0 ∧ headSq k x < ‖x‖^2} :=
  isOpen_ne.inter (isOpen_lt headSq_cont.continuous (by fun_prop))

theorem sum_dl {n k : ℕ} (hk : k ≤ n) : ∑ i : Fin n, dl k i = k := by
  unfold dl
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
    simp [Fin.card_filter_val_lt, hk]
  rw [this]

theorem uF_lap {n k : ℕ} (hk : k ≤ n) {F F1 F2 : ℝ → ℝ} (P : Prof k n F F1 F2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (h : headSq k x < ‖x‖^2) :
    Laplacian.laplacian (uF (n := n) k F) x = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  have hev : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ headSq k y < ‖y‖^2 := region_open.mem_nhds ⟨hx, h⟩
  have hd1 : DifferentiableAt ℝ (fderiv ℝ (uF k F)) x :=
    ((uF_cd P hx h).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ i : Fin n, iteratedFDeriv ℝ 2 (uF k F) x
      ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i] =
     ((1/‖x‖)*(F (headSq k x/‖x‖^2)+2*(dl k i-headSq k x/‖x‖^2)*F1 (headSq k x/‖x‖^2))
      + (x i)^2/‖x‖^3*(-F (headSq k x/‖x‖^2) - 4*(dl k i-headSq k x/‖x‖^2)*F1 (headSq k x/‖x‖^2)
        + 4*(dl k i-headSq k x/‖x‖^2)^2*F2 (headSq k x/‖x‖^2))) := by
    intro i
    rw [iteratedFDeriv_two_apply]
    simp only [EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have l1 := hd1.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single i (1:ℝ))
    have l2 : HasDerivAt (fun s : ℝ => fderiv ℝ (uF k F) (x + s • EuclideanSpace.single i (1:ℝ))
        (EuclideanSpace.single i 1)) (fderiv ℝ (fderiv ℝ (uF k F)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)) 0 := by
      have := HasDerivAt.clm_apply l1 (hasDerivAt_const (0:ℝ) (EuclideanSpace.single i (1:ℝ)))
      simpa using this
    refine l2.unique ((gF_line P hx h i).congr_of_eventuallyEq ?_)
    have hc : Tendsto (fun s : ℝ => x + s • EuclideanSpace.single i (1:ℝ)) (𝓝 0) (𝓝 x) := by
      have : Continuous (fun s : ℝ => x + s • EuclideanSpace.single i (1:ℝ)) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually hev] with s hs
    exact uF_line P hs.1 hs.2 i
  simp only [key]
  set z := headSq k x/‖x‖^2 with hz
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have s1 : ∑ i, dl k i * x i ^ 2 = z * ‖x‖^2 := by
    rw [← headSq_eq, hz, div_mul_cancel₀]; positivity
  have s2 : ∑ i, x i ^ 2 = ‖x‖^2 := (EuclideanSpace.real_norm_sq_eq x).symm
  have hdd : ∀ i : Fin n, dl k i ^ 2 = dl k i := fun i => by unfold dl; split_ifs <;> simp
  have e : ∀ i : Fin n, ((1/‖x‖)*(F z+2*(dl k i-z)*F1 z)
      + (x i)^2/‖x‖^3*(-F z - 4*(dl k i-z)*F1 z + 4*(dl k i-z)^2*F2 z)) =
      (1/‖x‖*(F z - 2*z*F1 z)) + dl k i * (2*F1 z/‖x‖) + (x i)^2 * ((-F z+4*z*F1 z+4*z^2*F2 z)/‖x‖^3)
       + (dl k i * (x i)^2) * ((-4*F1 z + 4*(1-2*z)*F2 z)/‖x‖^3) := by
    intro i
    have := hdd i
    have e2 : (dl k i - z)^2 = dl k i * (1-2*z) + z^2 := by rw [sub_sq, this]; ring
    rw [e2]; field_simp; ring
  simp only [e]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, s1, s2, sum_dl hk]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have o := P.ode z (zabs hx h)
  refine Eq.trans ?_ (show (4/‖x‖) * (z*(1-z)*F2 z + (k/2 - n/2*z)*F1 z + (n-1)/4*F z) = 0 by
    rw [o, mul_zero])
  field_simp; ring

theorem uF_grad {n k : ℕ} {F F1 F2 : ℝ → ℝ} (P : Prof k n F F1 F2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (h : headSq k x < ‖x‖^2) :
    ‖gradient (uF k F) x‖^2 = F (headSq k x/‖x‖^2)^2
      + 4*(headSq k x/‖x‖^2)*(1-headSq k x/‖x‖^2)*F1 (headSq k x/‖x‖^2)^2 := by
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_norm_inner_left (gradient (uF k F) x)]
  have : ∀ i, ‖inner ℝ (gradient (uF k F) x) (EuclideanSpace.basisFun (Fin n) ℝ i)‖^2 = (gF k F F1 i x)^2 := by
    intro i
    rw [Real.norm_eq_abs, sq_abs]
    simp only [EuclideanSpace.basisFun_apply, gradient, InnerProductSpace.toDual_symm_apply]
    rw [uF_line P hx h]
  simp only [this, gF]
  set z := headSq k x/‖x‖^2 with hz
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have s1 : ∑ i, dl k i * x i ^ 2 = z * ‖x‖^2 := by
    rw [← headSq_eq, hz, div_mul_cancel₀]; positivity
  have s2 : ∑ i, x i ^ 2 = ‖x‖^2 := (EuclideanSpace.real_norm_sq_eq x).symm
  have hdd : ∀ i : Fin n, dl k i ^ 2 = dl k i := fun i => by unfold dl; split_ifs <;> simp
  have e : ∀ i : Fin n, ((x i / ‖x‖) * (F z + 2*(dl k i - z) * F1 z))^2 =
      (x i)^2 * ((F z - 2*z*F1 z)^2/‖x‖^2)
       + (dl k i * (x i)^2) * ((4*F1 z * (F z - 2*z*F1 z) + 4*F1 z^2)/‖x‖^2) := by
    intro i
    have := hdd i
    have e2 : (F z + 2*(dl k i - z) * F1 z)^2 = (F z - 2*z*F1 z)^2 + 4*F1 z*(F z - 2*z*F1 z)*dl k i
      + 4 * F1 z^2 * dl k i ^2 := by ring
    rw [mul_pow, e2, this]; field_simp; ring
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, s1, s2]
  field_simp; ring

theorem headSq_smul {n k : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    headSq k (r • x) = r^2 * headSq k x := by
  rw [headSq_eq, headSq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

theorem headSq_le {n k : ℕ} (x : EuclideanSpace ℝ (Fin n)) : headSq k x ≤ ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold headSq
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; positivity]

/-- the cone with profile `F`, cut off at its zero `z0` -/
noncomputable def cone {n : ℕ} (k : ℕ) (C z0 : ℝ) (F : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  C * (‖x‖ * F (min (headSq k x / ‖x‖^2) z0))

/-- first zero data -/
structure FZero (F F1 : ℝ → ℝ) (z0 : ℝ) : Prop where
  pos : 0 < z0
  lt : z0 < 1
  zero : F z0 = 0
  dneg : F1 z0 < 0
  fpos : ∀ z, 0 ≤ z → z < z0 → 0 < F z

section
variable {n k : ℕ} {F F1 F2 : ℝ → ℝ} {z0 C : ℝ}

theorem cone_pos_iff (Z : FZero F F1 z0) (hC : 0 < C) (x : EuclideanSpace ℝ (Fin n)) :
    0 < cone k C z0 F x ↔ headSq k x < z0 * ‖x‖^2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : headSq k (0 : EuclideanSpace ℝ (Fin n)) = 0 := by rw [headSq_eq]; simp
    simp [cone, this]
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hr2 : 0 < ‖x‖^2 := by positivity
  rw [← div_lt_iff₀ hr2]
  have h0 : 0 ≤ headSq k x / ‖x‖^2 := div_nonneg (headSq_nonneg x) hr2.le
  constructor
  · intro h
    by_contra hh
    rw [cone, min_eq_right (not_lt.1 hh), Z.zero] at h
    simp at h
  · intro h
    rw [cone, min_eq_left h.le]
    have := Z.fpos _ h0 h
    positivity

theorem cone_nonneg (Z : FZero F F1 z0) (hC : 0 < C) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cone k C z0 F x := by
  have h0 : 0 ≤ headSq k x / ‖x‖^2 := div_nonneg (headSq_nonneg x) (by positivity)
  have : 0 ≤ F (min (headSq k x / ‖x‖^2) z0) := by
    rcases lt_or_ge (headSq k x / ‖x‖^2) z0 with h | h
    · rw [min_eq_left h.le]; exact (Z.fpos _ h0 h).le
    · rw [min_eq_right h, Z.zero]
  unfold cone; positivity

theorem cone_cont (P : Prof k n F F1 F2) (Z : FZero F F1 z0) :
    Continuous (cone (n := n) k C z0 F) := by
  have hz : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ min (headSq k x / ‖x‖^2) z0 ∧
      min (headSq k x / ‖x‖^2) z0 ≤ z0 := fun x =>
    ⟨le_min (div_nonneg (headSq_nonneg x) (by positivity)) Z.pos.le, min_le_right _ _⟩
  have hFc : ContinuousOn F (Set.Icc 0 z0) := fun z hz => by
    have : |z| < 1 := by rw [abs_of_nonneg hz.1]; exact lt_of_le_of_lt hz.2 Z.lt
    exact (P.h0 z this).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : cone (n := n) k C z0 F 0 = 0 := by simp [cone]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun x => |C| * (‖x‖ * B)) (fun x => ?_) ?_
    · simp only [cone, norm_mul, Real.norm_eq_abs, abs_norm]
      have := hB _ (hz x)
      rw [Real.norm_eq_abs] at this
      gcongr
    · have : Continuous fun x : EuclideanSpace ℝ (Fin n) => |C| * (‖x‖ * B) := by fun_prop
      simpa using this.tendsto 0
  · unfold cone
    refine continuousAt_const.mul (continuous_norm.continuousAt.mul ?_)
    have h1 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) => min (headSq k x / ‖x‖^2) z0) x := by
      refine Filter.Tendsto.min (f := fun x : EuclideanSpace ℝ (Fin n) => headSq k x / ‖x‖^2) ?_ tendsto_const_nhds
      exact headSq_cont.continuous.continuousAt.div (by fun_prop) (by positivity : ‖x‖^2 ≠ 0)
    have h2 : |min (headSq k x / ‖x‖^2) z0| < 1 := by
      rw [abs_of_nonneg (hz x).1]; exact lt_of_le_of_lt (hz x).2 Z.lt
    exact ContinuousAt.comp (f := fun x : EuclideanSpace ℝ (Fin n) => min (headSq k x / ‖x‖^2) z0)
      (g := F) (P.h0 _ h2).continuousAt h1

theorem cone_eventually (Z : FZero F F1 z0) {x : EuclideanSpace ℝ (Fin n)} (hx : headSq k x < z0 * ‖x‖^2) :
    cone k C z0 F =ᶠ[𝓝 x] C • uF k F := by
  have : IsOpen {x : EuclideanSpace ℝ (Fin n) | headSq k x < z0 * ‖x‖^2} :=
    isOpen_lt headSq_cont.continuous (by fun_prop)
  filter_upwards [this.mem_nhds hx] with y hy
  have hy' : headSq k y < z0 * ‖y‖^2 := hy
  have hr2 : 0 < ‖y‖^2 := by
    by_contra h
    have h1 : ‖y‖^2 = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [h1, mul_zero] at hy'
    exact absurd hy' (not_lt.2 (headSq_nonneg y))
  simp only [cone, uF, Pi.smul_apply, smul_eq_mul]
  rw [min_eq_left ((div_le_iff₀ hr2).2 hy'.le)]

theorem cne {x : EuclideanSpace ℝ (Fin n)} (hx : headSq k x < z0 * ‖x‖^2) : x ≠ 0 := by
  rintro rfl
  have := headSq_nonneg (k := k) (0 : EuclideanSpace ℝ (Fin n))
  simp at hx; linarith

theorem lt_of_lt (Z : FZero F F1 z0) {x : EuclideanSpace ℝ (Fin n)} (hx : headSq k x < z0 * ‖x‖^2) :
    headSq k x < ‖x‖^2 := by
  refine lt_of_lt_of_le hx ?_
  have : 0 ≤ ‖x‖^2 := by positivity
  nlinarith [Z.lt]

theorem cone_solution (hk : k ≤ n) (hkn : k < n) (P : Prof k n F F1 F2) (Z : FZero F F1 z0)
    (hC : C = 1 / √(4*z0*(1-z0)*F1 z0^2)) : IsOnePhaseCone (cone (n := n) k C z0 F) := by
  have hq : 0 < 4*z0*(1-z0)*F1 z0^2 := by
    have := Z.pos; have := Z.lt; have h3 := Z.dneg
    have h4 : 0 < F1 z0^2 := by nlinarith
    have : 0 < 1 - z0 := by linarith
    positivity
  have hC0 : 0 < C := by rw [hC]; positivity
  have hset : {x : EuclideanSpace ℝ (Fin n) | 0 < cone k C z0 F x} = {x | headSq k x < z0 * ‖x‖^2} := by
    ext x; exact cone_pos_iff Z hC0 x
  refine ⟨cone_cont P Z, cone_nonneg Z hC0, ?_, ?_, ?_, ?_⟩
  · refine ⟨EuclideanSpace.single ⟨k, hkn⟩ 1, ?_⟩
    rw [cone_pos_iff Z hC0]
    have : headSq k (EuclideanSpace.single (⟨k, hkn⟩ : Fin n) (1:ℝ)) = 0 := by
      unfold headSq
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · have : i ≠ ⟨k, hkn⟩ := by rintro rfl; simp at h
        simp [this]
      · rfl
    rw [this]; simp [Z.pos]
  · intro r hr x
    rcases hr.eq_or_lt with rfl | hr
    · simp [cone]
    · unfold cone
      rw [headSq_smul, norm_smul, Real.norm_of_nonneg hr.le, mul_pow,
        mul_div_mul_left _ _ (by positivity : r^2 ≠ 0)]
      ring
  · intro x hx
    rw [hset] at hx
    have hx' : headSq k x < z0 * ‖x‖^2 := hx
    rw [InnerProductSpace.harmonicAt_congr_nhds (cone_eventually Z hx')]
    refine InnerProductSpace.HarmonicAt.const_smul ?_
    refine ⟨uF_cd P (cne hx') (lt_of_lt Z hx'), ?_⟩
    filter_upwards [region_open.mem_nhds (⟨cne hx', lt_of_lt Z hx'⟩ :
      x ≠ 0 ∧ headSq k x < ‖x‖^2)] with y hy
    exact uF_lap hk P hy.1 hy.2
  · intro x hxf hx0
    rw [hset] at hxf ⊢
    have hr2 : 0 < ‖x‖^2 := by positivity
    have hop : IsOpen {x : EuclideanSpace ℝ (Fin n) | headSq k x < z0 * ‖x‖^2} :=
      isOpen_lt headSq_cont.continuous (by fun_prop)
    have hz : headSq k x / ‖x‖^2 = z0 := by
      have := frontier_lt_subset_eq (headSq_cont (n := n) (k := k)).continuous
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) => z0 * ‖x‖^2) hxf
      have h2 : headSq k x = z0 * ‖x‖^2 := this
      rw [h2, mul_div_assoc, div_self hr2.ne', mul_one]
    have hz1 : |headSq k x / ‖x‖^2| < 1 := by rw [hz, abs_of_pos Z.pos]; exact Z.lt
    have hzc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => headSq k y / ‖y‖^2) x :=
      headSq_cont.continuous.continuousAt.div (by fun_prop) hr2.ne'
    have c0 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => F (headSq k y / ‖y‖^2)) x :=
      ContinuousAt.comp (f := fun y : EuclideanSpace ℝ (Fin n) => headSq k y / ‖y‖^2) (g := F)
        (P.h0 _ hz1).continuousAt hzc
    have c1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => F1 (headSq k y / ‖y‖^2)) x :=
      ContinuousAt.comp (f := fun y : EuclideanSpace ℝ (Fin n) => headSq k y / ‖y‖^2) (g := F1)
        (P.h1 _ hz1).continuousAt hzc
    have hlim : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => C * √(F (headSq k y/‖y‖^2)^2
      + 4*(headSq k y/‖y‖^2)*(1-headSq k y/‖y‖^2)*F1 (headSq k y/‖y‖^2)^2)) x :=
      continuousAt_const.mul (((c0.pow 2).add (((continuousAt_const.mul hzc).mul
        (continuousAt_const.sub hzc)).mul (c1.pow 2))).sqrt)
    have hval : C * √(F (headSq k x/‖x‖^2)^2
      + 4*(headSq k x/‖x‖^2)*(1-headSq k x/‖x‖^2)*F1 (headSq k x/‖x‖^2)^2) = 1 := by
      rw [hz, Z.zero, hC]
      have : √(0^2 + 4*z0*(1-z0)*F1 z0^2) = √(4*z0*(1-z0)*F1 z0^2) := by congr 1; ring
      rw [this, one_div, inv_mul_cancel₀ (Real.sqrt_pos.2 hq).ne']
    have hT := hlim.tendsto
    rw [hval] at hT
    refine (hT.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : headSq k y < z0 * ‖y‖^2 := hy
    have hg : gradient (cone (n := n) k C z0 F) y = C • gradient (uF k F) y := by
      have hd : DifferentiableAt ℝ (uF k F) y :=
        (uF_cd P (cne hy') (lt_of_lt Z hy')).differentiableAt (by norm_num)
      unfold gradient
      rw [(cone_eventually (C := C) Z hy').fderiv_eq, fderiv_const_smul hd]
      simp
    rw [hg, norm_smul, Real.norm_of_nonneg hC0.le, ← uF_grad P (cne hy') (lt_of_lt Z hy'),
      Real.sqrt_sq (norm_nonneg _)]

theorem cone_inv : IsBiorthogonallyInvariant k (cone (n := n) k C z0 F) := by
  intro g hg x
  simp only [cone, hg x, g.norm_map]

theorem cone_not_flat : ¬ IsFlat (cone (n := n) k C z0 F) := by
  rintro ⟨a, ha, h⟩
  have h1 := h a
  have h2 := h (-a)
  have e : cone (n := n) k C z0 F (-a) = cone k C z0 F a := by
    have := headSq_smul (k := k) (-1) a
    simp only [neg_smul, one_smul] at this
    unfold cone
    rw [this, norm_neg]; norm_num
  rw [e, h1] at h2
  rw [inner_neg_right, real_inner_self_eq_norm_sq, ha] at h2
  norm_num at h2

end

/-- sum of squares -/
def qsum {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ := ∑ i, p i ^ 2

theorem qsum_nonneg' {ι : Type} [Fintype ι] (p : ι → ℝ) : 0 ≤ qsum p :=
  Finset.sum_nonneg fun i _ => by positivity

theorem qsum_meas {ι : Type} [Fintype ι] : Measurable (qsum (ι := ι)) := by
  unfold qsum; fun_prop

/-- volume of the unit ball in function space -/
noncomputable def bv (ι : Type) [Fintype ι] : ENNReal := volume {p : ι → ℝ | qsum p < 1}

theorem vol_sq_eq {ι : Type} [Fintype ι] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {p : ι → ℝ | qsum p < ρ} = volume (Metric.ball (0 : EuclideanSpace ℝ ι) (√ρ)) := by
  rw [← (PiLp.volume_preserving_ofLp ι).measure_preimage
    (measurableSet_lt qsum_meas measurable_const).nullMeasurableSet]
  congr 1
  ext x
  have : qsum x.ofLp = ‖x‖^2 := (EuclideanSpace.real_norm_sq_eq x).symm
  simp only [Set.mem_preimage, Set.mem_setOf_eq, this, Metric.mem_ball, dist_zero_right]
  rw [Real.lt_sqrt (norm_nonneg _)]

theorem vol_sq_eq' {ι : Type} [Fintype ι] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {p : ι → ℝ | qsum p ≤ ρ} = volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) (√ρ)) := by
  rw [← (PiLp.volume_preserving_ofLp ι).measure_preimage
    (measurableSet_le qsum_meas measurable_const).nullMeasurableSet]
  congr 1
  ext x
  have : qsum x.ofLp = ‖x‖^2 := (EuclideanSpace.real_norm_sq_eq x).symm
  simp only [Set.mem_preimage, Set.mem_setOf_eq, this, Metric.mem_closedBall, dist_zero_right]
  rw [Real.le_sqrt (norm_nonneg _) hρ]

theorem bv_eq (ι : Type) [Fintype ι] : bv ι = volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1) := by
  unfold bv; rw [vol_sq_eq zero_le_one, Real.sqrt_one]

theorem bv_ne_top (ι : Type) [Fintype ι] : bv ι ≠ ⊤ := by
  rw [bv_eq]; exact measure_ball_lt_top.ne

theorem bv_ne_zero (ι : Type) [Fintype ι] : bv ι ≠ 0 := by
  rw [bv_eq]; exact (Metric.measure_ball_pos _ _ one_pos).ne'

theorem vol_lt {ι : Type} [Fintype ι] [Nonempty ι] (ρ : ℝ) :
    volume {p : ι → ℝ | qsum p < ρ} = ENNReal.ofReal (√ρ ^ Fintype.card ι) * bv ι := by
  rcases le_or_gt 0 ρ with h | h
  · rw [vol_sq_eq h, bv_eq, Measure.addHaar_ball _ _ (Real.sqrt_nonneg _), finrank_euclideanSpace]
  · have : {p : ι → ℝ | qsum p < ρ} = ∅ := by
      ext p; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact h.le.trans (qsum_nonneg' p)
    rw [this, Real.sqrt_eq_zero_of_nonpos h.le, zero_pow Fintype.card_ne_zero]; simp

theorem vol_le {ι : Type} [Fintype ι] [Nonempty ι] {ρ : ℝ} (h : 0 ≤ ρ) :
    volume {p : ι → ℝ | qsum p ≤ ρ} = ENNReal.ofReal (√ρ ^ Fintype.card ι) * bv ι := by
  rw [vol_sq_eq' h, bv_eq, Measure.addHaar_closedBall _ _ (Real.sqrt_nonneg _), finrank_euclideanSpace]

/-- splitting of coordinates -/
def spl (k m : ℕ) (x : EuclideanSpace ℝ (Fin (k+m))) : (Fin k → ℝ) × (Fin m → ℝ) :=
  (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd k j))

theorem spl_mp (k m : ℕ) : MeasurePreserving (spl k m) volume (volume.prod volume) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (k+m))
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : Fin k ⊕ Fin m => ℝ) finSumFinEquiv.symm
  have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => ℝ)
  have h := h3.comp (h2.comp h1)
  have e : spl k m = (⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => ℝ)) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin m => ℝ) finSumFinEquiv.symm) ∘ WithLp.ofLp) := by
    funext x
    refine Prod.ext ?_ ?_
    · funext i
      have := Equiv.piCongrLeft_apply_apply (fun _ : Fin k ⊕ Fin m => ℝ) finSumFinEquiv.symm x.ofLp (Fin.castAdd m i)
      simp only [finSumFinEquiv_symm_apply_castAdd] at this
      exact this.symm
    · funext i
      have := Equiv.piCongrLeft_apply_apply (fun _ : Fin k ⊕ Fin m => ℝ) finSumFinEquiv.symm x.ofLp (Fin.natAdd k i)
      simp only [finSumFinEquiv_symm_apply_natAdd] at this
      exact this.symm
  rw [e]; exact h

theorem headSq_spl (k m : ℕ) (x : EuclideanSpace ℝ (Fin (k+m))) : headSq k x = qsum (spl k m x).1 := by
  unfold headSq qsum spl
  rw [Fin.sum_univ_add]
  simp

theorem normSq_spl (k m : ℕ) (x : EuclideanSpace ℝ (Fin (k+m))) :
    ‖x‖^2 = qsum (spl k m x).1 + qsum (spl k m x).2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]; rfl

theorem ball_vol (k m : ℕ) : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k+m))) 1) =
    (volume.prod volume) {pq : (Fin k → ℝ) × (Fin m → ℝ) | qsum pq.1 + qsum pq.2 < 1} := by
  rw [← (spl_mp k m).measure_preimage (measurableSet_lt (by
    exact (qsum_meas.comp measurable_fst).add (qsum_meas.comp measurable_snd)) measurable_const).nullMeasurableSet]
  congr 1
  ext x
  simp only [Metric.mem_ball, dist_zero_right, Set.mem_preimage, Set.mem_setOf_eq, ← normSq_spl]
  rw [sq_lt_one_iff₀ (norm_nonneg _)]

theorem comp_vol (k m : ℕ) (z : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin (k+m)) | z * ‖x‖^2 ≤ headSq k x ∧ ‖x‖^2 < 1} =
    (volume.prod volume) {pq : (Fin k → ℝ) × (Fin m → ℝ) |
      z * (qsum pq.1 + qsum pq.2) ≤ qsum pq.1 ∧ qsum pq.1 + qsum pq.2 < 1} := by
  have m1 : Measurable fun pq : (Fin k → ℝ) × (Fin m → ℝ) => qsum pq.1 := qsum_meas.comp measurable_fst
  have m2 : Measurable fun pq : (Fin k → ℝ) × (Fin m → ℝ) => qsum pq.2 := qsum_meas.comp measurable_snd
  have hS : MeasurableSet {pq : (Fin k → ℝ) × (Fin m → ℝ) |
      z * (qsum pq.1 + qsum pq.2) ≤ qsum pq.1 ∧ qsum pq.1 + qsum pq.2 < 1} :=
    (measurableSet_le ((m1.add m2).const_mul z) m1).inter (measurableSet_lt (m1.add m2) measurable_const)
  rw [← (spl_mp k m).measure_preimage hS.nullMeasurableSet]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_setOf_eq, ← normSq_spl]
  rw [headSq_spl]

theorem comp_two (m : ℕ) (hm : 0 < m) {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    volume {x : EuclideanSpace ℝ (Fin (2+m)) | z * ‖x‖^2 ≤ headSq 2 x ∧ ‖x‖^2 < 1} =
      ENNReal.ofReal (√(1-z) ^ m) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (2+m))) 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hz : 0 < 1 - z := by linarith
  have m1 : Measurable fun pq : (Fin 2 → ℝ) × (Fin m → ℝ) => qsum pq.1 := qsum_meas.comp measurable_fst
  have m2 : Measurable fun pq : (Fin 2 → ℝ) × (Fin m → ℝ) => qsum pq.2 := qsum_meas.comp measurable_snd
  rw [comp_vol, ball_vol]
  have hS : MeasurableSet {pq : (Fin 2 → ℝ) × (Fin m → ℝ) |
      z * (qsum pq.1 + qsum pq.2) ≤ qsum pq.1 ∧ qsum pq.1 + qsum pq.2 < 1} :=
    (measurableSet_le ((m1.add m2).const_mul z) m1).inter (measurableSet_lt (m1.add m2) measurable_const)
  have hT : MeasurableSet {pq : (Fin 2 → ℝ) × (Fin m → ℝ) | qsum pq.1 < 1 - qsum pq.2 / (1-z)} :=
    measurableSet_lt m1 (measurable_const.sub (m2.div_const _))
  have hB : MeasurableSet {pq : (Fin 2 → ℝ) × (Fin m → ℝ) | qsum pq.1 + qsum pq.2 < 1} :=
    measurableSet_lt (m1.add m2) measurable_const
  have step1 : (volume.prod volume) {pq : (Fin 2 → ℝ) × (Fin m → ℝ) |
      z * (qsum pq.1 + qsum pq.2) ≤ qsum pq.1 ∧ qsum pq.1 + qsum pq.2 < 1} =
      (volume.prod volume) {pq : (Fin 2 → ℝ) × (Fin m → ℝ) | qsum pq.1 < 1 - qsum pq.2 / (1-z)} := by
    rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hT]
    refine lintegral_congr fun q => ?_
    have hQ := qsum_nonneg' q
    have e1 : ((fun p => (p, q)) ⁻¹' {pq : (Fin 2 → ℝ) × (Fin m → ℝ) |
      z * (qsum pq.1 + qsum pq.2) ≤ qsum pq.1 ∧ qsum pq.1 + qsum pq.2 < 1}) =
       {p | qsum p < 1 - qsum q} \ {p | qsum p < z/(1-z) * qsum q} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_diff, not_lt]
      have : z/(1-z) * qsum q ≤ qsum p ↔ z * (qsum p + qsum q) ≤ qsum p := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hz]
        constructor <;> intro h <;> nlinarith
      rw [this]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by linarith, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, by linarith⟩
    have e2 : ((fun p => (p, q)) ⁻¹' {pq : (Fin 2 → ℝ) × (Fin m → ℝ) | qsum pq.1 < 1 - qsum pq.2 / (1-z)})
       = {p | qsum p < 1 - qsum q / (1-z)} := rfl
    rw [e1, e2]
    have key : 1 - qsum q / (1-z) = (1 - qsum q) - z/(1-z) * qsum q := by field_simp; ring
    have hk0 : 0 ≤ z/(1-z) * qsum q := by positivity
    rcases le_or_gt (z/(1-z) * qsum q) (1 - qsum q) with h | h
    · have hsub : {p : Fin 2 → ℝ | qsum p < z/(1-z) * qsum q} ⊆ {p | qsum p < 1 - qsum q} :=
        fun p hp => lt_of_lt_of_le hp h
      rw [measure_diff hsub
        (measurableSet_lt qsum_meas measurable_const).nullMeasurableSet
        (by rw [vol_lt]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (bv_ne_top _)),
        vol_lt, vol_lt, vol_lt, ← ENNReal.sub_mul (fun _ _ => bv_ne_top _),
        ← ENNReal.ofReal_sub _ (by positivity)]
      simp only [Fintype.card_fin]
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hk0, Real.sq_sqrt (by rw [key]; linarith), key]
    · have a1 : {p : Fin 2 → ℝ | qsum p < 1 - qsum q} \ {p | qsum p < z/(1-z) * qsum q} = ∅ := by
        rw [Set.diff_eq_empty]; exact fun p (hp : qsum p < _) => hp.trans h
      have a2 : {p : Fin 2 → ℝ | qsum p < 1 - qsum q / (1-z)} = ∅ := by
        ext p; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have := qsum_nonneg' p; rw [key]; linarith
      rw [a1, a2]
  rw [step1, Measure.prod_apply hT, Measure.prod_apply hB, ← lintegral_const_mul]
  swap
  · exact measurable_measure_prodMk_left hB
  refine lintegral_congr fun p => ?_
  have e1 : (Prod.mk p ⁻¹' {pq : (Fin 2 → ℝ) × (Fin m → ℝ) | qsum pq.1 < 1 - qsum pq.2 / (1-z)}) =
      {q | qsum q < (1-z) * (1 - qsum p)} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have : qsum q / (1-z) < 1 - qsum p ↔ qsum q < (1-z) * (1 - qsum p) := by rw [div_lt_iff₀' hz]
    rw [← this]; constructor <;> intro h <;> linarith
  have e2 : (Prod.mk p ⁻¹' {pq : (Fin 2 → ℝ) × (Fin m → ℝ) | qsum pq.1 + qsum pq.2 < 1}) =
      {q | qsum q < 1 - qsum p} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [e1, e2, vol_lt, vol_lt, Real.sqrt_mul hz.le, mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc,
    Fintype.card_fin]

/-- the weight -/
noncomputable def wt (M : ℕ) (s : ℝ) : ℝ := √(1-s^2)^M

theorem wt_cont (M : ℕ) : Continuous (wt M) := by unfold wt; fun_prop
theorem wt_nonneg (M : ℕ) (s : ℝ) : 0 ≤ wt M s := by unfold wt; positivity

theorem lint_even {G : ℝ → ℝ} (hG : Continuous G) (h0 : ∀ s, 0 ≤ G s) (h1 : ∀ s, 1 ≤ s → G s = 0) :
    ∫⁻ s : ℝ, ENNReal.ofReal (G |s|) = ENNReal.ofReal (2 * ∫ s in (0:ℝ)..1, G s) := by
  have hc : Continuous fun s : ℝ => G |s| := by fun_prop
  have hs : HasCompactSupport fun s : ℝ => G |s| := by
    refine HasCompactSupport.intro (K := Set.Icc (-1) 1) isCompact_Icc fun s hs => h1 _ ?_
    by_contra h
    exact hs (abs_le.1 (not_le.1 h).le)
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs)
    (Eventually.of_forall fun s => h0 _), integral_comp_abs (f := G)]
  congr 2
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self ?_)
  intro s hs
  refine h1 _ ?_
  have a : 0 < s := hs.1
  by_contra h
  exact hs.2 ⟨a, (not_le.1 h).le⟩

theorem lint_fin1 {H : ℝ → ENNReal} : ∫⁻ p : Fin 1 → ℝ, H (p 0) = ∫⁻ s, H s := by
  have := (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding H
  rw [← this]; rfl

theorem ball_one (M : ℕ) (hM : 0 < M) : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (1+M))) 1) =
    ENNReal.ofReal (2 * ∫ s in (0:ℝ)..1, wt M s) * bv (Fin M) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have m1 : Measurable fun pq : (Fin 1 → ℝ) × (Fin M → ℝ) => qsum pq.1 := qsum_meas.comp measurable_fst
  have m2 : Measurable fun pq : (Fin 1 → ℝ) × (Fin M → ℝ) => qsum pq.2 := qsum_meas.comp measurable_snd
  have hB : MeasurableSet {pq : (Fin 1 → ℝ) × (Fin M → ℝ) | qsum pq.1 + qsum pq.2 < 1} :=
    measurableSet_lt (m1.add m2) measurable_const
  rw [ball_vol, Measure.prod_apply hB, ← lint_even (wt_cont M) (wt_nonneg M),
    ← lintegral_mul_const' _ _ (bv_ne_top _), ← lint_fin1]
  · refine lintegral_congr fun p => ?_
    have e2 : (Prod.mk p ⁻¹' {pq : (Fin 1 → ℝ) × (Fin M → ℝ) | qsum pq.1 + qsum pq.2 < 1}) =
        {q | qsum q < 1 - p 0 ^2} := by
      ext q
      have : qsum p = p 0 ^ 2 := by simp [qsum]
      simp only [Set.mem_preimage, Set.mem_setOf_eq, this]
      constructor <;> intro h <;> linarith
    rw [e2, vol_lt, Fintype.card_fin, wt, sq_abs]
  · intro s hs
    unfold wt
    rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), zero_pow hM.ne']

theorem comp_one (M : ℕ) (hM : 0 < M) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    volume {x : EuclideanSpace ℝ (Fin (1+M)) | t^2 * ‖x‖^2 ≤ headSq 1 x ∧ ‖x‖^2 < 1} ≤
      ENNReal.ofReal (2 * (t * wt M t / (M+1) + ∫ s in t..1, wt M s)) * bv (Fin M) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have m1 : Measurable fun pq : (Fin 1 → ℝ) × (Fin M → ℝ) => qsum pq.1 := qsum_meas.comp measurable_fst
  have m2 : Measurable fun pq : (Fin 1 → ℝ) × (Fin M → ℝ) => qsum pq.2 := qsum_meas.comp measurable_snd
  have hS : MeasurableSet {pq : (Fin 1 → ℝ) × (Fin M → ℝ) |
      t^2 * (qsum pq.1 + qsum pq.2) ≤ qsum pq.1 ∧ qsum pq.1 + qsum pq.2 < 1} :=
    (measurableSet_le ((m1.add m2).const_mul _) m1).inter (measurableSet_lt (m1.add m2) measurable_const)
  set c : ℝ := √(1-t^2) / t with hc
  have hc0 : 0 ≤ c := by positivity
  have ht2 : 0 < 1 - t^2 := by nlinarith
  have hc2 : c^2 = (1-t^2)/t^2 := by rw [hc, div_pow, Real.sq_sqrt ht2.le]
  set G : ℝ → ℝ := fun s => (min (c * |s|) (√(1-s^2)))^M with hG
  have hGc : Continuous G := by rw [hG]; fun_prop
  have hG0 : ∀ s, 0 ≤ G s := fun s => by rw [hG]; positivity
  have hG1 : ∀ s, 1 ≤ s → G s = 0 := fun s hs => by
    rw [hG]
    simp only
    rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), min_eq_right (by positivity), zero_pow hM.ne']
  have hle : (∫ s in (0:ℝ)..1, G s) ≤ t * wt M t / (M+1) + ∫ s in t..1, wt M s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable 0 t) (hGc.intervalIntegrable t 1)]
    refine add_le_add ?_ ?_
    · have : t * wt M t / (M+1) = ∫ s in (0:ℝ)..t, (c*s)^M := by
        simp only [mul_pow]
        rw [intervalIntegral.integral_const_mul, integral_pow, hc, wt]
        have : t^M ≠ 0 := by positivity
        rw [div_pow]; field_simp; ring
      rw [this]
      refine intervalIntegral.integral_mono_on h0.le (hGc.intervalIntegrable _ _)
        (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
      rw [hG]
      simp only
      rw [abs_of_nonneg hs.1]
      exact pow_le_pow_left₀ (by have := hs.1; positivity) (min_le_left _ _) _
    · refine intervalIntegral.integral_mono_on h1.le (hGc.intervalIntegrable _ _)
        ((wt_cont M).intervalIntegrable _ _) fun s hs => ?_
      rw [hG]
      exact pow_le_pow_left₀ (by positivity) (min_le_right _ _) _
  rw [comp_vol, Measure.prod_apply hS]
  calc _ ≤ ∫⁻ p : Fin 1 → ℝ, ENNReal.ofReal (G |p 0|) * bv (Fin M) := by
        refine lintegral_mono fun p => ?_
        have hp : qsum p = p 0 ^ 2 := by simp [qsum]
        have a1 : volume (Prod.mk p ⁻¹' {pq : (Fin 1 → ℝ) × (Fin M → ℝ) |
            t^2 * (qsum pq.1 + qsum pq.2) ≤ qsum pq.1 ∧ qsum pq.1 + qsum pq.2 < 1}) ≤
            ENNReal.ofReal ((c * |p 0|)^M) * bv (Fin M) := by
          have := vol_le (ι := Fin M) (ρ := (c * |p 0|)^2) (by positivity)
          rw [Real.sqrt_sq (by positivity), Fintype.card_fin] at this
          rw [← this]
          refine measure_mono fun q hq => ?_
          simp only [Set.mem_preimage, Set.mem_setOf_eq, hp] at hq ⊢
          rw [mul_pow, hc2, sq_abs, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [hq.1]
        have a2 : volume (Prod.mk p ⁻¹' {pq : (Fin 1 → ℝ) × (Fin M → ℝ) |
            t^2 * (qsum pq.1 + qsum pq.2) ≤ qsum pq.1 ∧ qsum pq.1 + qsum pq.2 < 1}) ≤
            ENNReal.ofReal ((√(1-|p 0|^2))^M) * bv (Fin M) := by
          have := vol_lt (ι := Fin M) (1-|p 0|^2)
          rw [Fintype.card_fin] at this
          rw [← this]
          refine measure_mono fun q hq => ?_
          simp only [Set.mem_preimage, Set.mem_setOf_eq, hp] at hq ⊢
          rw [sq_abs]; linarith [hq.2]
        rw [hG]
        simp only [abs_abs]
        rcases min_choice (c * |p 0|) (√(1-|p 0|^2)) with h | h <;> rw [h]
        · exact a1
        · exact a2
    _ = ENNReal.ofReal (2 * ∫ s in (0:ℝ)..1, G s) * bv (Fin M) := by
        rw [lint_fin1 (H := fun s => ENNReal.ofReal (G |s|) * bv (Fin M)),
          lintegral_mul_const' _ _ (bv_ne_top _), lint_even hGc hG0 hG1]
    _ ≤ _ := by gcongr

/-- density through the complement -/
theorem density_eq {n k : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ} {z : ℝ}
    (hW : ∀ x, 0 < W x ↔ headSq k x < z * ‖x‖^2) :
    density W = 1 - (volume {x : EuclideanSpace ℝ (Fin n) | z * ‖x‖^2 ≤ headSq k x ∧ ‖x‖^2 < 1}).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  have hS : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < W x} := by
    have : {x : EuclideanSpace ℝ (Fin n) | 0 < W x} = {x | headSq k x < z * ‖x‖^2} := by ext x; exact hW x
    rw [this]
    exact (isOpen_lt headSq_cont.continuous (by fun_prop)).measurableSet
  have hb : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≠ ⊤ := measure_ball_lt_top.ne
  have hb0 : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' hb).ne'
  have h := measure_inter_add_diff (μ := volume) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) hS
  have e : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) \ {x | 0 < W x} =
      {x : EuclideanSpace ℝ (Fin n) | z * ‖x‖^2 ≤ headSq k x ∧ ‖x‖^2 < 1} := by
    ext x
    simp only [Set.mem_diff, Metric.mem_ball, dist_zero_right, Set.mem_setOf_eq, hW x, not_lt]
    rw [sq_lt_one_iff₀ (norm_nonneg _)]; exact and_comm
  rw [e] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hb (measure_mono Set.inter_subset_left))
    (ne_top_of_le_ne_top hb (by rw [← h]; exact le_add_self))] at h2
  unfold density
  rw [Set.inter_comm, eq_sub_iff_add_eq, ← add_div, h2, div_self hb0]

/-! ### numerical certificates -/

theorem cert_q2 {x : ℝ} (hx : 0 ≤ x) :
    0 < (x+5)*((8/5+1/2/(x+5))+((3/4*(x+5)+1/2)/(x+5)^2)*((x+5)-1))+((x+5)-1)+(8/5+1/2/(x+5))
      -3*((3/4*(x+5)+1/2)/(x+5)^2)*((x+5)-1)-2*((x+5)-1)*(8/5+1/2/(x+5)) := by
  have : (x+5)*((8/5+1/2/(x+5))+((3/4*(x+5)+1/2)/(x+5)^2)*((x+5)-1))+((x+5)-1)+(8/5+1/2/(x+5))
      -3*((3/4*(x+5)+1/2)/(x+5)^2)*((x+5)-1)-2*((x+5)-1)*(8/5+1/2/(x+5))
      = (3*x^3 + 61*x^2 + 420*x + 980)/(20*(x + 5)^2) := by field_simp; ring
  rw [this]; positivity

theorem cert_disc {x : ℝ} (hx : 0 ≤ x) :
    0 < 4*((x+5)*((8/5+1/2/(x+5))+((3/4*(x+5)+1/2)/(x+5)^2)*((x+5)-1))+((x+5)-1)+(8/5+1/2/(x+5))
      -3*((3/4*(x+5)+1/2)/(x+5)^2)*((x+5)-1)-2*((x+5)-1)*(8/5+1/2/(x+5)))
      *(((3/4*(x+5)+1/2)/(x+5)^2)*(8/5+1/2/(x+5)))
      - ((x+5)*((3/4*(x+5)+1/2)/(x+5)^2)*(8/5+1/2/(x+5))-(8/5+1/2/(x+5))
        +3*((3/4*(x+5)+1/2)/(x+5)^2)*((x+5)-1)-((3/4*(x+5)+1/2)/(x+5)^2)*(8/5+1/2/(x+5))
        -(8/5+1/2/(x+5))^2)^2 := by
  have : 4*((x+5)*((8/5+1/2/(x+5))+((3/4*(x+5)+1/2)/(x+5)^2)*((x+5)-1))+((x+5)-1)+(8/5+1/2/(x+5))
      -3*((3/4*(x+5)+1/2)/(x+5)^2)*((x+5)-1)-2*((x+5)-1)*(8/5+1/2/(x+5)))
      *(((3/4*(x+5)+1/2)/(x+5)^2)*(8/5+1/2/(x+5)))
      - ((x+5)*((3/4*(x+5)+1/2)/(x+5)^2)*(8/5+1/2/(x+5))-(8/5+1/2/(x+5))
        +3*((3/4*(x+5)+1/2)/(x+5)^2)*((x+5)-1)-((3/4*(x+5)+1/2)/(x+5)^2)*(8/5+1/2/(x+5))
        -(8/5+1/2/(x+5))^2)^2
      = (8636*x^6 + 277580*x^5 + 3710835*x^4 + 26431250*x^3 + 105864275*x^2 + 226210500*x + 201577500)
        /(40000*(x + 5)^6) := by field_simp; ring
  rw [this]; positivity

theorem cert_fin {x z : ℝ} (hx : 0 ≤ x) (hz : z = (17*(x+5)-6)/(10*(x+5)^2)) :
    804/1000*(z+(3/4*(x+5)+1/2)/(x+5)^2) < 196/1000*z*(1+(x+6)/3*z+(x+6)*(x+8)/15*z^2
      +(x+6)*(x+8)*(x+10)/105*z^3+(x+6)*(x+8)*(x+10)*(x+12)/945*z^4)*(((x+5)-1)*z+(8/5+1/2/(x+5))) := by
  rw [← sub_pos]
  have : 196/1000*z*(1+(x+6)/3*z+(x+6)*(x+8)/15*z^2
      +(x+6)*(x+8)*(x+10)/105*z^3+(x+6)*(x+8)*(x+10)*(x+12)/945*z^4)*(((x+5)-1)*z+(8/5+1/2/(x+5)))
      - 804/1000*(z+(3/4*(x+5)+1/2)/(x+5)^2)
      = (872762457*x^11 + 45938780385*x^10 + 1111845468609*x^9 + 16333130342079*x^8 + 161712764006037*x^7 + 1131747499307943*x^6 + 5703844157790975*x^5 + 20663101977392553*x^4 + 52627477318886538*x^3 + 89576400339282624*x^2 + 91536012525495528*x + 42472580634200880)
       /(33750000000*(x + 5)^12) := by rw [hz]; field_simp; ring
  rw [this]; positivity

theorem cert_S {x z : ℝ} (hx : 0 ≤ x) (hz : z = (17*(x+5)-6)/(10*(x+5)^2)) :
    0 < (∑ j ∈ Finset.range 4, hc ((x+5)/2) (1/2) j * z^j) * (1 - ((x+5)/2+4)/5*z)
      + hc ((x+5)/2) (1/2) 4 * z^4 := by
  have : (∑ j ∈ Finset.range 4, hc ((x+5)/2) (1/2) j * z^j) * (1 - ((x+5)/2+4)/5*z)
      + hc ((x+5)/2) (1/2) 4 * z^4 = (2994563*x^8 + 113706316*x^7 + 1854206956*x^6 + 16872940740*x^5 + 92945681570*x^4 + 312944060756*x^3 + 612141974572*x^2 + 596870916252*x + 177272720835)/(672000000*(x + 5)^8) := by
    rw [hz]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc]; push_cast; field_simp; ring
  rw [this]; positivity

theorem cert_U {x z : ℝ} (hx : 0 ≤ x) (hz : z = (159*(x+10)-100)/(50*(x+10)^2)) :
    (∑ j ∈ Finset.range 7, hc ((x+10)/2) 1 j * z^j) ≤ 0 := by
  have : (∑ j ∈ Finset.range 7, hc ((x+10)/2) 1 j * z^j) = -((1979895245715687*x^12 + 222657405825653250*x^11 + 11434545541191152880*x^10 + 354370610618296157600*x^9 + 7375630093019642355808*x^8 + 108499713576876502419520*x^7 + 1155150920643536162432000*x^6 + 8951569260814683842176000*x^5 + 49980745887964945138400000*x^4 + 195360872722199690292800000*x^3 + 504580412633363707072000000*x^2 + 766297246199358345600000000*x + 509477489174728857600000000)/(245760000000000000*(x + 10)^12)) := by
    rw [hz]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc]; push_cast; field_simp; ring
  rw [this]; exact neg_nonpos.2 (by positivity)

theorem cert_L {x z : ℝ} (hx : 0 ≤ x) (hz : z = (159*(x+13)-100)/(50*(x+13)^2)) :
    ((x+13)-1)*(z+z^2/2+z^3/3+133/100*z^4) ≤ 325/100 := by
  rw [← sub_nonneg]
  have : 325/100 - ((x+13)-1)*(z+z^2/2+z^3/3+133/100*z^4) = (131250000*x^8 + 13882125000*x^7 + 639755355000*x^6 + 16568538504561*x^5 + 261075523970304*x^4 + 2536675080164318*x^3 + 14633130859665316*x^2 + 44689898321401937*x + 52290274889088252)/(1875000000*(x + 13)^8) := by
    rw [hz]; field_simp; ring
  rw [this]; positivity

/-! ### zeros of the profiles -/

theorem prof_hc {k n : ℕ} (hk : 0 < k) (hn : 1 < n) :
    Prof k n (ps (hc (((n:ℝ)-1)/2) (k/2))) (ps (dco (hc (((n:ℝ)-1)/2) (k/2))))
      (ps (dco (dco (hc (((n:ℝ)-1)/2) (k/2))))) := by
  have h1 : (0:ℝ) < ((n:ℝ)-1)/2 := by
    have : (1:ℝ) < n := by exact_mod_cast hn
    linarith
  have h2 : (0:ℝ) < (k:ℝ)/2 := by positivity
  have g := hc_good h1 h2
  refine ⟨fun z hz => g.hasDerivAt hz, fun z hz => g.dc.hasDerivAt hz,
    fun z hz => (g.dc.dc.hasDerivAt hz).continuousAt, fun z hz => ?_⟩
  have := hc_ode h1 h2 hz
  rw [← this]; ring

theorem hc_anti {α c : ℝ} (hα : 0 < α) (hc' : 0 < c) : StrictAntiOn (ps (hc α c)) (Set.Ico 0 1) := by
  have g := hc_good hα hc'
  have hd : ∀ z ∈ Set.Ico (0:ℝ) 1, HasDerivAt (ps (hc α c)) (ps (dco (hc α c)) z) z := fun z hz =>
    g.hasDerivAt (by rw [abs_of_nonneg hz.1]; exact hz.2)
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) (fun z hz => (hd z hz).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [interior_Ico] at hz
  rw [(hd z ⟨hz.1.le, hz.2⟩).deriv]
  exact hc_deriv_neg hα hc' hz.1.le hz.2

theorem exists_zero {α c z1 : ℝ} (hα : 0 < α) (hc' : 0 < c) (h0 : 0 < z1) (h1 : z1 < 1)
    (h : ps (hc α c) z1 ≤ 0) : ∃ z0, z0 ≤ z1 ∧ FZero (ps (hc α c)) (ps (dco (hc α c))) z0 := by
  have g := hc_good hα hc'
  have hco : ContinuousOn (ps (hc α c)) (Set.Icc 0 z1) := fun z hz =>
    (g.hasDerivAt (by rw [abs_of_nonneg hz.1]; exact lt_of_le_of_lt hz.2 h1)).continuousAt.continuousWithinAt
  have e0 : ps (hc α c) 0 = 1 := by rw [ps_zero]; rfl
  obtain ⟨z0, hz0, hz⟩ := intermediate_value_Icc' h0.le hco (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h, by rw [e0]; norm_num⟩)
  have hp : 0 < z0 := by
    rcases hz0.1.eq_or_lt with h | h
    · rw [← h, e0] at hz; norm_num at hz
    · exact h
  have hl : z0 < 1 := lt_of_le_of_lt hz0.2 h1
  refine ⟨z0, hz0.2, hp, hl, hz, hc_deriv_neg hα hc' hp.le hl, fun z a b => ?_⟩
  rw [← hz]
  exact hc_anti hα hc' ⟨a, b.trans hl⟩ ⟨hp.le, hl⟩ b

theorem zero_gt {α c z0 zl : ℝ} (hα : 0 < α) (hc' : 0 < c)
    (Z : FZero (ps (hc α c)) (ps (dco (hc α c))) z0) (h1 : zl < 1)
    (h : 0 < ps (hc α c) zl) : zl < z0 := by
  by_contra hh
  rcases (not_lt.1 hh).eq_or_lt with e | e
  · rw [← e, Z.zero] at h; exact lt_irrefl _ h
  · have := hc_anti hα hc' ⟨Z.pos.le, Z.lt⟩ ⟨Z.pos.le.trans e.le, h1⟩ e
    rw [Z.zero] at this; linarith

/-! ### the Type I cone with `k = 2` -/

theorem exp_bound : (38416/1000000 : ℝ) ≤ Real.exp (-(325/100)) := by
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  have h4 : Real.exp (325/100) ^ 4 = Real.exp 1 ^ 13 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp 1 ^ 13 ≤ (2.7182818286:ℝ)^13 :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
  rw [h4]; refine h1.trans ?_; norm_num

theorem log_low {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 33/133) :
    -(z+z^2/2+z^3/3+133/100*z^4) ≤ Real.log (1-z) := by
  have hz : |z| < 1 := by rw [abs_of_pos h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hz 3
  rw [abs_of_pos h0] at h
  have h2 := (abs_le.1 h).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  have h3 : z^(3+1)/(1-z) ≤ 133/100*z^4 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 < z^4 := by positivity
    norm_num
    nlinarith
  push_cast at h2
  norm_num at h2 h3 ⊢
  linarith

theorem U_num {m : ℕ} (hm : 4 ≤ m) : ∃ z : ℝ, 0 < z ∧ z < 1 ∧
    ps (hc (((m:ℝ)+1)/2) 1) z ≤ 0 ∧ 196/1000 ≤ √(1-z)^m := by
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  set z : ℝ := (159*((m:ℝ)+1)-100)/(50*((m:ℝ)+1)^2) with hz
  have h0 : 0 < z := by rw [hz]; apply div_pos <;> [linarith; positivity]
  have h1 : z < 1 := by rw [hz, div_lt_one (by positivity)]; nlinarith
  have hα : 0 < ((m:ℝ)+1)/2 := by positivity
  refine ⟨z, h0, h1, ?_, ?_⟩
  · rcases le_or_gt 9 m with h | h
    · refine (hc_upper hα one_pos h0.le h1 6).trans ?_
      have hx : (0:ℝ) ≤ (m:ℝ) - 9 := by
        have : (9:ℝ) ≤ m := by exact_mod_cast h
        linarith
      have := cert_U (x := (m:ℝ)-9) (z := z) hx (by rw [hz]; ring)
      rw [show ((m:ℝ)-9+10)/2 = ((m:ℝ)+1)/2 by ring] at this
      exact this
    · refine (hc_upper hα one_pos h0.le h1 8).trans ?_
      rw [hz]
      interval_cases m <;> norm_num [Finset.sum_range_succ, hc]
  · have hs : (196/1000:ℝ)^2 ≤ (√(1-z)^m)^2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by linarith)]
      rcases le_or_gt 12 m with h | h
      · have hx : (0:ℝ) ≤ (m:ℝ) - 12 := by
          have : (12:ℝ) ≤ m := by exact_mod_cast h
          linarith
        have c := cert_L (x := (m:ℝ)-12) (z := z) hx (by rw [hz]; ring)
        have hz3 : z ≤ 33/133 := by
          rw [hz, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have l := log_low h0 hz3
        have e : (1-z)^m = Real.exp (m * Real.log (1-z)) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
        rw [e]
        refine le_trans ?_ (exp_bound.trans (Real.exp_le_exp.2 ?_))
        · norm_num
        · have : (m:ℝ) * (-(z+z^2/2+z^3/3+133/100*z^4)) ≤ m * Real.log (1-z) := by gcongr
          have e2 : ((m:ℝ)-12+13-1) = m := by ring
          rw [e2] at c
          linarith
      · rw [hz]
        interval_cases m <;> norm_num
    exact (sq_le_sq₀ (by norm_num) (by positivity)).1 hs

theorem U_num5 : ∃ z : ℝ, 0 < z ∧ z < 1 ∧
    ps (hc ((((3:ℕ):ℝ)+1)/2) 1) z ≤ 0 ∧ 19/100 ≤ √(1-z)^3 := by
  refine ⟨6693/10000, by norm_num, by norm_num, ?_, ?_⟩
  · refine (hc_upper (by norm_num) one_pos (by norm_num) (by norm_num) 9).trans ?_
    norm_num [Finset.sum_range_succ, hc]
  · have hs : (19/100:ℝ)^2 ≤ (√(1-6693/10000)^3)^2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_le_sq₀ (by norm_num) (by positivity)).1 hs

/-! ### the axisymmetric cone -/

theorem wt_deriv (M : ℕ) {s : ℝ} (hs : s^2 < 1) :
    HasDerivAt (wt M) (-(M*s*wt M s/(1-s^2))) s := by
  have h1 : 0 < 1 - s^2 := by linarith
  have hd : HasDerivAt (fun s : ℝ => 1 - s^2) (-(2*s)) s := by
    have := (hasDerivAt_pow 2 s).const_sub 1
    refine this.congr_deriv ?_; simp
  have := (hd.sqrt h1.ne').pow M
  refine this.congr_deriv ?_
  unfold wt
  have hq : 0 < √(1-s^2) := Real.sqrt_pos.2 h1
  have e : (1-s^2) = √(1-s^2)^2 := (Real.sq_sqrt h1.le).symm
  rcases M with _ | M
  · simp
  · rw [Nat.add_sub_cancel]
    clear this
    generalize √(1-s^2) = q at *
    rw [e]
    field_simp
    ring

/-- comparison function -/
noncomputable def Ph (M : ℕ) (X : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..s, wt M u) - s * wt M s / (M+1) + M/(M+1) * (wt M s * X s)

theorem Ph_deriv (M : ℕ) {X : ℝ → ℝ} {X' s : ℝ} (hs : s^2 < 1) (hX : HasDerivAt X X' s) :
    HasDerivAt (Ph M X) (wt M s * (M/(M+1)) / (1-s^2) * (1 - M*s*X s + (1-s^2)*X')) s := by
  have h1 : 0 < 1 - s^2 := by linarith
  have a := intervalIntegral.integral_hasDerivAt_right ((wt_cont M).intervalIntegrable 0 s)
    ((wt_cont M).stronglyMeasurableAtFilter _ _) (wt_cont M).continuousAt
  have b := ((hasDerivAt_id s).mul (wt_deriv M hs)).div_const ((M:ℝ)+1)
  have c := ((wt_deriv M hs).mul hX).const_mul ((M:ℝ)/(M+1))
  refine ((a.sub b).add c).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- head and tail comparison -/
theorem head_low (M : ℕ) {K K' : ℝ → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hK : ∀ s, HasDerivAt K (K' s) s) (hK0 : K 0 = 0)
    (hle : ∀ s ∈ Set.Ioo 0 t, (1-s^2)*K' s - M*s*K s ≤ 1) :
    M/(M+1) * (wt M t * K t) ≤ (∫ u in (0:ℝ)..t, wt M u) - t * wt M t / (M+1) := by
  have hs2 : ∀ s ∈ Set.Icc 0 t, s^2 < 1 := fun s hs => by nlinarith [hs.1, hs.2]
  have hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt (Ph M (fun s => -K s)) _ s := fun s hs =>
    Ph_deriv M (hs2 s hs) (hK s).neg
  have mono : MonotoneOn (Ph M (fun s => -K s)) (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s (interior_subset hs)).deriv]
    rw [interior_Icc] at hs
    have h3 := hs2 s ⟨hs.1.le, hs.2.le⟩
    have h4 := hle s hs
    have h5 := wt_nonneg M s
    have h6 : 0 < 1 - s^2 := by linarith
    refine mul_nonneg (by positivity) (by linarith)
  have := mono ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le
  simp only [Ph, hK0, intervalIntegral.integral_same] at this
  simp at this
  linarith

theorem tail_up (M : ℕ) (hM : 0 < M) {R R' : ℝ → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hR : ∀ s, 0 < s → HasDerivAt R (R' s) s)
    (hle : ∀ s ∈ Set.Ioo t 1, 1 ≤ M*s*R s - (1-s^2)*R' s) :
    t * wt M t / (M+1) + (∫ u in t..1, wt M u) ≤ M/(M+1) * (wt M t * R t) := by
  have hs2 : ∀ s ∈ Set.Ioo t 1, s^2 < 1 := fun s hs => by nlinarith [hs.1, hs.2]
  have hd : ∀ s ∈ Set.Ioo t 1, HasDerivAt (Ph M R) _ s := fun s hs =>
    Ph_deriv M (hs2 s hs) (hR s (h0.trans hs.1))
  have hcont : ContinuousOn (Ph M R) (Set.Icc t 1) := by
    have a : Continuous fun s => ∫ u in (0:ℝ)..s, wt M u :=
      intervalIntegral.continuous_primitive (fun a b => (wt_cont M).intervalIntegrable a b) 0
    have hRc : ContinuousOn R (Set.Icc t 1) := fun s hs =>
      (hR s (h0.trans_le hs.1)).continuousAt.continuousWithinAt
    have hw := (wt_cont M)
    unfold Ph
    exact ((a.sub ((continuous_id.mul hw).div_const _)).continuousOn).add
      (continuousOn_const.mul (hw.continuousOn.mul hRc))
  have anti : AntitoneOn (Ph M R) (Set.Icc t 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) hcont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hd s hs).deriv]
      have h3 := hs2 s hs
      have h4 := hle s hs
      have h5 := wt_nonneg M s
      have h6 : 0 < 1 - s^2 := by linarith
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have := anti ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1.le
  have w1 : wt M 1 = 0 := by simp [wt, hM.ne']
  simp only [Ph, w1] at this
  have adj := intervalIntegral.integral_add_adjacent_intervals
    ((wt_cont M).intervalIntegrable (μ := volume) 0 t) ((wt_cont M).intervalIntegrable (μ := volume) t 1)
  simp at this
  linarith

/-- the truncated head series -/
noncomputable def Kf (M s : ℝ) : ℝ :=
  s + (M+1)/3*s^3 + (M+1)*(M+3)/15*s^5 + (M+1)*(M+3)*(M+5)/105*s^7 + (M+1)*(M+3)*(M+5)*(M+7)/945*s^9

noncomputable def Kf' (M s : ℝ) : ℝ :=
  1 + (M+1)*s^2 + (M+1)*(M+3)/3*s^4 + (M+1)*(M+3)*(M+5)/15*s^6 + (M+1)*(M+3)*(M+5)*(M+7)/105*s^8

theorem Kf_deriv (M s : ℝ) : HasDerivAt (Kf M) (Kf' M s) s := by
  have := ((((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).const_mul ((M+1)/3))).add
    ((hasDerivAt_pow 5 s).const_mul ((M+1)*(M+3)/15))).add
    ((hasDerivAt_pow 7 s).const_mul ((M+1)*(M+3)*(M+5)/105))).add
    ((hasDerivAt_pow 9 s).const_mul ((M+1)*(M+3)*(M+5)*(M+7)/945))
  refine this.congr_deriv ?_
  unfold Kf'; push_cast; ring

/-- rational tail bound -/
noncomputable def Rf (M a D s : ℝ) : ℝ := (s^2+a)/(s*((M-1)*s^2+D))

noncomputable def Rf' (M a D s : ℝ) : ℝ :=
  (2*s*(s*((M-1)*s^2+D)) - (s^2+a)*(3*(M-1)*s^2+D))/(s*((M-1)*s^2+D))^2

theorem Rf_deriv {M a D s : ℝ} (hM : 1 ≤ M) (hD : 0 < D) (hs : 0 < s) :
    HasDerivAt (Rf M a D) (Rf' M a D s) s := by
  have hQ : 0 < (M-1)*s^2+D := by have : 0 ≤ (M-1)*s^2 := mul_nonneg (by linarith) (by positivity)
                                  linarith
  have := ((hasDerivAt_pow 2 s).add_const a).div
    ((hasDerivAt_id s).mul (((hasDerivAt_pow 2 s).const_mul (M-1)).add_const D)) (mul_pos hs hQ).ne'
  refine this.congr_deriv ?_
  unfold Rf'; simp only [id, Pi.mul_apply]; push_cast; congr 1; ring

theorem Rf_ineq {M a D s : ℝ} (hM : 1 ≤ M) (hD : 0 < D) (hs : 0 < s)
    (hq : 0 < M*(D+a*(M-1))+(M-1)+D-3*a*(M-1)-2*(M-1)*D)
    (hd : 0 < 4*(M*(D+a*(M-1))+(M-1)+D-3*a*(M-1)-2*(M-1)*D)*(a*D)
      - (M*a*D-D+3*a*(M-1)-a*D-D^2)^2) :
    1 ≤ M*s*Rf M a D s - (1-s^2)*Rf' M a D s := by
  have hQ : 0 < (M-1)*s^2+D := by have : 0 ≤ (M-1)*s^2 := mul_nonneg (by linarith) (by positivity)
                                  linarith
  rw [← sub_nonneg]
  have e : M*s*Rf M a D s - (1-s^2)*Rf' M a D s - 1 =
      ((M*(D+a*(M-1))+(M-1)+D-3*a*(M-1)-2*(M-1)*D)*(s^2)^2
        + (M*a*D-D+3*a*(M-1)-a*D-D^2)*s^2 + a*D)/(s*((M-1)*s^2+D))^2 := by
    unfold Rf Rf'
    generalize hQe : (M-1)*s^2+D = Q at *
    have hDe : D = Q - (M-1)*s^2 := by linarith
    rw [hDe]
    field_simp
    ring
  rw [e]
  generalize M*(D+a*(M-1))+(M-1)+D-3*a*(M-1)-2*(M-1)*D = q at *
  generalize M*a*D-D+3*a*(M-1)-a*D-D^2 = l at *
  refine div_nonneg ?_ (by positivity)
  have : 0 ≤ 4*q*(q*(s^2)^2+l*s^2+a*D) := by nlinarith [sq_nonneg (2*q*s^2+l)]
  by_contra h
  have := mul_neg_of_pos_of_neg (show 0 < 4*q by linarith) (not_le.1 h)
  linarith

theorem V_num {M : ℕ} (hM : 5 ≤ M) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    0 < ps (hc ((M:ℝ)/2) (1/2)) (t^2) ∧
    t * wt M t / (M+1) + (∫ u in t..1, wt M u) < 196/1000 * ∫ u in (0:ℝ)..1, wt M u := by
  have hM' : (5:ℝ) ≤ M := by exact_mod_cast hM
  have hx : (0:ℝ) ≤ (M:ℝ) - 5 := by linarith
  set z : ℝ := (17*(M:ℝ)-6)/(10*(M:ℝ)^2) with hz
  have hz0 : 0 < z := by rw [hz]; apply div_pos <;> [linarith; positivity]
  have hz1 : z < 1 := by rw [hz, div_lt_one (by positivity)]; nlinarith
  have hz' : z = (17*((M:ℝ)-5+5)-6)/(10*((M:ℝ)-5+5)^2) := by rw [sub_add_cancel]
  set t := √z with ht
  have ht2 : t^2 = z := Real.sq_sqrt hz0.le
  have ht0 : 0 < t := Real.sqrt_pos.2 hz0
  have ht1 : t < 1 := by nlinarith
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · rw [ht2]
    have hr : ((M:ℝ)/2+4)/5*z < 1 := by
      rw [hz, div_mul_div_comm, div_lt_one (by positivity)]; nlinarith
    have h1 := hc_lower (α := (M:ℝ)/2) (c := 1/2) (by linarith) le_rfl hz0.le hz1 hr le_rfl
    have h2 := cert_S hx hz'
    rw [sub_add_cancel] at h2
    refine lt_of_lt_of_le ?_ h1
    have h3 : 0 < 1 - ((M:ℝ)/2+4)/5*z := by linarith
    have := div_pos h2 h3
    rw [add_div, mul_div_assoc, div_self h3.ne', mul_one] at this
    exact this
  · set a : ℝ := (3/4*(M:ℝ)+1/2)/(M:ℝ)^2 with ha
    set D : ℝ := 8/5+1/2/(M:ℝ) with hD
    have ha0 : 0 < a := by positivity
    have hD0 : 0 < D := by positivity
    have q := cert_q2 hx
    have d := cert_disc hx
    have f := cert_fin hx hz'
    rw [sub_add_cancel] at q d f
    rw [← ha, ← hD] at q d f
    have tu := tail_up M (by omega) (R := Rf M a D) (R' := Rf' M a D) ht0 ht1
      (fun s hs => Rf_deriv (by linarith) hD0 hs)
      (fun s hs => Rf_ineq (by linarith) hD0 (ht0.trans hs.1) q d)
    have hl := head_low M (K := Kf M) (K' := Kf' M) ht0 ht1 (fun s => Kf_deriv M s) (by simp [Kf])
      (fun s hs => by
        have : (1-s^2)*Kf' M s - M*s*Kf M s =
            1 - ((M:ℝ)+9)*((M+1)*(M+3)*(M+5)*(M+7)/945)*s^10 := by unfold Kf Kf'; ring
        rw [this]
        have : 0 ≤ ((M:ℝ)+9)*((M+1)*(M+3)*(M+5)*(M+7)/945)*s^10 := by positivity
        linarith)
    have adj := intervalIntegral.integral_add_adjacent_intervals
      ((wt_cont M).intervalIntegrable (μ := volume) 0 t) ((wt_cont M).intervalIntegrable (μ := volume) t 1)
    have hQ : 0 < ((M:ℝ)-1)*t^2+D := by
      have : 0 ≤ ((M:ℝ)-1)*t^2 := mul_nonneg (by linarith) (by positivity)
      linarith
    have hRK : 804/1000 * Rf M a D t < 196/1000 * Kf M t := by
      unfold Rf
      rw [← mul_div_assoc, div_lt_iff₀ (mul_pos ht0 hQ), ht2]
      refine f.trans_eq ?_
      have : 196/1000*Kf M t*(t*(((M:ℝ)-1)*z+D)) = 196/1000*(Kf M t * t)*(((M:ℝ)-1)*z+D) := by ring
      rw [this]
      have : Kf M t * t = z*(1+((M:ℝ)-5+6)/3*z+((M:ℝ)-5+6)*((M:ℝ)-5+8)/15*z^2
        +((M:ℝ)-5+6)*((M:ℝ)-5+8)*((M:ℝ)-5+10)/105*z^3
        +((M:ℝ)-5+6)*((M:ℝ)-5+8)*((M:ℝ)-5+10)*((M:ℝ)-5+12)/945*z^4) := by
        rw [← ht2]; unfold Kf; ring
      rw [this]; ring
    have hw : 0 < wt M t := by
      unfold wt
      have : 0 < 1 - t^2 := by rw [ht2]; linarith
      positivity
    have hcw : 0 < (M:ℝ)/(M+1) * wt M t := by positivity
    have h3 := mul_lt_mul_of_pos_left hRK hcw
    have e1 : (M:ℝ)/(M+1) * wt M t * (804/1000 * Rf M a D t) = 804/1000 * ((M:ℝ)/(M+1) * (wt M t * Rf M a D t)) := by ring
    have e2 : (M:ℝ)/(M+1) * wt M t * (196/1000 * Kf M t) = 196/1000 * ((M:ℝ)/(M+1) * (wt M t * Kf M t)) := by ring
    rw [e1, e2] at h3
    linarith

theorem wt4_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : (∫ u in a..b, wt 4 u) =
    (b - 2/3*b^3 + b^5/5) - (a - 2/3*a^3 + a^5/5) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => s - 2/3*s^3 + s^5/5) (fun s hs => ?_)
    ((wt_cont 4).intervalIntegrable _ _)
  rw [Set.uIcc_of_le hab] at hs
  have h1 : 0 ≤ 1 - s^2 := by nlinarith [hs.1, hs.2]
  have := ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).const_mul (2/3))).add ((hasDerivAt_pow 5 s).div_const 5)
  refine this.congr_deriv ?_
  unfold wt
  rw [show √(1-s^2)^4 = (√(1-s^2)^2)^2 by ring, Real.sq_sqrt h1]
  push_cast; ring

theorem V_num4 : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    0 < ps (hc (((4:ℕ):ℝ)/2) (1/2)) (t^2) ∧
    t * wt 4 t / (((4:ℕ):ℝ)+1) + (∫ u in t..1, wt 4 u) < 19/100 * ∫ u in (0:ℝ)..1, wt 4 u := by
  refine ⟨31/50, by norm_num, by norm_num, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (hc_lower (r := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    norm_num [Finset.sum_range_succ, hc]
  · rw [wt4_int (by norm_num) (by norm_num) le_rfl, wt4_int le_rfl (by norm_num) le_rfl]
    unfold wt
    rw [show √(1-(31/50:ℝ)^2)^4 = (√(1-(31/50:ℝ)^2)^2)^2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num

theorem dens_two {n m : ℕ} (hn : n = 2+m) (hm : 0 < m) {z : ℝ} (h0 : 0 < z) (h1 : z < 1)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : ∀ x, 0 < W x ↔ headSq 2 x < z * ‖x‖^2) :
    density W = 1 - √(1-z)^m := by
  subst hn
  rw [density_eq hW, comp_two m hm h0 h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    mul_div_assoc, div_self, mul_one]
  exact (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne).ne'

theorem dens_one {n M : ℕ} (hn : n = 1+M) (hM : 0 < M) {t z ε : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hz : t^2 ≤ z) {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : ∀ x, 0 < W x ↔ headSq 1 x < z * ‖x‖^2)
    (h : t * wt M t / (M+1) + (∫ u in t..1, wt M u) < ε * ∫ u in (0:ℝ)..1, wt M u) :
    1 - ε < density W := by
  subst hn
  rw [density_eq hW]
  have hb := bv_ne_top (Fin M)
  have hb0 : 0 < (bv (Fin M)).toReal := ENNReal.toReal_pos (bv_ne_zero _) hb
  have hJ0 : 0 ≤ ∫ u in (0:ℝ)..1, wt M u := intervalIntegral.integral_nonneg zero_le_one fun s _ => wt_nonneg M s
  have hT0 : 0 ≤ t * wt M t / (M+1) + (∫ u in t..1, wt M u) := by
    have := intervalIntegral.integral_nonneg (μ := volume) h1.le fun s _ => wt_nonneg M s
    have := wt_nonneg M t
    positivity
  have hball := ball_one M hM
  have hbp : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (1+M))) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hc1 : volume {x : EuclideanSpace ℝ (Fin (1+M)) | z * ‖x‖^2 ≤ headSq 1 x ∧ ‖x‖^2 < 1} ≤
      ENNReal.ofReal (2 * (t * wt M t / (M+1) + ∫ s in t..1, wt M s)) * bv (Fin M) := by
    refine (measure_mono fun x hx => ?_).trans (comp_one M hM h0 h1)
    refine ⟨le_trans ?_ hx.1, hx.2⟩
    gcongr
  have hc2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) hc1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hc2
  have hb2 := congrArg ENNReal.toReal hball
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hb2
  have : (volume {x : EuclideanSpace ℝ (Fin (1+M)) | z * ‖x‖^2 ≤ headSq 1 x ∧ ‖x‖^2 < 1}).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (1+M))) 1)).toReal < ε := by
    rw [div_lt_iff₀ hbp]
    refine hc2.trans_lt ?_
    rw [hb2]
    have := mul_lt_mul_of_pos_right h hb0
    nlinarith
  linarith

theorem mk_cone {k n : ℕ} (hk : 0 < k) (hkn : k < n) {z1 : ℝ} (h0 : 0 < z1) (h1 : z1 < 1)
    (h : ps (hc (((n:ℝ)-1)/2) (k/2)) z1 ≤ 0) :
    ∃ (W : EuclideanSpace ℝ (Fin n) → ℝ) (z0 : ℝ), 0 < z0 ∧ z0 < 1 ∧ z0 ≤ z1 ∧
      (∀ zl, zl < 1 → 0 < ps (hc (((n:ℝ)-1)/2) (k/2)) zl → zl < z0) ∧
      (∀ x, 0 < W x ↔ headSq k x < z0 * ‖x‖^2) ∧
      IsOnePhaseCone W ∧ ¬ IsFlat W ∧ IsBiorthogonallyInvariant k W := by
  have hn : 1 < n := by omega
  have hα : (0:ℝ) < ((n:ℝ)-1)/2 := by
    have : (1:ℝ) < n := by exact_mod_cast hn
    linarith
  have hc' : (0:ℝ) < (k:ℝ)/2 := by positivity
  obtain ⟨z0, hle, Z⟩ := exists_zero hα hc' h0 h1 h
  have P := prof_hc hk hn
  set C : ℝ := 1 / √(4*z0*(1-z0)*(ps (dco (hc (((n:ℝ)-1)/2) (k/2))) z0)^2) with hC
  have hC0 : 0 < C := by
    have := Z.pos; have h2 := Z.dneg; have h3 : 0 < 1 - z0 := by linarith [Z.lt]
    have : 0 < (ps (dco (hc (((n:ℝ)-1)/2) (k/2))) z0)^2 := by nlinarith
    rw [hC]; positivity
  exact ⟨cone k C z0 (ps (hc (((n:ℝ)-1)/2) (k/2))), z0, Z.pos, Z.lt, hle,
    fun zl a b => zero_gt hα hc' Z a b, cone_pos_iff Z hC0, cone_solution hkn.le hkn P Z hC,
    cone_not_flat, cone_inv⟩

theorem final (n : ℕ) (hn : 5 ≤ n) : ∃ U V : EuclideanSpace ℝ (Fin n) → ℝ,
    IsOnePhaseCone U ∧ ¬ IsFlat U ∧ IsBiorthogonallyInvariant 2 U ∧
    IsDeSilvaJerisonCone V ∧ ¬ IsFlat V ∧
    density U < density V := by
  obtain ⟨m, hm⟩ : ∃ m, n = 2+m := ⟨n-2, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, n = 1+M := ⟨n-1, by omega⟩
  have a1 : ((n:ℝ)-1)/2 = ((m:ℝ)+1)/2 := by rw [hm]; push_cast; ring
  have a2 : ((n:ℝ)-1)/2 = (M:ℝ)/2 := by rw [hM]; push_cast; ring
  have b1 : (((2:ℕ):ℝ)/2) = 1 := by norm_num
  have b2 : (((1:ℕ):ℝ)/2) = 1/2 := by norm_num
  have key : ∃ ε : ℝ, (∃ z : ℝ, 0 < z ∧ z < 1 ∧ ps (hc (((m:ℝ)+1)/2) 1) z ≤ 0 ∧ ε ≤ √(1-z)^m) ∧
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧ 0 < ps (hc ((M:ℝ)/2) (1/2)) (t^2) ∧
        t * wt M t / (M+1) + (∫ u in t..1, wt M u) < ε * ∫ u in (0:ℝ)..1, wt M u) := by
    rcases hn.eq_or_lt with h | h
    · obtain rfl : m = 3 := by omega
      obtain rfl : M = 4 := by omega
      exact ⟨19/100, U_num5, V_num4⟩
    · exact ⟨196/1000, U_num (by omega), V_num (by omega)⟩
  obtain ⟨ε, ⟨zu, u0, u1, u2, u3⟩, ⟨t, t0, t1, t2, t3⟩⟩ := key
  obtain ⟨U, z0, z0p, z01, z0le, -, Upos, Usol, Unf, Uinv⟩ := mk_cone (k := 2) (n := n) (by norm_num)
    (by omega) u0 u1 (by rw [a1, b1]; exact u2)
  have hM4 : (4:ℝ) ≤ M := by
    have : 4 ≤ M := by omega
    exact_mod_cast this
  have hz1 : ps (hc (((n:ℝ)-1)/2) (((1:ℕ):ℝ)/2)) (2/M) ≤ 0 := by
    rw [a2, b2]
    have l1 : (2:ℝ)/M < 1 := by rw [div_lt_one (by linarith)]; linarith
    refine (hc_upper (by linarith) (by norm_num) (by positivity) l1 1).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc]
    have : (M:ℝ) ≠ 0 := by linarith
    push_cast
    field_simp
    norm_num
  obtain ⟨V, y0, y0p, y01, -, ygt, Vpos, Vsol, Vnf, Vinv⟩ := mk_cone (k := 1) (n := n) (by norm_num)
    (by omega) (z1 := 2/M) (by positivity) (by rw [div_lt_one (by linarith)]; linarith) hz1
  refine ⟨U, V, Usol, Unf, Uinv, ⟨Vsol, Vinv, y0, y0p, y01, Vpos⟩, Vnf, ?_⟩
  have h1 := dens_two hm (by omega) z0p z01 Upos
  have ht : t^2 < y0 := ygt _ (by nlinarith) (by rw [a2, b2]; exact t2)
  have h2 := dens_one hM (by omega) t0 t1 ht.le Vpos t3
  have h3 : √(1-zu)^m ≤ √(1-z0)^m := by gcongr
  rw [h1]; linarith

end OnePhaseDensity

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31617_c2.main := by
  intro n hn
  exact OnePhaseDensity.final n hn
