import OMAStatements.S_mo_79332_c2

open Filter Topology OMA.S_mo_79332_c2
noncomputable section
namespace SincTest

def w (n : ℕ) : ℝ := 1 / (n : ℝ) ^ (3/4 : ℝ)

lemma majorant {x : ℕ → ℂ} (hx : Summable (fun n => ‖x n‖ ^ 2)) :
    Summable (fun n => 2 * w n * ‖x n‖) := by
  have hs := (Real.summable_one_div_nat_rpow (p := 3/2)).mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by unfold w; positivity) (fun n => ?_) (hs.add hx)
  have e : w n ^ 2 = 1 / (n : ℝ) ^ (3/2 : ℝ) := by
    unfold w
    rw [div_pow, one_pow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  simp only [← e]
  nlinarith [sq_nonneg (w n - ‖x n‖)]

lemma tail {n : ℕ} {h k : ℝ} (hk : 0 < k) (hh : 1 / k ≤ h)
    (hn : k^4 ≤ (n : ℝ)) : |Real.sinc (n * h)| ≤ w n := by
  have hp : 0 < h := lt_of_lt_of_le (by positivity) hh
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have a : k ≤ (n : ℝ) ^ (1/4 : ℝ) := by
    have b := Real.rpow_le_rpow (by positivity) hn (show (0:ℝ) ≤ 1/4 by norm_num)
    rw [← Real.rpow_natCast_mul hk.le] at b
    norm_num at b
    exact b
  have b : (n : ℝ) ^ (3/4 : ℝ) * k ≤ n := by
    apply (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (n : ℝ) ^ (3/4 : ℝ))).trans
    rw [← Real.rpow_add np]
    norm_num
  rw [Real.sinc_of_ne_zero (by positivity), abs_div, abs_of_pos (by positivity : 0 < (n : ℝ)*h)]
  unfold w
  apply (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity : 0 ≤ (n:ℝ)*h)).trans
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ (n : ℝ) / k := (le_div_iff₀ hk).mpr b
    _ = (n : ℝ) * (1/k) := by ring
    _ ≤ _ := by gcongr

lemma series {x : ℕ → ℂ} (hx : Summable (fun n => ‖x n‖ ^ 2)) (h : ℝ) (hh : 0 < h) :
    Summable (fun n : ℕ => (Real.sinc (n * h) : ℂ) * x n) := by
  apply Summable.of_norm_bounded_eventually (majorant hx)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((h⁻¹)^4))] with n hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have a := tail (inv_pos.mpr hh) (by simp : 1 / h⁻¹ ≤ h) hn
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Real.sinc (n*h))] :
    |Real.sinc (n*h)| ≤ 2 * w n) (norm_nonneg _)

lemma front {n k : ℕ} {h t : ℝ} (hk : 1 ≤ k) (hh : 1 / (k:ℝ) ≤ h)
    (ht : 0 < t) (hd : |h-t| ≤ 1 / (k:ℝ)^6) (hn : n < k^4) :
    |Real.sinc (n*h) - Real.sinc (n*t)| ≤ 2 * w n := by
  by_cases nz : n = 0
  · simp [nz, w]
  have np : 0 < (n:ℝ) := by positivity
  have kp : 0 < (k:ℝ) := by positivity
  have hp : 0 < h := lt_of_lt_of_le (by positivity) hh
  have a : |h * Real.sinc (n*h) - t * Real.sinc (n*t)| ≤ |h-t| := by
    rw [Real.sinc_of_ne_zero (by positivity), Real.sinc_of_ne_zero (by positivity),
      show h * (Real.sin (n*h) / (n*h)) - t * (Real.sin (n*t) / (n*t)) =
        (Real.sin (n*h) - Real.sin (n*t)) / n by field_simp,
      abs_div, abs_of_pos np, div_le_iff₀ np]
    apply (Real.abs_sin_sub_sin_le _ _).trans
    rw [← mul_sub, abs_mul, abs_of_pos np, mul_comm]
  have b : h * |Real.sinc (n*h) - Real.sinc (n*t)| ≤ 2 * (1 / (k:ℝ)^6) := by
    conv_lhs => lhs; rw [← abs_of_pos hp]
    rw [← abs_mul,
      show h * (Real.sinc (n*h) - Real.sinc (n*t)) =
        (h * Real.sinc (n*h) - t * Real.sinc (n*t)) - (h-t)*Real.sinc (n*t) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one (n*t)) (abs_nonneg (h-t))]
  have d : (n:ℝ) ^ (3/4 : ℝ) ≤ (k:ℝ)^5 := by
    calc
      _ ≤ (n:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz) (by norm_num)
      _ ≤ (k:ℝ)^4 := by rw [Real.rpow_one]; exact_mod_cast hn.le
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hk) (by decide)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ _ := b
    _ = 1 / (k:ℝ) * (2 * (1 / (k:ℝ)^5)) := by field_simp
    _ ≤ h * (2 * w n) := by unfold w; gcongr

lemma bounds {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k^5) :
    1 / (k:ℝ) ≤ point k j ∧ point k j ≤ 2 * (1 / (k:ℝ)) := by
  have kp : 0 < (k:ℝ) := by positivity
  unfold point
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ 1 / (k:ℝ) + (k:ℝ)^5 / (k:ℝ)^6 := by gcongr; exact_mod_cast hj
    _ = _ := by field_simp; ring

lemma grid {α : Type} {l : Filter α} {k j : α → ℕ} (hk : Tendsto k l atTop)
    (hj : ∀ᶠ i in l, j i ≤ k i ^ 5) : Tendsto (fun i => point (k i) (j i)) l (𝓝[>] 0) := by
  have hb := (hk.eventually (eventually_ge_atTop 1)).and hj
  have ha : Tendsto (fun i => 1 / (k i : ℝ)) l (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hk
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha
      (show Tendsto (fun i => 2 * (1 / (k i : ℝ))) l (𝓝 0) by
        simpa using ha.const_mul 2)
    · exact hb.mono fun _ h => (bounds h.1 h.2).1
    · exact hb.mono fun _ h => (bounds h.1 h.2).2
  · filter_upwards [hb] with i hi
    have := hi.1
    exact lt_of_lt_of_le (by positivity) (bounds hi.1 hi.2).1

def term (x : ℕ → ℂ) (h : ℝ) (n : ℕ) := (Real.sinc (n*h) : ℂ) * x n
def cut (x : ℕ → ℂ) (k j n : ℕ) := if n < k^4 then term x (point k j) n else 0

lemma errorLimit {x : ℕ → ℂ} (hx : Summable (fun n => ‖x n‖ ^ 2))
    {α : Type} {l : Filter α} {k j : α → ℕ} {h : α → ℝ}
    (hk : Tendsto k l atTop) (hj : ∀ᶠ i in l, j i ≤ k i ^ 5)
    (hh : Tendsto h l (𝓝[>] 0))
    (hd : ∀ᶠ i in l, 1 / (k i:ℝ) ≤ h i ∧ |h i - point (k i) (j i)| ≤ 1 / (k i:ℝ)^6) :
    Tendsto (fun i => (∑' n, term x (h i) n) - row x (k i) (j i)) l (𝓝 0) := by
  have ht := grid hk hj
  have he := (((hk.eventually (eventually_ge_atTop 1)).and hd).and
    (tendsto_nhdsWithin_iff.mp ht).2)
  let f := fun i n => term x (h i) n - cut x (k i) (j i) n
  have lim : ∀ n, Tendsto (fun i => f i n) l (𝓝 0) := by
    intro n
    have hc : Continuous (fun t => term x t n) := by
      unfold term
      exact (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp
        (continuous_const.mul continuous_id))).mul continuous_const
    have a := (hc.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp hh).1).sub
      (hc.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp ht).1)
    rw [sub_self] at a
    apply a.congr'
    filter_upwards [((tendsto_pow_atTop (show 4 ≠ 0 by decide)).comp hk).eventually
      (eventually_gt_atTop n)] with i hi
    change n < k i ^ 4 at hi
    simp [f, cut, hi, Function.comp]
  have bd : ∀ᶠ i in l, ∀ n, ‖f i n‖ ≤ 2 * w n * ‖x n‖ := by
    filter_upwards [he] with i hi n
    obtain ⟨⟨hk', hh', hd'⟩, ht'⟩ := hi
    unfold f cut term
    split
    next hn =>
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (front hk' hh' ht' hd' hn) (norm_nonneg _)
    next hn =>
      rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have a := tail (by positivity) hh' (n := n) (by exact_mod_cast le_of_not_gt hn)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      linarith [abs_nonneg (Real.sinc (n * h i))]
  have a := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
    (majorant hx) lim bd
  rw [tsum_zero] at a
  apply a.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hh).2] with i hi
  have hz : ∀ n ∉ Finset.range (k i ^ 4), cut x (k i) (j i) n = 0 := by
    intro n hn
    exact if_neg (mt Finset.mem_range.mpr hn)
  unfold f
  rw [Summable.tsum_sub (show Summable (term x (h i)) from series hx _ hi)
    (summable_of_ne_finset_zero hz), tsum_eq_sum hz]
  congr 1
  exact Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)

def level (h : ℝ) := ⌈h⁻¹⌉₊
def index (h : ℝ) := ⌊(h - 1 / (level h : ℝ)) * (level h : ℝ)^6⌋₊

lemma approx {h : ℝ} (hp : 0 < h) (hu : h ≤ 1) :
    index h ≤ level h ^ 5 ∧ 1 / (level h:ℝ) ≤ h ∧
      |h - point (level h) (index h)| ≤ 1 / (level h:ℝ)^6 := by
  let k := level h
  have a : h⁻¹ ≤ (k:ℝ) := Nat.le_ceil _
  have b : (k:ℝ) < h⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have kp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) a
  have lo : 1 / (k:ℝ) ≤ h := by
    rw [div_le_iff₀ kp]
    simpa [hp.ne'] using mul_le_mul_of_nonneg_left a hp.le
  have up : h - 1 / (k:ℝ) ≤ 1 / (k:ℝ) := by
    have c := mul_le_mul_of_nonneg_left b.le hp.le
    rw [mul_add, mul_inv_cancel₀ hp.ne', mul_one] at c
    field_simp
    linarith
  let y := (h - 1 / (k:ℝ)) * (k:ℝ)^6
  have yl : (index h : ℝ) ≤ y := Nat.floor_le (mul_nonneg (sub_nonneg.mpr lo) (by positivity))
  have yu : y < (index h : ℝ) + 1 := Nat.lt_floor_add_one y
  refine ⟨?_, lo, ?_⟩
  · have c : (index h : ℝ) ≤ (k:ℝ)^5 := by
      calc
        _ ≤ y := yl
        _ ≤ 1 / (k:ℝ) * (k:ℝ)^6 := mul_le_mul_of_nonneg_right up (by positivity)
        _ = _ := by field_simp
    exact_mod_cast c
  · change |h - (1 / (k:ℝ) + (index h:ℝ) / (k:ℝ)^6)| ≤ 1 / (k:ℝ)^6
    rw [← sub_sub, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr yl))]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    simpa only [add_comm] using yu.le

end SincTest
open SincTest

theorem OMA.solution : type_of% @OMA.S_mo_79332_c2.main := by
  intro x hx
  refine ⟨series hx, ?_⟩
  intro L
  constructor
  · intro hl ε hε
    classical
    have sel : ∀ k : ℕ, ∃ j : ℕ, j ≤ k^5 ∧
        (dist (row x k j) L < ε → ∀ r ≤ k^5, dist (row x k r) L < ε) := by
      intro k
      by_cases h : ∀ r ≤ k^5, dist (row x k r) L < ε
      · exact ⟨0, Nat.zero_le _, fun _ => h⟩
      push Not at h
      obtain ⟨r, hr, he⟩ := h
      exact ⟨r, hr, fun hf => False.elim (not_lt.mpr he hf)⟩
    choose j hj using sel
    have jb : ∀ᶠ k in atTop, j k ≤ k^5 := Eventually.of_forall fun k => (hj k).1
    have gt := grid tendsto_id jb
    have err := errorLimit hx tendsto_id jb gt (by
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact ⟨(bounds hk (hj k).1).1, by simp⟩)
    have conv : Tendsto (fun k => row x k (j k)) atTop (𝓝 L) := by
      change Tendsto (fun h => ∑' n, term x h n) _ _ at hl
      simpa only [Function.comp_def, id_eq, sub_sub_cancel, sub_zero] using (hl.comp gt).sub err
    filter_upwards [Metric.tendsto_nhds.mp conv ε hε] with k hk
    exact (hj k).2 hk
  · intro hl
    have kt : Tendsto level (𝓝[>] 0) atTop :=
      tendsto_nat_ceil_atTop.comp tendsto_inv_nhdsGT_zero
    have he : ∀ᶠ h : ℝ in 𝓝[>] 0, index h ≤ level h ^ 5 ∧ 1 / (level h:ℝ) ≤ h ∧
        |h - point (level h) (index h)| ≤ 1 / (level h:ℝ)^6 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h hp hu
      exact approx hp (le_of_lt hu)
    have err := errorLimit hx kt (he.mono fun _ a => a.1) tendsto_id (he.mono fun _ a => a.2)
    have conv : Tendsto (fun h => row x (level h) (index h)) (𝓝[>] 0) (𝓝 L) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [kt.eventually (hl ε hε), he] with h ha hb
      exact ha _ hb.1
    simpa only [id_eq, sub_add_cancel, zero_add, term] using err.add conv
