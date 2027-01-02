import OMAReductions.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R2

-- Credit: @Qwert-ly

noncomputable section

namespace LawtonApprox

open MeasureTheory Filter UnitAddTorus
open scoped Topology

-- Use precisely the normalization in Mathlib.Analysis.Fourier.AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Tor (n : ℕ) := UnitAddTorus (Fin n)
abbrev Freq (n : ℕ) := Fin n → ℤ

variable {n : ℕ}

lemma char_norm (u : Freq n) (x : Tor n) : ‖mFourier u x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

lemma char_translate (u : Freq n) (x y : Tor n) :
    mFourier u (x + y) = mFourier u x * mFourier u y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

lemma char_phase {u : Freq n} (hu : u ≠ 0) (t : ℝ) :
    ∃ x : Tor n, mFourier u x = Complex.exp (t * Complex.I) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  let z := t / (2 * Real.pi * (u i : ℝ))
  let x : Tor n := fun j => if j = i then (z : UnitAddCircle) else 0
  refine ⟨x, ?_⟩
  change (∏ j, fourier (u j) (x j)) = _
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [show x i = (z : UnitAddCircle) by simp [x], fourier_coe_apply]
    congr 1
    unfold z
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hn : (u i : ℂ) ≠ 0 := by exact_mod_cast hi
    have hden : 2 * (Real.pi : ℂ) * (u i : ℂ) ≠ 0 := mul_ne_zero
      (mul_ne_zero (by norm_num) hp) hn
    calc
      _ = (2 * (Real.pi : ℂ) * (u i : ℂ) *
          ((t : ℂ) / (2 * (Real.pi : ℂ) * (u i : ℂ)))) * Complex.I := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hden]
  · intro j _ hj
    rw [show x j = 0 by simp [x, hj], fourier_eval_zero]

lemma char_integral {u : Freq n} (hu : u ≠ 0) :
    (∫ x : Tor n, mFourier u x) = 0 := by
  obtain ⟨y, hy⟩ := char_phase hu Real.pi
  apply integral_eq_zero_of_add_left_eq_neg (g := y)
  intro x
  rw [char_translate, hy, Complex.exp_pi_mul_I, neg_one_mul]

-- Prescribe equally spaced imaginary parts. This gives chord separation
-- directly, including for the two outermost translates.
lemma spaced {u : Freq n} (hu : u ≠ 0) (M : ℕ) (hM : 0 < M) :
    ∃ y : Fin M → Tor n, ∀ i j, i ≠ j →
      1 ≤ (M : ℝ) * ‖mFourier u (y i) - mFourier u (y j)‖ := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have h (i : Fin M) : ∃ y : Tor n, (mFourier u y).im = (i.val : ℝ) / M := by
    obtain ⟨y, hy⟩ := char_phase hu (Real.arcsin ((i.val : ℝ) / M))
    refine ⟨y, ?_⟩
    rw [hy, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin]
    · exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
    · exact (div_le_one hm).2 (by exact_mod_cast i.isLt.le)
  choose y hy using h
  refine ⟨y, fun i j hij => ?_⟩
  have hdiff : (1 : ℝ) ≤ |(i.val : ℝ) - j.val| := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      exact le_trans (by linarith : (1 : ℝ) ≤ -((i.val : ℝ) - j.val)) (neg_le_abs _)
    · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      exact le_trans (by linarith : (1 : ℝ) ≤ (i.val : ℝ) - j.val) (le_abs_self _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm
    (mFourier u (y i) - mFourier u (y j))) hm.le)
  rw [Complex.sub_im, hy, hy, ← sub_div, abs_div, abs_of_pos hm, mul_div_cancel₀ _ hm.ne']
  exact hdiff

lemma pack {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {M : ℕ} (E : Fin M → Set X) (p q : ℝ) (hq : 0 ≤ q)
    (hm : ∀ i, MeasurableSet (E i)) (he : ∀ i, μ.real (E i) = p)
    (ho : ∀ i j, i ≠ j → μ.real (E i ∩ E j) ≤ q) :
    (M : ℝ) * p ≤ 1 + M * (M * q) := by
  have bound (s : Finset (Fin M)) :
      (s.card : ℝ) * p ≤ μ.real (⋃ i ∈ s, E i) + s.card * (M * q) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hov : μ.real ((⋃ j ∈ s, E j) ∩ E i) ≤ M * q := by
        simp only [Set.iUnion_inter]
        refine (measureReal_biUnion_finset_le s (fun j => E j ∩ E i)).trans ?_
        calc
          _ ≤ ∑ _j ∈ s, q := Finset.sum_le_sum fun j hj =>
            ho j i (by rintro rfl; exact hi hj)
          _ = s.card * q := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ M * q := mul_le_mul_of_nonneg_right (by
            exact_mod_cast (show s.card ≤ M by simpa using s.card_le_univ)) hq
      have hadd := measureReal_union_add_inter (μ := μ) (s := ⋃ j ∈ s, E j) (hm i)
        (measure_ne_top μ _) (measure_ne_top μ _)
      rw [he] at hadd
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
        Finset.set_biUnion_insert, Set.union_comm]
      linarith
  have h := bound Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (add_le_add measureReal_le_one le_rfl)

-- A slightly smaller threshold than the recursive threshold suffices.
def degree : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * degree k + 2

def cut (k M : ℕ) : ℝ := 1 / (M : ℝ) ^ degree k

lemma cut_pos (k : ℕ) {M : ℕ} (h : 0 < M) : 0 < cut k M := by
  unfold cut
  positivity

lemma cut_le_one (k : ℕ) {M : ℕ} (h : 2 ≤ M) : cut k M ≤ 1 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hm) |>.trans (by norm_num)

lemma cut_step (k : ℕ) {M : ℕ} (h : 2 ≤ M) :
    (M : ℝ) * (cut (k + 1) M + cut (k + 1) M) ≤ cut k (M ^ 2) := by
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast h
  have hp : (0 : ℝ) < M := by linarith
  unfold cut
  rw [degree, pow_add, pow_mul, Nat.cast_pow]
  rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul : (M : ℝ) * (1 + 1) ≤ (M : ℝ) ^ 2 := by nlinarith
  rw [one_mul, mul_comm (((M : ℝ) ^ 2) ^ degree k)]
  exact mul_le_mul_of_nonneg_right hmul (by positivity)

section Sparse

variable {ι : Type} (s : Finset ι) (v : ι → Freq n) (c : ι → ℂ)

def series (x : Tor n) : ℂ := ∑ i ∈ s, c i * mFourier (v i) x

lemma series_cont : Continuous (series s v c) := by
  unfold series
  exact continuous_finsetSum s fun i _ => continuous_const.mul (mFourier (v i)).continuous

def eliminate (b : ι) (M : ℕ) (y z : Tor n) (i : ι) : ℂ :=
  (M : ℂ) * (mFourier (v i) y * mFourier (v b) z -
    mFourier (v i) z * mFourier (v b) y) * c i

lemma eliminate_large {a b : ι} {M : ℕ} {y z : Tor n} (hc : 1 ≤ ‖c a‖)
    (hd : 1 ≤ (M : ℝ) * ‖mFourier (v a - v b) y - mFourier (v a - v b) z‖) :
    1 ≤ ‖eliminate v c b M y z a‖ := by
  have ht (x : Tor n) :
      mFourier (v a) x = mFourier (v a - v b) x * mFourier (v b) x := by
    rw [← mFourier_add, sub_add_cancel]
  have he : mFourier (v a) y * mFourier (v b) z - mFourier (v a) z * mFourier (v b) y =
      (mFourier (v a - v b) y - mFourier (v a - v b) z) *
        (mFourier (v b) y * mFourier (v b) z) := by
    rw [ht y, ht z]
    ring
  unfold eliminate
  rw [he, norm_mul, norm_mul, Complex.norm_natCast, norm_mul, norm_mul,
    char_norm, char_norm, one_mul, mul_one]
  exact one_le_mul_of_one_le_of_one_le hd hc

lemma eliminate_eq [DecidableEq ι] {b : ι} (hb : b ∈ s) (M : ℕ) (y z x : Tor n) :
    series (s.erase b) v (eliminate v c b M y z) x =
      M * (series s v c (y + x) * mFourier (v b) z -
        series s v c (z + x) * mFourier (v b) y) := by
  have hzero : eliminate v c b M y z b = 0 := by
    unfold eliminate
    ring
  unfold series
  have herase := Finset.add_sum_erase s
    (fun i => eliminate v c b M y z i * mFourier (v i) x) hb
  rw [hzero, zero_mul, zero_add] at herase
  rw [herase]
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [char_translate, char_translate]
  unfold eliminate
  ring

lemma eliminate_small [DecidableEq ι] {b : ι} (hb : b ∈ s) {k M : ℕ} (hM : 2 ≤ M)
    {y z x : Tor n} (hy : ‖series s v c (y + x)‖ < cut (k + 1) M)
    (hz : ‖series s v c (z + x)‖ < cut (k + 1) M) :
    ‖series (s.erase b) v (eliminate v c b M y z) x‖ < cut k (M ^ 2) := by
  rw [eliminate_eq s v c hb, norm_mul, Complex.norm_natCast]
  have hp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hp) (cut_step k hM)
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul, char_norm, char_norm, mul_one, mul_one]
  exact add_lt_add hy hz

lemma small_value (k : ℕ) (hk : s.card = k) (hv : Set.InjOn v (s : Set ι))
    (a : ι) (ha : a ∈ s) (hc : 1 ≤ ‖c a‖) (M : ℕ) (hM : 2 ≤ M) :
    volume.real {x : Tor n | ‖series s v c x‖ < cut k M} ≤ (k : ℝ) / M := by
  classical
  induction k generalizing s c M with
  | zero =>
    have := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  | succ k ih =>
    by_cases hall : ∀ i ∈ s, i = a
    · have he : s = {a} := by
        ext i
        rw [Finset.mem_singleton]
        exact ⟨hall i, fun h => h.symm ▸ ha⟩
      have hempty : {x : Tor n | ‖series s v c x‖ < cut (k + 1) M} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x
        change ¬ ‖series s v c x‖ < _
        rw [he, series, Finset.sum_singleton, norm_mul, char_norm, mul_one]
        exact not_lt.mpr ((cut_le_one _ hM).trans hc)
      rw [hempty, measureReal_empty]
      positivity
    push Not at hall
    obtain ⟨b, hb, hba⟩ := hall
    have hne : v a - v b ≠ 0 := sub_ne_zero.mpr fun h => hba (hv ha hb h).symm
    obtain ⟨y, hy⟩ := spaced hne M (by omega)
    let A := {x : Tor n | ‖series s v c x‖ < cut (k + 1) M}
    let E := fun i => (fun x => y i + x) ⁻¹' A
    have hm : MeasurableSet A :=
      (isOpen_lt (series_cont s v c).norm continuous_const).measurableSet
    have he (i : Fin M) : volume.real (E i) = volume.real A :=
      congrArg ENNReal.toReal (measure_preimage_add volume (y i) A)
    have ho (i j : Fin M) (hij : i ≠ j) :
        volume.real (E i ∩ E j) ≤ (k : ℝ) / ↑(M ^ 2 : ℕ) := by
      have hcard : (s.erase b).card = k :=
        (Finset.card_erase_of_mem hb).trans ((congrArg (fun t : ℕ => t - 1) hk).trans
          (Nat.add_sub_cancel k 1))
      have hv' : Set.InjOn v (↑(s.erase b) : Set ι) :=
        hv.mono (show (↑(s.erase b) : Set ι) ⊆ ↑s from Finset.erase_subset b s)
      have ha' := Finset.mem_erase.mpr ⟨hba.symm, ha⟩
      have hc' := eliminate_large v c (a := a) (b := b) hc (hy i j hij)
      have hsq : 2 ≤ M ^ 2 := by nlinarith
      have hrec := ih (s := s.erase b) (c := eliminate v c b M (y i) (y j))
        (M := M ^ 2) hcard hv' ha' hc' hsq
      refine le_trans ?_ hrec
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      exact eliminate_small s v c hb hM (y := y i) (z := y j) (x := x) hx.1 hx.2
    have hp := pack (μ := volume) E (volume.real A) ((k : ℝ) / ↑(M ^ 2 : ℕ))
      (by positivity) (fun i => hm.preimage (measurable_const.add measurable_id)) he ho
    have hpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    rw [Nat.cast_pow, ← mul_assoc, ← sq, mul_div_cancel₀ _ (pow_ne_zero 2 hpos.ne')] at hp
    rw [le_div_iff₀ hpos, mul_comm, Nat.cast_succ, add_comm (k : ℝ) 1]
    exact hp

end Sparse

-- Absolute summability of the integrated increments lets us telescope
-- under the integral even before knowing integrability of the limit.
section Telescope

variable {X : Type*}

def increments (F : ℕ → X → ℝ) : ℕ → X → ℝ
  | 0 => F 0
  | i + 1 => fun x => F (i + 1) x - F i x

lemma increments_sum (F : ℕ → X → ℝ) (i : ℕ) (x : X) :
    ∑ j ∈ Finset.range (i + 1), increments F j x = F i x := by
  induction i with
  | zero => simp [increments]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, increments, add_sub_cancel]

variable [MeasurableSpace X] {μ : Measure X}

lemma telescope {F : ℕ → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hi : ∀ i, Integrable (F i) μ)
    (hd : ∀ i, (∫ x, ‖F (i + 1) x - F i x‖ ∂μ) ≤ C / 2 / 2 ^ i)
    (he : ∀ᵐ x ∂μ, ∀ᶠ i in atTop, F i x = f x) (s : ℕ) :
    dist (∫ x, F s x ∂μ) (∫ x, f x ∂μ) ≤ C / 2 ^ s := by
  have hi' (i : ℕ) : Integrable (increments F i) μ := by
    cases i with
    | zero => exact hi 0
    | succ i => exact (hi (i + 1)).sub (hi i)
  have hs : Summable fun i => ∫ x, ‖increments F i x‖ ∂μ := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      hd (summable_geometric_two' C)
  have hlim := (hasSum_integral_of_summable_integral_norm hi' hs).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have heq : (∫ x, (∑' j, increments F j x) ∂μ) = ∫ x, f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    obtain ⟨i, hi₀⟩ := eventually_atTop.1 hx
    rw [tsum_eq_sum (s := Finset.range (i + 1)) (fun j hj => ?_), increments_sum, hi₀ i le_rfl]
    rw [Finset.mem_range] at hj
    cases j with
    | zero => omega
    | succ j =>
      change F (j + 1) x - F j x = 0
      rw [hi₀ (j + 1) (by omega), hi₀ j (by omega), sub_self]
  rw [heq] at hlim
  have ht : Tendsto (fun i => ∫ x, F i x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine hlim.congr' (Eventually.of_forall fun i => ?_)
    change (∑ j ∈ Finset.range (i + 1), ∫ x, increments F j x ∂μ) = _
    rw [← integral_finsetSum _ (fun j _ => hi' j)]
    simp only [increments_sum]
  refine dist_le_of_le_geometric_two_of_tendsto (C := C) ?_ ht s
  intro i
  rw [dist_comm, dist_eq_norm, ← integral_sub (hi (i + 1)) (hi i)]
  exact (norm_integral_le_integral_norm _).trans (hd i)

end Telescope

def scale (s : ℕ) := 2 ^ (s + 1)

lemma scale_ge (s : ℕ) : 2 ≤ scale s :=
  le_self_pow₀ (by decide : (1 : ℕ) ≤ 2) (by omega : s + 1 ≠ 0)

lemma scale_pos (s : ℕ) : 0 < scale s := lt_of_lt_of_le (by decide) (scale_ge s)

lemma scale_cast (s : ℕ) : (scale s : ℝ) = 2 ^ (s + 1) := by
  simp only [scale, Nat.cast_pow, Nat.cast_ofNat]

lemma scale_limit (a : ℝ) : Tendsto (fun s => a / (scale s : ℝ)) atTop (𝓝 0) := by
  simp only [scale_cast, pow_succ', ← div_div]
  exact (summable_geometric_two' a).tendsto_atTop_zero

lemma cut_limit (k : ℕ) : Tendsto (fun s => cut k (scale s)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (scale_limit 1)
    (fun s => (cut_pos k (scale_pos s)).le) (fun s => ?_)
  have hd : degree k ≠ 0 := by cases k <;> simp [degree]
  have hm : (1 : ℝ) ≤ scale s := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (scale_ge s))
  exact one_div_le_one_div_of_le (zero_lt_one.trans_le hm) (le_self_pow₀ hm hd)

def slope (k : ℕ) : ℝ := degree k * Real.log 2

lemma slope_nonneg (k : ℕ) : 0 ≤ slope k :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))

lemma log_step (k s : ℕ) :
    Real.log (cut k (scale s)) - Real.log (cut k (scale (s + 1))) = slope k := by
  unfold cut slope
  simp only [scale_cast, one_div, Real.log_inv, Real.log_pow, Nat.cast_add, Nat.cast_one]
  ring

def trunc (k s : ℕ) (z : ℂ) := Real.log (max (cut k (scale s)) ‖z‖)

lemma trunc_cont (k s : ℕ) : Continuous (trunc k s) :=
  (continuous_const.max (show Continuous (fun z : ℂ => ‖z‖) from continuous_norm)).log fun _ =>
    (lt_of_lt_of_le (cut_pos k (scale_pos s)) (le_max_left _ _)).ne'

lemma trunc_diff (k s : ℕ) (z : ℂ) :
    ‖trunc k (s + 1) z - trunc k s z‖ ≤
      if ‖z‖ < cut k (scale s) then slope k else 0 := by
  have hp := cut_pos k (scale_pos s)
  have hq := cut_pos k (scale_pos (s + 1))
  have hl := log_step k s
  have ht : cut k (scale (s + 1)) ≤ cut k (scale s) :=
    (Real.log_le_log_iff hq hp).mp (sub_nonneg.mp (hl.symm ▸ slope_nonneg k))
  unfold trunc
  split
  next hz =>
    rw [max_eq_left hz.le, Real.norm_eq_abs, abs_of_nonpos]
    · have h := Real.log_le_log hq (le_max_left (cut k (scale (s + 1))) ‖z‖)
      linarith
    · exact sub_nonpos.mpr (Real.log_le_log (hq.trans_le (le_max_left _ _)) (max_le ht hz.le))
  next hz =>
    rw [max_eq_right (ht.trans (le_of_not_gt hz)), max_eq_right (le_of_not_gt hz),
      sub_self, norm_zero]

lemma compact_int {Y : Type*} [NormedAddCommGroup Y] {f : Tor n → Y}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def cost (k : ℕ) : ℝ := k * slope k

lemma trunc_bound {F : Tor n → ℂ} (hF : Continuous F) (k : ℕ)
    (hsmall : ∀ s, volume.real {x | ‖F x‖ < cut k (scale s)} ≤ (k : ℝ) / scale s)
    (s : ℕ) :
    dist (∫ x, trunc k s (F x)) (∫ x, Real.log ‖F x‖) ≤ cost k / 2 ^ s := by
  have hi (j : ℕ) : Integrable (fun x => trunc k j (F x)) volume :=
    compact_int ((trunc_cont k j).comp hF)
  refine telescope (f := fun x => Real.log ‖F x‖) hi ?_ ?_ s
  · intro i
    let A := {x | ‖F x‖ < cut k (scale i)}
    have hm : MeasurableSet A := (isOpen_lt hF.norm continuous_const).measurableSet
    calc
      _ ≤ ∫ x, A.indicator (fun _ => slope k) x := by
        apply integral_mono ((hi (i + 1)).sub (hi i)).norm ((integrable_const _).indicator hm)
        intro x
        have hd := trunc_diff k i (F x)
        by_cases hx : ‖F x‖ < cut k (scale i)
        · rw [Set.indicator_of_mem (show x ∈ A from hx)]
          rwa [if_pos hx] at hd
        · rw [Set.indicator_of_notMem (show x ∉ A from hx)]
          rwa [if_neg hx] at hd
      _ = volume.real A * slope k := by rw [integral_indicator_const _ hm, smul_eq_mul]
      _ ≤ ((k : ℝ) / scale i) * slope k :=
        mul_le_mul_of_nonneg_right (hsmall i) (slope_nonneg k)
      _ = cost k / 2 / 2 ^ i := by
        rw [scale_cast, pow_succ, cost]
        ring
  · have hn : ∀ᵐ x, F x ≠ 0 := by
      rw [ae_iff, ← measureReal_eq_zero_iff]
      refine le_antisymm (ge_of_tendsto' (scale_limit k) fun i => ?_) measureReal_nonneg
      refine le_trans ?_ (hsmall i)
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      change ¬ F x ≠ 0 at hx
      change ‖F x‖ < _
      rw [not_not.mp hx, norm_zero]
      exact cut_pos k (scale_pos i)
    filter_upwards [hn] with x hx
    filter_upwards [(cut_limit k).eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with i hi₀
    exact congrArg Real.log (max_eq_right (le_of_lt hi₀))

-- Polynomial frequencies along the winding.
def wind (B : ℕ) (x : Tor 1) : Tor n := fun i => B ^ i.val • x 0

lemma wind_cont (B : ℕ) : Continuous (wind (n := n) B) :=
  continuous_pi fun i => (continuous_nsmul (B ^ i.val)).comp (continuous_apply 0)

def pullFreq (B : ℕ) (u : Freq n) : Freq 1 :=
  fun _ => ∑ i, u i * (B : ℤ) ^ i.val

lemma fourier_sum (s : Finset (Fin n)) (v : Freq n) (t : UnitAddCircle) :
    fourier (∑ i ∈ s, v i) t = ∏ i ∈ s, fourier (v i) t := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, fourier_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, fourier_add, ih]

lemma on_wind (B : ℕ) (u : Freq n) (x : Tor 1) :
    mFourier u (wind B x) = mFourier (pullFreq B u) x := by
  change (∏ i, fourier (u i) (B ^ i.val • x 0)) =
    ∏ j : Fin 1, fourier (pullFreq B u j) (x j)
  rw [Fin.prod_univ_one, pullFreq, fourier_sum (v := fun i => u i * (B : ℤ) ^ i.val)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, fourier_apply, mul_smul, ← Nat.cast_pow, natCast_zsmul]

lemma pull_ne {u : Freq n} (hu : u ≠ 0) :
    ∀ᶠ B in atTop, pullFreq B u ≠ 0 := by
  let p : Polynomial ℤ := ∑ i, Polynomial.C (u i) * Polynomial.X ^ i.val
  have hp : p ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have hc : p.coeff i.val = u i := by
      unfold p
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro j _ hj
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hj (Fin.ext h.symm))]
      · simp
    intro h
    apply hi
    change u i = 0
    rw [← hc, h, Polynomial.coeff_zero]
  have ht : Tendsto (fun b : ℕ => (b : ℤ)) atTop cofinite :=
    (Nat.cast_injective (R := ℤ)).tendsto_cofinite.mono_left atTop_le_cofinite
  filter_upwards [ht.eventually (Polynomial.finite_setOfPred_isRoot hp).eventually_cofinite_notMem]
    with B hB
  intro he
  apply hB
  change Polynomial.eval (B : ℤ) p = 0
  simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact congrFun he 0

lemma pull_inj {ι : Type} (s : Finset ι) (v : ι → Freq n) (hv : Set.InjOn v (s : Set ι)) :
    ∀ᶠ B in atTop, Set.InjOn (fun i => pullFreq B (v i)) (s : Set ι) := by
  suffices h : ∀ᶠ B in atTop, ∀ i ∈ s, ∀ j ∈ s, pullFreq B (v i) = pullFreq B (v j) → i = j from
    h.mono fun _ hB _ hi _ hj => hB _ hi _ hj
  refine (eventually_all_finset s).2 fun i hi =>
    (eventually_all_finset s).2 fun j hj => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  have hne : v i - v j ≠ 0 := sub_ne_zero.mpr fun he => h (hv hi hj he)
  filter_upwards [pull_ne hne] with B hb he
  exfalso
  apply hb
  funext t
  change (∑ r, (v i r - v j r) * (B : ℤ) ^ r.val) = 0
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he t)

lemma comp_int {m : ℕ} (f : C(Tor n, ℂ)) {w : Tor m → Tor n} (hw : Continuous w) :
    Integrable (fun x => f (w x)) volume :=
  compact_int (f.continuous.comp hw)

lemma avg_eq (f : C(Tor n, ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin n)))) :
    ∀ᶠ B in atTop, (∫ x : Tor 1, f (wind B x)) = ∫ x : Tor n, f x := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    by_cases hu : u = 0
    · subst u
      exact Eventually.of_forall fun _ => by
        simp only [mFourier_zero, ContinuousMap.one_apply, integral_const, probReal_univ]
    filter_upwards [pull_ne hu] with B hb
    simp only [on_wind, char_integral hb, char_integral hu]
  | zero => exact Eventually.of_forall fun _ => by simp
  | add f g _ _ hf hg =>
    filter_upwards [hf, hg] with B h₁ h₂
    simp only [ContinuousMap.add_apply]
    rw [integral_add (comp_int f (wind_cont B)) (comp_int g (wind_cont B)),
      integral_add (compact_int f.continuous) (compact_int g.continuous), h₁, h₂]
  | smul a f _ hf =>
    filter_upwards [hf] with B h
    simp only [ContinuousMap.smul_apply, integral_smul, h]

lemma avg_dist {m : ℕ} (f g : C(Tor n, ℂ)) (w : Tor m → Tor n) (hw : Continuous w) :
    dist (∫ x, f (w x)) (∫ x, g (w x)) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (comp_int f hw) (comp_int g hw)]
  have h (x : Tor m) : ‖f (w x) - g (w x)‖ ≤ ‖f - g‖ := (f - g).norm_coe_le_norm (w x)
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := volume) (f := fun x => f (w x) - g (w x))
      (Eventually.of_forall h))

lemma continuous_avg (f : Tor n → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B in atTop, dist (∫ x, f (wind B x)) (∫ x, f x) < ε := by
  let F : C(Tor n, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩
  have hd : F ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := Fin n)))) :
      Set C(Tor n, ℂ)) := by
    change F ∈ (Submodule.span ℂ (Set.range (mFourier (d := Fin n)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hg, hgF⟩ := Metric.mem_closure_iff.mp hd (ε / 2) (by positivity)
  filter_upwards [avg_eq g hg] with B hB
  have h₁ := (avg_dist F g (wind B) (wind_cont B)).trans_lt hgF
  have h₂ := (avg_dist F g (fun x : Tor n => x) continuous_id).trans_lt hgF
  rw [hB] at h₁
  have ht : dist (∫ x, F (wind B x)) (∫ x, F x) < ε :=
    (dist_triangle_right _ _ (∫ x, g x)).trans_lt (by
      simpa only [add_halves] using add_lt_add h₁ h₂)
  change dist (∫ x, (f (wind B x) : ℂ)) (∫ x, (f x : ℂ)) < ε at ht
  rwa [integral_complex_ofReal, integral_complex_ofReal, dist_eq_norm,
    ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at ht

def Good (k : ℕ) (F : Tor n → ℂ) : Prop :=
  Continuous F ∧ ∀ s, volume.real {x | ‖F x‖ < cut k (scale s)} ≤ (k : ℝ) / scale s

lemma good_ne {F : Tor n → ℂ} {k : ℕ} (h : Good k F) : F ≠ 0 := by
  intro he
  have hl : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto' (scale_limit k) fun s => ?_
    have hem : {x | ‖F x‖ < cut k (scale s)} = Set.univ := by
      ext x
      simp [he, cut_pos k (scale_pos s)]
    have hs := h.2 s
    rwa [hem, probReal_univ] at hs
  exact one_ne_zero (le_antisymm hl zero_le_one)

lemma good_series {ι : Type} {s : Finset ι} {v : ι → Freq n} {c : ι → ℂ}
    (hv : Set.InjOn v (s : Set ι)) {a : ι} (ha : a ∈ s) (hc : 1 ≤ ‖c a‖) :
    Good s.card (series s v c) :=
  ⟨series_cont s v c, fun i => small_value s v c s.card rfl hv a ha hc _ (scale_ge i)⟩

lemma approximate {F : Tor n → ℂ} {k : ℕ} (h : Good k F)
    (hw : ∀ᶠ B in atTop, Good k (fun x => F (wind B x))) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, (fun x => F (wind B x)) ≠ 0 ∧
      dist (∫ x, Real.log ‖F (wind B x)‖) (∫ x, Real.log ‖F x‖) < ε := by
  have ht : Tendsto (fun s : ℕ => cost k / 2 ^ s) atTop (𝓝 0) := by
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      (summable_geometric_two' (2 * cost k)).tendsto_atTop_zero
  obtain ⟨s, hs⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).exists
  change cost k / 2 ^ s < ε / 3 at hs
  have hc : Continuous (fun x => trunc k s (F x)) := (trunc_cont k s).comp h.1
  obtain ⟨B, hb, hd⟩ := (hw.and (continuous_avg _ hc
    (show (0 : ℝ) < ε / 3 by positivity))).exists
  refine ⟨B, good_ne hb, ?_⟩
  have h₁ := (trunc_bound hb.1 k hb.2 s).trans_lt hs
  have h₂ := (trunc_bound h.1 k h.2 s).trans_lt hs
  rw [dist_comm] at h₁
  refine (dist_triangle4 _ (∫ x, trunc k s (F (wind B x))) (∫ x, trunc k s (F x)) _).trans_lt ?_
  exact (add_lt_add (add_lt_add h₁ hd) h₂).trans_le (by linarith)

section Polynomial

open MvPolynomial

def point (x : Tor n) (i : Fin n) : ℂ := fourier 1 (x i)

def value (P : MvPolynomial (Fin n) ℤ) (x : Tor n) : ℂ :=
  eval₂Hom (Int.castRingHom ℂ) (point x) P

lemma point_coe (t : Fin n → ℝ) :
    point (fun i => (t i : UnitAddCircle)) = torusPoint t := by
  funext i
  rw [point, fourier_coe_apply, torusPoint]
  congr 1
  push_cast
  ring

lemma cube (P : MvPolynomial (Fin n) ℤ) :
    logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P) =
      ∫ x, Real.log ‖value P x‖ := by
  have he : {t : Fin n → ℝ | ∀ i, t i ∈ Set.Ioc ((0 : Fin n → ℝ) i) (((0 : Fin n → ℝ) i) + 1)} =ᵐ[volume]
      Set.Icc (0 : Fin n → ℝ) 1 := by
    rw [volume_pi]
    have hset : {t : Fin n → ℝ | ∀ i, t i ∈ Set.Ioc ((0 : Fin n → ℝ) i) (((0 : Fin n → ℝ) i) + 1)} =
        Set.pi Set.univ (fun i => Set.Ioc ((0 : Fin n → ℝ) i) ((1 : Fin n → ℝ) i)) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Pi.zero_apply, Pi.one_apply, zero_add]
    rw [hset]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  rw [logMahlerMeasure, UnitAddTorus.integral_preimage _ (0 : Fin n → ℝ), setIntegral_congr_set he]
  simp only [value, point_coe, coe_eval₂Hom, eval_map]

def freq (d : Fin n →₀ ℕ) : Freq n := fun i => d i

lemma freq_injective : Function.Injective (freq (n := n)) := by
  intro d e h
  exact Finsupp.ext fun i => Nat.cast_injective (R := ℤ) (congrFun h i)

lemma point_pow (x : UnitAddCircle) (d : ℕ) : fourier 1 x ^ d = fourier (d : ℤ) x := by
  rw [fourier_one, fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

def complexCoeff (P : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) : ℂ :=
  ((P.coeff d : ℤ) : ℂ)

lemma expansion (P : MvPolynomial (Fin n) ℤ) :
    value P = series P.support freq (complexCoeff P) := by
  funext x
  rw [value, coe_eval₂Hom, eval₂_eq', series]
  refine Finset.sum_congr rfl fun d _ => ?_
  change complexCoeff P d * (∏ i, fourier 1 (x i) ^ d i) =
    complexCoeff P d * (∏ i, fourier (d i : ℤ) (x i))
  simp only [point_pow]

lemma expansion_wind (P : MvPolynomial (Fin n) ℤ) (B : ℕ) :
    (fun x => value P (wind B x)) =
      series P.support (fun d => pullFreq B (freq d)) (complexCoeff P) := by
  funext x
  simp only [expansion, series, on_wind]

def specialization (B : ℕ) (P : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin 1) ℤ :=
  eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X 0 ^ (B ^ i.val)) P

lemma specialize_value (P : MvPolynomial (Fin n) ℤ) (B : ℕ) (x : Tor 1) :
    value (specialization B P) x = value P (wind B x) := by
  unfold value specialization
  rw [map_eval₂Hom]
  refine eval₂Hom_congr ?_ ?_ rfl
  · exact RingHom.ext fun z => eval₂Hom_C _ _ z
  · funext i
    rw [map_pow, eval₂Hom_X']
    change fourier 1 (x 0) ^ (B ^ i.val) = fourier 1 (B ^ i.val • x 0)
    rw [fourier_one, fourier_one, AddCircle.toCircle_nsmul, Circle.coe_pow]

lemma approximation (P : MvPolynomial (Fin n) ℤ) (hP : P ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : MvPolynomial (Fin 1) ℤ, Q ≠ 0 ∧
      |logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) Q) -
        logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P)| < ε := by
  obtain ⟨a, ha⟩ := support_nonempty.mpr hP
  have hc : 1 ≤ ‖complexCoeff P a‖ := by
    rw [complexCoeff, Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_one (R := ℝ), Int.cast_le]
    exact Int.one_le_abs (mem_support_iff.mp ha)
  have hv : Set.InjOn freq (P.support : Set (Fin n →₀ ℕ)) := freq_injective.injOn
  have hg : Good P.support.card (value P) := by
    rw [expansion]
    exact good_series hv ha hc
  have hw : ∀ᶠ B in atTop, Good P.support.card (fun x => value P (wind B x)) := by
    filter_upwards [pull_inj P.support freq hv] with B hB
    rw [expansion_wind]
    exact good_series hB ha hc
  obtain ⟨B, hB, hd⟩ := approximate hg hw hε
  refine ⟨specialization B P, ?_, ?_⟩
  · intro hz
    apply hB
    funext x
    rw [← specialize_value, hz, value, map_zero, Pi.zero_apply]
  · rw [cube, cube, ← Real.dist_eq]
    simp only [specialize_value]
    exact hd

end Polynomial

end LawtonApprox

end

theorem OMA.solution : OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R2.H1 := by
  intro n P hP ε hε
  exact LawtonApprox.approximation P hP ε hε
