import OMAStatements.S_mo_258694_c2

open Finset Real Chebyshev
open ArithmeticFunction hiding log id
noncomputable section
namespace Nagura

/- F 是阶乘的对数。先用 von Mangoldt 函数展开，再估计 Chebyshev 的阶乘组合 D。
权函数 w 在 [1,6) 和 [7,10) 上都取 1。保留第二段可以严格改进只用第一段得到的
6/5 比值，从而给素数幂的误差留出余量。 -/

private def F (n : ℕ) : ℝ := ∑ i ∈ Ioc 0 n, log (i : ℝ)

private lemma expansion (N n : ℕ) (hn : n ≤ N) :
    F n = ∑ d ∈ Ioc 0 N, Λ d * (↑(n / d) : ℝ) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have hd : (Ioc 0 N).filter (fun d => d ∣ n + 1) = (n + 1).divisors := by
      ext d
      rw [mem_filter, mem_Ioc]
      constructor
      · exact fun h => Nat.mem_divisors.mpr ⟨h.2, by omega⟩
      · intro h
        have ha := (Nat.mem_divisors.mp h).1
        exact ⟨⟨Nat.pos_of_mem_divisors h, (Nat.le_of_dvd (by omega) ha).trans hn⟩, ha⟩
    have hs : F (n + 1) = F n + log (↑(n+1 : ℕ)) :=
      sum_Ioc_succ_top (Nat.zero_le n) _
    rw [hs, ih (by omega), ← vonMangoldt_sum, ← hd, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp [Nat.succ_div, mul_add]

private lemma log_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b - a := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  calc
    _ ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha.le
    _ = _ := by field_simp

private lemma F_bounds (n : ℕ) (hn : 1 ≤ n) :
    n * log n - n + 1 ≤ F n ∧ F n ≤ n * log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [F]
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs : F (n + 1) = F n + log (↑(n+1 : ℕ)) :=
      sum_Ioc_succ_top (Nat.zero_le n) _
    rw [hs]
    push_cast
    constructor
    · linarith [ih.1, log_diff hp (show 0 < (n : ℝ) + 1 by positivity)]
    · linarith [ih.2, log_diff (show 0 < (n : ℝ) + 1 by positivity) hp]

private lemma estimate {y x : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    y * log y - y - (1 + log x) ≤ F ⌊y⌋₊ ∧
    F ⌊y⌋₊ ≤ y * log y - y + (1 + log x) := by
  have hn : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have hp : 0 < (⌊y⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊y⌋₊ by omega)
  have h := Nat.floor_le (show 0 ≤ y by linarith)
  have ht := Nat.lt_succ_floor y
  rw [Nat.cast_succ] at ht
  have hy' : 0 < y := by linarith
  have hl := log_nonneg hy
  obtain ⟨ha,hb⟩ := F_bounds _ hn
  constructor
  · linarith [log_diff hp hy', log_le_log hy' hyx,
      mul_le_mul_of_nonneg_right ht.le hl]
  · linarith [log_diff hy' hp, log_le_log hp (h.trans hyx),
      mul_le_mul_of_nonneg_right h (log_nonneg (show 1 ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hn))]

private def C : ℝ := log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30

private lemma C_lower : 4 / 5 ≤ C := by
  unfold C
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]

private def D (y : ℝ) : ℝ :=
  F ⌊y⌋₊ - F ⌊y/2⌋₊ - F ⌊y/3⌋₊ - F ⌊y/5⌋₊ + F ⌊y/30⌋₊

private lemma D_bounds {x y : ℝ} (hy : 30 ≤ y) (hyx : y ≤ x) :
    C * y - 5 * (1 + log x) ≤ D y ∧ D y ≤ C * y + 5 * (1 + log x) := by
  have a := estimate (show 1 ≤ y by linarith) hyx
  have b := estimate (show 1 ≤ y/2 by linarith) (show y/2 ≤ x by linarith)
  have c := estimate (show 1 ≤ y/3 by linarith) (show y/3 ≤ x by linarith)
  have d := estimate (show 1 ≤ y/5 by linarith) (show y/5 ≤ x by linarith)
  have e := estimate (show 1 ≤ y/30 by linarith) (show y/30 ≤ x by linarith)
  have hp : y ≠ 0 := by linarith
  simp only [log_div hp (by norm_num : (2:ℝ) ≠ 0), log_div hp (by norm_num : (3:ℝ) ≠ 0),
    log_div hp (by norm_num : (5:ℝ) ≠ 0), log_div hp (by norm_num : (30:ℝ) ≠ 0)] at b c d e
  unfold D C
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2]

private def w (m : ℕ) : ℝ :=
  (m : ℝ) - ↑(m/2) - ↑(m/3) - ↑(m/5) + ↑(m/30)

private lemma weight (m : ℕ) : 0 ≤ w m ∧ w m ≤ 1 := by
  have a : m / 2 + m / 3 + m / 5 ≤ m + m / 30 ∧
      m + m / 30 ≤ m / 2 + m / 3 + m / 5 + 1 := by omega
  have b : (↑(m/2) : ℝ) + ↑(m/3) + ↑(m/5) ≤ (m : ℝ) + ↑(m/30) ∧
      (m : ℝ) + ↑(m/30) ≤ ↑(m/2) + ↑(m/3) + ↑(m/5) + 1 := by exact_mod_cast a
  unfold w
  constructor <;> linarith [b.1,b.2]

private def cut (k m : ℕ) : ℝ := if k ≤ m then 1 else 0

private lemma weight_aux (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ w m + cut 6 m - cut 7 m + cut 10 m := by
  by_cases h : 10 ≤ m
  · simp only [cut, if_pos h, if_pos (show 6 ≤ m by omega), if_pos (show 7 ≤ m by omega)]
    linarith [(weight m).1]
  · interval_cases m <;> norm_num [cut,w]

private lemma D_sum (y : ℝ) :
    D y = ∑ d ∈ Ioc 0 ⌊y⌋₊, Λ d * w (⌊y⌋₊ / d) := by
  unfold D
  simp only [Nat.floor_div_ofNat]
  rw [expansion _ _ (le_refl ⌊y⌋₊), expansion _ _ (Nat.div_le_self ⌊y⌋₊ 2),
      expansion _ _ (Nat.div_le_self ⌊y⌋₊ 3), expansion _ _ (Nat.div_le_self ⌊y⌋₊ 5),
      expansion _ _ (Nat.div_le_self ⌊y⌋₊ 30)]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [w, mul_add, mul_sub, Nat.div_div_eq_div_mul, mul_comm d]

private lemma psi_sum (y : ℝ) (k : ℕ) (hk : 0 < k) :
    ψ (y/k) = ∑ d ∈ Ioc 0 ⌊y⌋₊, Λ d * cut k (⌊y⌋₊ / d) := by
  rw [psi, Nat.floor_div_natCast]
  · have he : Ioc 0 (⌊y⌋₊ / k) = (Ioc 0 ⌊y⌋₊).filter (fun d => k ≤ ⌊y⌋₊ / d) := by
      ext d
      rw [mem_filter, mem_Ioc, mem_Ioc]
      by_cases hd : 0 < d
      · rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hd, mul_comm k]
        exact ⟨fun h => ⟨⟨hd, (Nat.le_mul_of_pos_right d hk).trans h.2⟩,h.2⟩,
          fun h => ⟨hd,h.2⟩⟩
      · simp [hd]
    rw [he, sum_filter]
    simp [cut]

private lemma D_psi (y : ℝ) : D y ≤ ψ y ∧
    ψ y ≤ D y + ψ (y/6) - ψ (y/7) + ψ (y/10) := by
  rw [D_sum]
  constructor
  · unfold psi
    exact sum_le_sum fun d _ => mul_le_of_le_one_right vonMangoldt_nonneg (weight _).2
  · have a := psi_sum y 6 (by decide)
    have b := psi_sum y 7 (by decide)
    have c := psi_sum y 10 (by decide)
    norm_num only [Nat.cast_ofNat] at a b c
    rw [a,b,c, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, psi]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd₁,hd₂⟩ := mem_Ioc.mp hd
    rw [← mul_add, ← mul_sub, ← mul_add]
    exact le_mul_of_one_le_right vonMangoldt_nonneg
      (weight_aux _ ((Nat.le_div_iff_mul_le hd₁).mpr (by simpa using hd₂)))

/- 先对 ψ(y) ≤ D(y) + ψ(y/6) 迭代四次。最外层再使用带有
-ψ(y/7) + ψ(y/10) 的精细估计。 -/
private lemma psi_step {x y : ℝ} (hy : 30 ≤ y) (hyx : y ≤ x) :
    ψ y ≤ C * y + 5 * (1 + log x) + ψ (y/6) := by
  have hm : ψ (y/10) ≤ ψ (y/7) := psi_mono (by linarith)
  linarith only [hm, (D_psi y).2, (D_bounds hy hyx).2]

private lemma psi_four {x t : ℝ} (ht : 6480 ≤ t) (htx : t ≤ x) :
    ψ t ≤ (1 + 1/6 + 1/36 + 1/216) * C * t + 20 * (1 + log x) + 6 * (t/1296) := by
  have a := psi_step (show 30 ≤ t by linarith) htx
  have b := psi_step (show 30 ≤ t/6 by linarith) (show t/6 ≤ x by linarith)
  have c := psi_step (show 30 ≤ t/6/6 by linarith) (show t/6/6 ≤ x by linarith)
  have d := psi_step (show 30 ≤ t/6/6/6 by linarith) (show t/6/6/6 ≤ x by linarith)
  have hp : 0 ≤ t/6/6/6/6 := by linarith
  have hlog : log 4 + 4 ≤ 6 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  have e := (psi_le_const_mul_self hp).trans (mul_le_mul_of_nonneg_right hlog hp)
  linarith only [a,b,c,d,e]

private lemma log_errors {x : ℝ} (hx : 16777216 ≤ x) :
    2 * √x * log x ≤ x / 100 ∧ 1 + log x ≤ x / 100000 := by
  have hx' : 0 ≤ x := by linarith
  have hs : 4096 ≤ √x := by
    rw [Real.le_sqrt (by norm_num) hx']
    norm_num
    exact hx
  have hu : log 4096 < 9 := by
    rw [show (4096:ℝ) = 2 ^ 12 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hr := log_diff (show (0:ℝ) < 4096 by norm_num) (show 0 < √x by linarith)
  rw [log_sqrt hx'] at hr
  have hl : log x ≤ √x / 200 := by linarith
  have hh := Real.sq_sqrt hx'
  constructor
  · linarith only [hh, mul_le_mul_of_nonneg_left hl (sqrt_nonneg x)]
  · linarith only [hx, hl, hh, mul_le_mul_of_nonneg_right hs (sqrt_nonneg x)]

private lemma theta_increase {x : ℝ} (hx : 16777216 ≤ x) :
    θ (5*x/6) < θ x := by
  let y := 5*x/6
  have hy : 64800 ≤ y := by dsimp [y]; linarith
  have hyx : y ≤ x := by dsimp [y]; linarith
  have a := (D_bounds (show 30 ≤ x by linarith) le_rfl).1.trans (D_psi x).1
  have b := (D_bounds (show 30 ≤ y by linarith) hyx).2
  have c := (D_bounds (show 30 ≤ y/7 by linarith) (show y/7 ≤ x by linarith)).1.trans
    (D_psi (y/7)).1
  have d := psi_four (show 6480 ≤ y/6 by linarith) (show y/6 ≤ x by linarith)
  have e := psi_four (show 6480 ≤ y/10 by linarith) (show y/10 ≤ x by linarith)
  have f := (D_psi y).2
  have g := theta_le_psi y
  have h := psi_sub_theta_le (show 1 ≤ x by linarith)
  obtain ⟨u,v⟩ := log_errors hx
  have hc := mul_le_mul_of_nonneg_right C_lower (show 0 ≤ x by linarith)
  dsimp only [y] at b c d e f g
  linarith only [hx,a,b,c,d,e,f,g,h,u,v,hc]

private lemma large (x : ℕ) (hx : 16777216 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ 5 * x ≤ 6 * p ∧ p ≤ x := by
  have h := theta_increase (show 16777216 ≤ (x : ℝ) by exact_mod_cast hx)
  by_contra! hn
  apply h.not_ge
  rw [theta, theta, Nat.floor_natCast]
  apply le_of_eq
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hp,hpx⟩,hpr⟩
    have hlt : 6 * p < 5 * x := by
      by_contra! hc
      exact (hn p hpr hc).not_ge hpx
    refine ⟨⟨hp,Nat.le_floor ?_⟩,hpr⟩
    have : 6 * (p : ℝ) < 5 * x := by exact_mod_cast hlt
    linarith
  · rintro ⟨⟨hp,hpx⟩,hpr⟩
    refine ⟨⟨hp,hpx.trans ?_⟩,hpr⟩
    have hle : 5 * (x : ℝ) / 6 ≤ x := by linarith [(Nat.cast_nonneg (α := ℝ) x)]
    simpa using Nat.floor_mono hle


/- 每个素数 p 覆盖从 p 到 ⌊6p/5⌋ 的全部整数。
下面的 77 个素数从 29 开始覆盖，最后一段与解析估计的适用范围重叠。 -/
private def Covered (a : ℕ) : Prop :=
  ∀ x : ℕ, a ≤ x → ∃ p : ℕ, p.Prime ∧ 5 * x ≤ 6 * p ∧ p ≤ x

private lemma extend {p q : ℕ} (hp : p.Prime) (hq : 5 * (q - 1) ≤ 6 * p)
    (h : Covered q) : Covered p := by
  intro x hx
  by_cases hqx : q ≤ x
  · exact h x hqx
  · exact ⟨p,hp,by omega,hx⟩

private lemma from3713929 : Covered 3713929 := by
  refine extend (q := 4456709) (by norm_num1) (by decide) ?_
  refine extend (q := 5348041) (by norm_num1) (by decide) ?_
  refine extend (q := 6417629) (by norm_num1) (by decide) ?_
  refine extend (q := 7701131) (by norm_num1) (by decide) ?_
  refine extend (q := 9241357) (by norm_num1) (by decide) ?_
  refine extend (q := 11089613) (by norm_num1) (by decide) ?_
  refine extend (q := 13307507) (by norm_num1) (by decide) ?_
  refine extend (q := 15968993) (by norm_num1) (by decide) ?_
  refine extend (q := 16777216) (by norm_num1) (by decide) ?_
  exact large

private lemma from719839 : Covered 719839 := by
  refine extend (q := 863803) (by norm_num1) (by decide) ?_
  refine extend (q := 1036561) (by norm_num1) (by decide) ?_
  refine extend (q := 1243859) (by norm_num1) (by decide) ?_
  refine extend (q := 1492627) (by norm_num1) (by decide) ?_
  refine extend (q := 1791121) (by norm_num1) (by decide) ?_
  refine extend (q := 2149331) (by norm_num1) (by decide) ?_
  refine extend (q := 2579191) (by norm_num1) (by decide) ?_
  refine extend (q := 3094991) (by norm_num1) (by decide) ?_
  refine extend (q := 3713929) (by norm_num1) (by decide) ?_
  exact from3713929

private lemma from139547 : Covered 139547 := by
  refine extend (q := 167449) (by norm_num1) (by decide) ?_
  refine extend (q := 200929) (by norm_num1) (by decide) ?_
  refine extend (q := 241093) (by norm_num1) (by decide) ?_
  refine extend (q := 289309) (by norm_num1) (by decide) ?_
  refine extend (q := 347167) (by norm_num1) (by decide) ?_
  refine extend (q := 416593) (by norm_num1) (by decide) ?_
  refine extend (q := 499903) (by norm_num1) (by decide) ?_
  refine extend (q := 599869) (by norm_num1) (by decide) ?_
  refine extend (q := 719839) (by norm_num1) (by decide) ?_
  exact from719839

private lemma from27059 : Covered 27059 := by
  refine extend (q := 32467) (by norm_num1) (by decide) ?_
  refine extend (q := 38959) (by norm_num1) (by decide) ?_
  refine extend (q := 46751) (by norm_num1) (by decide) ?_
  refine extend (q := 56101) (by norm_num1) (by decide) ?_
  refine extend (q := 67307) (by norm_num1) (by decide) ?_
  refine extend (q := 80761) (by norm_num1) (by decide) ?_
  refine extend (q := 96911) (by norm_num1) (by decide) ?_
  refine extend (q := 116293) (by norm_num1) (by decide) ?_
  refine extend (q := 139547) (by norm_num1) (by decide) ?_
  exact from139547

private lemma from5281 : Covered 5281 := by
  refine extend (q := 6337) (by norm_num1) (by decide) ?_
  refine extend (q := 7603) (by norm_num1) (by decide) ?_
  refine extend (q := 9109) (by norm_num1) (by decide) ?_
  refine extend (q := 10909) (by norm_num1) (by decide) ?_
  refine extend (q := 13063) (by norm_num1) (by decide) ?_
  refine extend (q := 15671) (by norm_num1) (by decide) ?_
  refine extend (q := 18803) (by norm_num1) (by decide) ?_
  refine extend (q := 22549) (by norm_num1) (by decide) ?_
  refine extend (q := 27059) (by norm_num1) (by decide) ?_
  exact from27059

private lemma from1033 : Covered 1033 := by
  refine extend (q := 1237) (by norm_num1) (by decide) ?_
  refine extend (q := 1483) (by norm_num1) (by decide) ?_
  refine extend (q := 1777) (by norm_num1) (by decide) ?_
  refine extend (q := 2131) (by norm_num1) (by decide) ?_
  refine extend (q := 2557) (by norm_num1) (by decide) ?_
  refine extend (q := 3067) (by norm_num1) (by decide) ?_
  refine extend (q := 3677) (by norm_num1) (by decide) ?_
  refine extend (q := 4409) (by norm_num1) (by decide) ?_
  refine extend (q := 5281) (by norm_num1) (by decide) ?_
  exact from5281

private lemma from211 : Covered 211 := by
  refine extend (q := 251) (by norm_num1) (by decide) ?_
  refine extend (q := 293) (by norm_num1) (by decide) ?_
  refine extend (q := 349) (by norm_num1) (by decide) ?_
  refine extend (q := 419) (by norm_num1) (by decide) ?_
  refine extend (q := 503) (by norm_num1) (by decide) ?_
  refine extend (q := 601) (by norm_num1) (by decide) ?_
  refine extend (q := 719) (by norm_num1) (by decide) ?_
  refine extend (q := 863) (by norm_num1) (by decide) ?_
  refine extend (q := 1033) (by norm_num1) (by decide) ?_
  exact from1033

private lemma from53 : Covered 53 := by
  refine extend (q := 61) (by norm_num1) (by decide) ?_
  refine extend (q := 73) (by norm_num1) (by decide) ?_
  refine extend (q := 83) (by norm_num1) (by decide) ?_
  refine extend (q := 97) (by norm_num1) (by decide) ?_
  refine extend (q := 113) (by norm_num1) (by decide) ?_
  refine extend (q := 131) (by norm_num1) (by decide) ?_
  refine extend (q := 157) (by norm_num1) (by decide) ?_
  refine extend (q := 181) (by norm_num1) (by decide) ?_
  refine extend (q := 211) (by norm_num1) (by decide) ?_
  exact from211

private lemma from29 : Covered 29 := by
  refine extend (q := 31) (by norm_num1) (by decide) ?_
  refine extend (q := 37) (by norm_num1) (by decide) ?_
  refine extend (q := 43) (by norm_num1) (by decide) ?_
  refine extend (q := 47) (by norm_num1) (by decide) ?_
  refine extend (q := 53) (by norm_num1) (by decide) ?_
  exact from53

private lemma exception : ¬ ∃ p : ℕ, p.Prime ∧ 5 * 28 ≤ 6 * p ∧ p ≤ 28 := by
  rintro ⟨p,hp,ha,hb⟩
  have hl : 24 ≤ p := by omega
  interval_cases p <;> norm_num at hp

end Nagura

theorem OMA.solution : type_of% @OMA.S_mo_258694_c2.main := by
  intro x₀
  constructor
  · intro h
    by_contra! hlt
    exact Nagura.exception (h 28 hlt)
  · intro h x hx
    exact Nagura.from29 x (by omega)
