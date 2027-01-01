import OMAStatements.S_mo_240052_c2
import Mathlib

open MeasureTheory Set OMA.S_mo_240052_c2

namespace OMA.P_mo_240052_c2

noncomputable def r0 (w : ℝ) : ℝ :=
  14440 + 17290 * w ^ 1 + 10663 * w ^ 2 + 3971 * w ^ 3 + 802 * w ^ 4 + 67 * w ^ 5

lemma r0_pos {w : ℝ} (h1 : -3 ≤ w) (h2 : w ≤ 1) : 0 < r0 w := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → 0 <
      (131/29312) * a * ((a - (11/2) * b) * (a - (11/2) * b)) ^ 2 +
        (1/1024) * a ^ 0 * b ^ 5 +
        (4255/468992) * a ^ 1 * b ^ 4 +
        (2529947/117248) * a ^ 2 * b ^ 3 +
        (6329031/117248) * a ^ 3 * b ^ 2 +
        (4574889/234496) * a ^ 4 * b ^ 1 +
        (10815309/234496) * a ^ 5 * b ^ 0 := by
    intro a b ha hb hab
    rcases ha.lt_or_eq with h | h
    · positivity
    · have hb' : 0 < b := by linarith
      positivity
  have := key (w + 3) (1 - w) (by linarith) (by linarith) (by linarith)
  refine this.trans_eq ?_
  unfold r0
  ring

noncomputable def r1 (w : ℝ) : ℝ :=
  754278 + 1995432 * w ^ 1 + 2048379 * w ^ 2 + 1018959 * w ^ 3 + 246204 * w ^ 4 + 23185 * w ^ 5

lemma r1_pos {w : ℝ} (h1 : -3 ≤ w) (h2 : w ≤ 1) : 0 < r1 w := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → 0 <
      (22003/64) * a * ((a - (147/1024) * b) * (a - (95/128) * b)) ^ 2 +
        (6383/32) * a * ((a - (147/1024) * b) * (a - (927/1024) * b)) ^ 2 +
        (207987/64) * a * ((a - (151/1024) * b) * (a - (343/512) * b)) ^ 2 +
        (275287/128) * a * ((a - (151/1024) * b) * (a - (797/1024) * b)) ^ 2 +
        (181/64) * b * ((a - (151/1024) * b) * (a - (241/256) * b)) ^ 2 +
        (56653559963/4398046511104) * a ^ 0 * b ^ 5 +
        (8925057745933/140737488355328) * a ^ 1 * b ^ 4 +
        (1091204049/8589934592) * a ^ 2 * b ^ 3 +
        (10243141/67108864) * a ^ 3 * b ^ 2 +
        (193/16384) * a ^ 4 * b ^ 1 +
        (45/1024) * a ^ 5 * b ^ 0 := by
    intro a b ha hb hab
    rcases ha.lt_or_eq with h | h
    · positivity
    · have hb' : 0 < b := by linarith
      positivity
  have := key (w + 3) (1 - w) (by linarith) (by linarith) (by linarith)
  refine this.trans_eq ?_
  unfold r1
  ring

noncomputable def r2 (w : ℝ) : ℝ :=
  6126429 + 15266292 * w ^ 1 + 14821911 * w ^ 2 + 7008426 * w ^ 3 + 1617306 * w ^ 4 + 146086 * w ^ 5

lemma r2_pos {w : ℝ} (h1 : -3 ≤ w) (h2 : w ≤ 1) : 0 < r2 w := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → 0 <
      (73099/16) * a * ((a - (113/1024) * b) * (a - (327/512) * b)) ^ 2 +
        (659633/32) * a * ((a - (29/256) * b) * (a - (319/512) * b)) ^ 2 +
        (592419/32) * a * ((a - (29/256) * b) * (a - (671/1024) * b)) ^ 2 +
        (395/32) * b * ((a - (29/256) * b) * (a - (687/1024) * b)) ^ 2 +
        (3787/16) * a * ((a - (29/256) * b) * (a - (703/1024) * b)) ^ 2 +
        (139567001469/2199023255552) * a ^ 0 * b ^ 5 +
        (1394551124347/4398046511104) * a ^ 1 * b ^ 4 +
        (85158755/134217728) * a ^ 2 * b ^ 3 +
        (21572245/33554432) * a ^ 3 * b ^ 2 +
        (4823/16384) * a ^ 4 * b ^ 1 +
        (41/512) * a ^ 5 * b ^ 0 := by
    intro a b ha hb hab
    rcases ha.lt_or_eq with h | h
    · positivity
    · have hb' : 0 < b := by linarith
      positivity
  have := key (w + 3) (1 - w) (by linarith) (by linarith) (by linarith)
  refine this.trans_eq ?_
  unfold r2
  ring

noncomputable def r3 (w : ℝ) : ℝ :=
  329073 + 874558 * w ^ 1 + 900775 * w ^ 2 + 448708 * w ^ 3 + 108372 * w ^ 4 + 10186 * w ^ 5

lemma r3_pos {w : ℝ} (h1 : -3 ≤ w) (h2 : w ≤ 1) : 0 < r3 w := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → 0 <
      (1719/16) * a * ((a - (139/1024) * b) * (a - (741/1024) * b)) ^ 2 +
        (112857/64) * a * ((a - (143/1024) * b) * (a - (703/1024) * b)) ^ 2 +
        (7177/16) * a * ((a - (143/1024) * b) * (a - (817/1024) * b)) ^ 2 +
        (2317/8) * a * ((a - (143/1024) * b) * (a - (969/1024) * b)) ^ 2 +
        (1231/128) * b * ((a - (143/1024) * b) * (a - (247/256) * b)) ^ 2 +
        (113505028193/8796093022208) * a ^ 0 * b ^ 5 +
        (4347966405663/70368744177664) * a ^ 1 * b ^ 4 +
        (2305852383/17179869184) * a ^ 2 * b ^ 3 +
        (4608365/33554432) * a ^ 3 * b ^ 2 +
        (399/16384) * a ^ 4 * b ^ 1 +
        (5/128) * a ^ 5 * b ^ 0 := by
    intro a b ha hb hab
    rcases ha.lt_or_eq with h | h
    · positivity
    · have hb' : 0 < b := by linarith
      positivity
  have := key (w + 3) (1 - w) (by linarith) (by linarith) (by linarith)
  refine this.trans_eq ?_
  unfold r3
  ring

noncomputable def r4 (w : ℝ) : ℝ :=
  1974293 + (-2697282) * w ^ 1 + (-1656848) * w ^ 2 + 1490580 * w ^ 3 + 1045563 * w ^ 4 + 162960 * w ^ 5

lemma r4_pos {w : ℝ} (h1 : -3 ≤ w) (h2 : w ≤ 1) : 0 < r4 w := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → 0 <
      (7903/16448) * a * ((a - (143/1024) * b) * (a - (16127/1024) * b)) ^ 2 +
        (828853/3264) * a * ((a - (143/1024) * b) * (a - (19059/1024) * b)) ^ 2 +
        (1013087/33024) * a * ((a - (143/1024) * b) * (a - (2871/128) * b)) ^ 2 +
        (95/5728) * b * ((a - (147/1024) * b) * (a - (19059/1024) * b)) ^ 2 +
        (160267/6016) * a * ((a - (147/1024) * b) * (a - (4887/256) * b)) ^ 2 +
        (299876536639985/6298002603900928) * a ^ 0 * b ^ 5 +
        (13063159566977072262931/55609782193791615107072) * a ^ 1 * b ^ 4 +
        (3233392039401573489/6788303490453078016) * a ^ 2 * b ^ 3 +
        (637224436174289675/1272806904459952128) * a ^ 3 * b ^ 2 +
        (145661135915267/621487746318336) * a ^ 4 * b ^ 1 +
        (644098769/13562494464) * a ^ 5 * b ^ 0 := by
    intro a b ha hb hab
    rcases ha.lt_or_eq with h | h
    · positivity
    · have hb' : 0 < b := by linarith
      positivity
  have := key (w + 3) (1 - w) (by linarith) (by linarith) (by linarith)
  refine this.trans_eq ?_
  unfold r4
  ring

noncomputable def r5 (w : ℝ) : ℝ :=
  825 + (-2164) * w ^ 1 + 660 * w ^ 2 + 3450 * w ^ 3 + 1773 * w ^ 4 + 262 * w ^ 5

lemma r5_pos {w : ℝ} (h1 : -3 ≤ w) (h2 : w ≤ 1) : 0 < r5 w := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → 0 <
      (13/64) * a * ((a - (1/4) * b) * (a - (1/2) * b)) ^ 2 +
        (1987/896) * a * ((a - (1/4) * b) * (a - (13/4) * b)) ^ 2 +
        (15/1088) * a * ((a - (3/4) * b) * (a - (23/4) * b)) ^ 2 +
        (871/2624) * a * ((a - (41/256) * b) * (a - (6229/1024) * b)) ^ 2 +
        (1609/864) * a * ((a - (57/256) * b) * (a - (3539/512) * b)) ^ 2 +
        (27/512) * a ^ 0 * b ^ 5 +
        (419571305657093/1570102604464128) * a ^ 1 * b ^ 4 +
        (672340581067/1314259992576) * a ^ 2 * b ^ 3 +
        (4925074415269/8840451981312) * a ^ 3 * b ^ 2 +
        (147619481/616660992) * a ^ 4 * b ^ 1 +
        (4357715/67447296) * a ^ 5 * b ^ 0 := by
    intro a b ha hb hab
    rcases ha.lt_or_eq with h | h
    · positivity
    · have hb' : 0 < b := by linarith
      positivity
  have := key (w + 3) (1 - w) (by linarith) (by linarith) (by linarith)
  refine this.trans_eq ?_
  unfold r5
  ring

noncomputable def r6 (w : ℝ) : ℝ :=
  1710 + 936 * w ^ 1 + (-101) * w ^ 2 + (-171) * w ^ 3 + (-60) * w ^ 4 + (-10) * w ^ 5

lemma r6_pos {w : ℝ} (h1 : -3 ≤ w) (h2 : w ≤ 1) : 0 < r6 w := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → 0 <
      (319/224) * a * ((a - (1/4) * b) * (a - 2 * b)) ^ 2 +
        (413/512) * a * ((a - (1/4) * b) * (a - (9/4) * b)) ^ 2 +
        (1241/128) * b * ((a - (85/512) * b) * (a - (791/1024) * b)) ^ 2 +
        (574756282015/35184372088832) * a ^ 0 * b ^ 5 +
        (19674144237/240518168576) * a ^ 1 * b ^ 4 +
        (148592861/939524096) * a ^ 2 * b ^ 3 +
        (4776479/458752) * a ^ 3 * b ^ 2 +
        (43961/3584) * a ^ 4 * b ^ 1 +
        (69/3584) * a ^ 5 * b ^ 0 := by
    intro a b ha hb hab
    rcases ha.lt_or_eq with h | h
    · positivity
    · have hb' : 0 < b := by linarith
      positivity
  have := key (w + 3) (1 - w) (by linarith) (by linarith) (by linarith)
  refine this.trans_eq ?_
  unfold r6
  ring

noncomputable def r7 (w : ℝ) : ℝ :=
  60 + (-38) * w ^ 1 + 1 * w ^ 2 + 1 * w ^ 3 + 0 * w ^ 4 + 0 * w ^ 5

lemma r7_pos {w : ℝ} (h1 : -3 ≤ w) (h2 : w ≤ 1) : 0 < r7 w := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → 0 <
      (1/8) * b * ((a - (1/4) * b) * (a - (1/4) * b)) ^ 2 +
        (311/2048) * a ^ 0 * b ^ 5 +
        (45/64) * a ^ 1 * b ^ 4 +
        (139/128) * a ^ 2 * b ^ 3 +
        (15/16) * a ^ 3 * b ^ 2 +
        (31/256) * a ^ 4 * b ^ 1 +
        (3/128) * a ^ 5 * b ^ 0 := by
    intro a b ha hb hab
    rcases ha.lt_or_eq with h | h
    · positivity
    · have hb' : 0 < b := by linarith
      positivity
  have := key (w + 3) (1 - w) (by linarith) (by linarith) (by linarith)
  refine this.trans_eq ?_
  unfold r7
  ring

/-- The weight, in terms of `w = 4 cos² x - 3` and `t`. -/
noncomputable def Psi (w t : ℝ) : ℝ :=
    t ^ 0 * (2 - t) ^ 7 * r0 w +
    t ^ 1 * (2 - t) ^ 6 * r1 w +
    t ^ 2 * (2 - t) ^ 5 * r2 w +
    t ^ 3 * (2 - t) ^ 4 * r3 w +
    t ^ 4 * (2 - t) ^ 3 * r4 w +
    t ^ 5 * (2 - t) ^ 2 * r5 w +
    t ^ 6 * (2 - t) ^ 1 * r6 w +
    t ^ 7 * (2 - t) ^ 0 * r7 w

lemma Psi_pos {w t : ℝ} (h1 : -3 ≤ w) (h2 : w ≤ 1) (h3 : 0 ≤ t) (h4 : t ≤ 2) : 0 < Psi w t := by
  have p0 := r0_pos h1 h2
  have p1 := r1_pos h1 h2
  have p2 := r2_pos h1 h2
  have p3 := r3_pos h1 h2
  have p4 := r4_pos h1 h2
  have p5 := r5_pos h1 h2
  have p6 := r6_pos h1 h2
  have p7 := r7_pos h1 h2
  have h5 : 0 ≤ 2 - t := by linarith
  unfold Psi
  rcases h3.lt_or_eq with h | h
  · positivity
  · have h6 : 0 < 2 - t := by linarith
    positivity

noncomputable def psi (x t : ℝ) : ℝ := Psi (4 * Real.cos x ^ 2 - 3) t

lemma psi_cont : Continuous (fun p : ℝ × ℝ => psi p.1 p.2) := by
  unfold psi Psi r0 r1 r2 r3 r4 r5 r6 r7
  fun_prop

lemma psi_pos (x : ℝ) {t : ℝ} (h3 : 0 ≤ t) (h4 : t ≤ 2) : 0 < psi x t := by
  apply Psi_pos _ _ h3 h4
  · nlinarith [sq_nonneg (Real.cos x)]
  · nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]

/-- The time factor `a(t)` of one mode. -/
noncomputable def PP (c1 c2 c3 c4 c5 c6 t : ℝ) : ℝ :=
  c1 * t * (2 - t) ^ 6 + c2 * t ^ 2 * (2 - t) ^ 5 + c3 * t ^ 3 * (2 - t) ^ 4 +
    c4 * t ^ 4 * (2 - t) ^ 3 + c5 * t ^ 5 * (2 - t) ^ 2 + c6 * t ^ 6 * (2 - t)

/-- `2 (a' + j² a)`. -/
noncomputable def BB (c1 c2 c3 c4 c5 c6 j t : ℝ) : ℝ :=
  2 * (c1 * ((2 - t) ^ 6 - 6 * t * (2 - t) ^ 5) +
    c2 * (2 * t * (2 - t) ^ 5 - 5 * t ^ 2 * (2 - t) ^ 4) +
    c3 * (3 * t ^ 2 * (2 - t) ^ 4 - 4 * t ^ 3 * (2 - t) ^ 3) +
    c4 * (4 * t ^ 3 * (2 - t) ^ 3 - 3 * t ^ 4 * (2 - t) ^ 2) +
    c5 * (5 * t ^ 4 * (2 - t) ^ 2 - 2 * t ^ 5 * (2 - t)) +
    c6 * (6 * t ^ 5 * (2 - t) - t ^ 6) + j ^ 2 * PP c1 c2 c3 c4 c5 c6 t)

lemma BB_cont (c1 c2 c3 c4 c5 c6 j : ℝ) : Continuous (BB c1 c2 c3 c4 c5 c6 j) := by
  unfold BB PP
  fun_prop

lemma BB_int (c1 c2 c3 c4 c5 c6 j : ℝ) :
    ∫ t in (0 : ℝ)..2, BB c1 c2 c3 c4 c5 c6 j t * Real.exp (-(j ^ 2) * (2 - t)) = 0 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 2, HasDerivAt
      (fun t => 2 * PP c1 c2 c3 c4 c5 c6 t * Real.exp (-(j ^ 2) * (2 - t)))
      (BB c1 c2 c3 c4 c5 c6 j t * Real.exp (-(j ^ 2) * (2 - t))) t := by
    intro t _
    have h0 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
    have h1 : HasDerivAt (fun t : ℝ => 2 - t) (-1) t := by simpa using h0.const_sub 2
    have he := (h1.const_mul (-(j ^ 2))).exp
    have hp := ((((((h0.const_mul c1).mul (h1.pow 6)).add
      (((h0.pow 2).const_mul c2).mul (h1.pow 5))).add
      (((h0.pow 3).const_mul c3).mul (h1.pow 4))).add
      (((h0.pow 4).const_mul c4).mul (h1.pow 3))).add
      (((h0.pow 5).const_mul c5).mul (h1.pow 2))).add
      (((h0.pow 6).const_mul c6).mul h1)
    have := (hp.const_mul 2).mul he
    refine this.congr_deriv ?_
    simp only [BB, PP, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((BB_cont _ _ _ _ _ _ _).mul (by fun_prop)).intervalIntegrable _ _)]
  simp [PP]

def cf : Fin 7 → Fin 6 → ℝ :=
  ![![-1167, 27276, 150843, 2709, 1169, 288],
    ![969, 77601, 30283, -13279, -1855, -157],
    ![3522, 37786, 5024, 11356, 647, 28],
    ![2091, 18533, 1902, 2410, 74, 4],
    ![968, 7877, 759, -2329, -43, -1],
    ![333, 2494, 212, -388, -5, 0],
    ![67, 437, 31, 481, 5, 0]]

def jj : Fin 7 → ℝ := ![1, 3, 5, 7, 9, 11, 13]

noncomputable def Bf (i : Fin 7) (t : ℝ) : ℝ :=
  BB (cf i 0) (cf i 1) (cf i 2) (cf i 3) (cf i 4) (cf i 5) (jj i) t

lemma sin_rec (x j k l : ℝ) (hk : k = j + 2) (hl : j = l + 2) : Real.sin (k * x) =
    (4 * Real.cos x ^ 2 - 2) * Real.sin (j * x) - Real.sin (l * x) := by
  have h1 : k * x = j * x + 2 * x := by rw [hk]; ring
  have h2 : l * x = j * x - 2 * x := by rw [hl]; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub, Real.cos_two_mul]
  ring

noncomputable def ff (x : ℝ) : ℝ := Real.sin x * (4 * Real.cos x ^ 2 - 3)

lemma identity (x t : ℝ) : ff x * psi x t = ∑ i, Real.sin (jj i * x) * Bf i t := by
  have s1 : Real.sin (1 * x) = Real.sin x := by rw [one_mul]
  have sm : Real.sin (-1 * x) = -Real.sin x := by rw [neg_one_mul, Real.sin_neg]
  have s3 := sin_rec x 1 3 (-1) (by norm_num) (by norm_num)
  have s5 := sin_rec x 3 5 1 (by norm_num) (by norm_num)
  have s7 := sin_rec x 5 7 3 (by norm_num) (by norm_num)
  have s9 := sin_rec x 7 9 5 (by norm_num) (by norm_num)
  have s11 := sin_rec x 9 11 7 (by norm_num) (by norm_num)
  have s13 := sin_rec x 11 13 9 (by norm_num) (by norm_num)
  have e0 : Bf 0 t = BB (-1167) (27276) (150843) (2709) (1169) (288) 1 t := rfl
  have e1 : Bf 1 t = BB (969) (77601) (30283) (-13279) (-1855) (-157) 3 t := rfl
  have e2 : Bf 2 t = BB (3522) (37786) (5024) (11356) (647) (28) 5 t := rfl
  have e3 : Bf 3 t = BB (2091) (18533) (1902) (2410) (74) (4) 7 t := rfl
  have e4 : Bf 4 t = BB (968) (7877) (759) (-2329) (-43) (-1) 9 t := rfl
  have e5 : Bf 5 t = BB (333) (2494) (212) (-388) (-5) (0) 11 t := rfl
  have e6 : Bf 6 t = BB (67) (437) (31) (481) (5) (0) 13 t := rfl
  have j0 : jj 0 = 1 := rfl
  have j1 : jj 1 = 3 := rfl
  have j2 : jj 2 = 5 := rfl
  have j3 : jj 3 = 7 := rfl
  have j4 : jj 4 = 9 := rfl
  have j5 : jj 5 = 11 := rfl
  have j6 : jj 6 = 13 := rfl
  rw [Fin.sum_univ_seven, e0, e1, e2, e3, e4, e5, e6, j0, j1, j2, j3, j4, j5, j6,
    s13, s11, s9, s7, s5, s3, s1, sm]
  obtain ⟨w, hw⟩ : ∃ w, w = 4 * Real.cos x ^ 2 - 3 := ⟨_, rfl⟩
  have hw2 : 4 * Real.cos x ^ 2 - 2 = w + 1 := by rw [hw]; ring
  rw [hw2]
  unfold ff psi
  rw [← hw]
  unfold Psi r0 r1 r2 r3 r4 r5 r6 r7 BB PP
  ring

lemma sin_jj (i : Fin 7) : Real.sin (jj i * Real.pi) = 0 := by
  have h : ∃ n : ℕ, jj i = n := by
    fin_cases i
    exacts [⟨1, by simp [jj]⟩, ⟨3, by simp [jj]⟩, ⟨5, by simp [jj]⟩, ⟨7, by simp [jj]⟩,
      ⟨9, by simp [jj]⟩, ⟨11, by simp [jj]⟩, ⟨13, by simp [jj]⟩]
  obtain ⟨n, hn⟩ := h
  rw [hn]
  exact Real.sin_nat_mul_pi n

lemma int_Ioo (g : ℝ → ℝ) :
    ∫ x in Ioo 0 Real.pi, g x = ∫ x in (0 : ℝ)..Real.pi, g x := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

/-- Green's formula: sines and eigenfunctions with different eigenvalues are orthogonal. -/
lemma green {lam j : ℝ} {φ : ℝ → ℝ} (h : IsDirichletEigenpair lam φ)
    (hj : Real.sin (j * Real.pi) = 0) :
    (j ^ 2 - lam) * ∫ x in (0 : ℝ)..Real.pi, Real.sin (j * x) * φ x = 0 := by
  obtain ⟨h0, h1, hc, dφ, hdc, hd, hdd⟩ := h
  have cs : Continuous fun x : ℝ => Real.sin (j * x) := by fun_prop
  have cc : Continuous fun x : ℝ => Real.cos (j * x) := by fun_prop
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    (f := fun x => Real.sin (j * x) * dφ x - j * Real.cos (j * x) * φ x)
    (f' := fun x => (j ^ 2 - lam) * (Real.sin (j * x) * φ x))
    ((cs.continuousOn.mul hdc).sub ((cc.continuousOn.const_mul j).mul hc))
    (by
      intro x hx
      have hl : HasDerivAt (fun x : ℝ => j * x) j x := by
        simpa using (hasDerivAt_id x).const_mul j
      have := (hl.sin.mul (hdd x hx)).sub ((hl.cos.const_mul j).mul (hd x hx))
      refine this.congr_deriv ?_
      ring)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le Real.pi_pos.le]
      exact continuousOn_const.mul (cs.continuousOn.mul hc)))
  rw [← intervalIntegral.integral_const_mul, hF]
  simp [h0, h1, hj]

lemma f_coeff (lam x : ℝ) : ff x * coeff psi 2 lam x =
    ∑ i, Real.sin (jj i * x) * ∫ t in (0 : ℝ)..2, Bf i t * Real.exp (-lam * (2 - t)) := by
  unfold coeff
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← mul_assoc, identity, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    have := BB_cont (cf i 0) (cf i 1) (cf i 2) (cf i 3) (cf i 4) (cf i 5) (jj i)
    exact (continuous_const.mul (this.mul (by fun_prop))).intervalIntegrable _ _

lemma orth {lam : ℝ} {φ : ℝ → ℝ} (h : IsDirichletEigenpair lam φ) :
    ∫ x in Ioo 0 Real.pi, ff x * coeff psi 2 lam x * φ x = 0 := by
  rw [int_Ioo]
  simp_rw [f_coeff, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have e : ∀ x, Real.sin (jj i * x) * (∫ t in (0 : ℝ)..2, Bf i t * Real.exp (-lam * (2 - t)))
        * φ x = (∫ t in (0 : ℝ)..2, Bf i t * Real.exp (-lam * (2 - t))) *
          (Real.sin (jj i * x) * φ x) := fun x => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul]
    rcases mul_eq_zero.1 (green h (sin_jj i)) with h1 | h1
    · have : lam = jj i ^ 2 := by linarith
      rw [this]
      have := BB_int (cf i 0) (cf i 1) (cf i 2) (cf i 3) (cf i 4) (cf i 5) (jj i)
      unfold Bf
      rw [this, zero_mul]
    · rw [h1, mul_zero]
  · intro i _
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Real.pi_pos.le]
    exact (Continuous.continuousOn (by fun_prop)).mul h.2.2.1

lemma memLp_of_cont {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 Real.pi)) :
    MemLp g 2 (volume.restrict (Ioo 0 Real.pi)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

lemma coeff_cont (lam : ℝ) : Continuous (coeff psi 2 lam) := by
  unfold coeff
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact psi_cont.mul (by fun_prop)

lemma ff_cont : Continuous ff := by
  unfold ff
  fun_prop

lemma ff_ne : ¬ (ff =ᵐ[volume.restrict (Ioo 0 Real.pi)] 0) := by
  intro h
  have h1 : EqOn ff 0 (Ioo 0 Real.pi) :=
    Measure.eqOn_open_of_ae_eq h isOpen_Ioo ff_cont.continuousOn continuousOn_const
  have h2 := h1 (show Real.pi / 2 ∈ Ioo 0 Real.pi from
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  simp [ff] at h2

lemma not_dense (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (h : ∀ n, IsDirichletEigenpair (lam n) (φ n)) :
    ∃ G : ℕ → Lp ℝ 2 (volume.restrict (Ioo 0 Real.pi)),
      (∀ n, G n =ᵐ[volume.restrict (Ioo 0 Real.pi)] fun x => coeff psi 2 (lam n) x * φ n x) ∧
      ¬ Dense (Submodule.span ℝ (range G) :
        Set (Lp ℝ 2 (volume.restrict (Ioo 0 Real.pi)))) := by
  have hm : ∀ n, MemLp (fun x => coeff psi 2 (lam n) x * φ n x) 2
      (volume.restrict (Ioo 0 Real.pi)) := fun n =>
    memLp_of_cont ((coeff_cont _).continuousOn.mul (h n).2.2.1)
  have hf : MemLp ff 2 (volume.restrict (Ioo 0 Real.pi)) := memLp_of_cont ff_cont.continuousOn
  refine ⟨fun n => (hm n).toLp _, fun n => (hm n).coeFn_toLp, fun hd => ?_⟩
  have hz : hf.toLp ff = 0 := by
    suffices key : ∀ v ∈ Submodule.span ℝ (range fun n => (hm n).toLp _),
        inner ℝ (hf.toLp ff) v = 0 from
      hd.eq_zero_of_inner_left (𝕜 := ℝ) key
    intro v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      rw [L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) (orth (h n))
      filter_upwards [hf.coeFn_toLp, (hm n).coeFn_toLp] with x h1 h2
      rw [h1, h2]
      simp
      ring
    | zero => exact inner_zero_right _
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  apply ff_ne
  have h3 := hf.coeFn_toLp
  rw [hz] at h3
  exact h3.symm.trans (Lp.coeFn_zero _ _ _)

lemma cos_int (k : ℤ) : ∫ x in (0 : ℝ)..Real.pi, Real.cos (k * x) =
    if k = 0 then Real.pi else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk', integral_cos]
    simp [Real.sin_int_mul_pi]

lemma sine_system : IsOrthonormalEigensystem (fun n => ((n : ℝ) + 1) ^ 2)
    (fun n x => Real.sqrt (2 / Real.pi) * Real.sin (((n : ℝ) + 1) * x)) := by
  constructor
  · intro n
    have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((n : ℝ) + 1) * x) ((n : ℝ) + 1) x := fun x => by
      simpa using (hasDerivAt_id x).const_mul ((n : ℝ) + 1)
    refine ⟨by simp, ?_, Continuous.continuousOn (by fun_prop),
      fun x => Real.sqrt (2 / Real.pi) * (Real.cos (((n : ℝ) + 1) * x) * ((n : ℝ) + 1)),
      Continuous.continuousOn (by fun_prop), fun x _ => (hl x).sin.const_mul _, fun x _ => ?_⟩
    · have := Real.sin_nat_mul_pi (n + 1)
      push_cast at this
      simp only [this, mul_zero]
    · refine (((hl x).cos.mul_const ((n : ℝ) + 1)).const_mul _).congr_deriv ?_
      ring
  · intro m n
    rw [int_Ioo]
    have hs : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have e : ∀ x : ℝ, Real.sqrt (2 / Real.pi) * Real.sin (((m : ℝ) + 1) * x) *
        (Real.sqrt (2 / Real.pi) * Real.sin (((n : ℝ) + 1) * x)) =
        1 / Real.pi * (Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * x) -
          Real.cos ((((m : ℤ) + n + 2 : ℤ) : ℝ) * x)) := by
      intro x
      have h1 : (((m : ℤ) - n : ℤ) : ℝ) * x = ((m : ℝ) + 1) * x - ((n : ℝ) + 1) * x := by
        push_cast
        ring
      have h2 : (((m : ℤ) + n + 2 : ℤ) : ℝ) * x = ((m : ℝ) + 1) * x + ((n : ℝ) + 1) * x := by
        push_cast
        ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      calc _ = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
            (Real.sin (((m : ℝ) + 1) * x) * Real.sin (((n : ℝ) + 1) * x)) := by ring
        _ = _ := by rw [hs]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), cos_int, cos_int]
    have h3 : ¬ ((m : ℤ) + n + 2 = 0) := by omega
    have h4 : ((m : ℤ) - n = 0) ↔ m = n := by omega
    simp only [h3, h4, if_false, sub_zero]
    split_ifs
    · field_simp
    · simp

end OMA.P_mo_240052_c2

theorem OMA.solution : type_of% @OMA.S_mo_240052_c2.main := by
  refine ⟨2, two_pos, OMA.P_mo_240052_c2.psi, OMA.P_mo_240052_c2.psi_cont.continuousOn,
    fun x _ t ht => OMA.P_mo_240052_c2.psi_pos x ht.1 ht.2,
    ⟨OMA.P_mo_240052_c2.ff, fun k => ?_,
      OMA.P_mo_240052_c2.memLp_of_cont OMA.P_mo_240052_c2.ff_cont.continuousOn,
      OMA.P_mo_240052_c2.ff_ne, fun _ _ h => OMA.P_mo_240052_c2.orth h⟩,
    fun lam φ h => OMA.P_mo_240052_c2.not_dense lam φ h.1, OMA.P_mo_240052_c2.sine_system⟩
  unfold OMA.P_mo_240052_c2.ff
  fun_prop
