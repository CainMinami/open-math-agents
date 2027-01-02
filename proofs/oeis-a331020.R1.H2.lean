import OMAReductions.R_oeis_a331020_R1

/-!
For each interval starting at a, use a tangent to log at
b = 59874 * (101 / 100)^j. If K bounds the prime count throughout the
interval and K ≤ b, then K times the tangent minus 11 K / 10 grows
at slope at most one, so a single inequality at a suffices.

Following the tangent and coprimality method of the parent reduction
by @survexman, we count odd candidates after the two primes below four.
Each grid entry gives a half-length and the tangent index j. Counts
and integer inequalities are checked in the kernel. The first intervals
only establish the initial count up to the requested lower endpoint.
-/

private theorem log_anchor : Real.log 59874 ≤ 11 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h : Real.exp 11 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h]
  exact le_trans (b := (2.7182818283 : ℝ) ^ 11) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _)

private theorem log_increment : Real.log (101 / 100) ≤ 99504 / 10000000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem block_bound (n a K j : ℕ) (ha : 0 < a) (han : a ≤ n)
    (hp : Nat.primeCounting n ≤ K) (hb : K * 100 ^ j ≤ 59874 * 101 ^ j)
    (ht : K * ((89000000 + j * 99504) * (59874 * 101 ^ j) + a * 100 ^ j * 10000000) ≤
      a * (59874 * 101 ^ j) * 10000000) :
    (Nat.primeCounting n : ℝ) * (Real.log n - 11 / 10) ≤ n := by
  let U : ℝ := 59874 * 101 ^ j
  let V : ℝ := 100 ^ j
  let A : ℝ := 89000000 + (j : ℝ) * 99504
  have hu : 0 < U := by unfold U; positivity
  have hv : 0 < V := by unfold V; positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast ha.trans_le han
  have hb' : (K : ℝ) * V ≤ U := by
    unfold U V
    exact_mod_cast hb
  have ht' : (K : ℝ) * (A * U + a * V * 10000000) ≤ a * U * 10000000 := by
    unfold U V A
    exact_mod_cast ht
  have hbLog : Real.log (U / V) ≤ 11 + (j : ℝ) * (99504 / 10000000) := by
    rw [show U / V = 59874 * ((101 : ℝ) / 100) ^ j by rw [div_pow, ← mul_div_assoc],
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    exact add_le_add log_anchor (mul_le_mul_of_nonneg_left log_increment (by positivity))
  have hlog : Real.log n - 11 / 10 ≤ A / 10000000 + n * V / U := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn (div_pos hu hv))
    rw [Real.log_div hn.ne' (div_pos hu hv).ne', div_div_eq_mul_div] at h
    unfold A
    linarith
  have hdiff : (0 : ℝ) ≤ (n : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast han)
  calc
    _ ≤ (Nat.primeCounting n : ℝ) * (A / 10000000 + n * V / U) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ K * (A / 10000000 + n * V / U) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by unfold A; positivity)
    _ ≤ (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hb' hdiff
      field_simp
      linarith


private def wheel : ℕ := 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407004895703510

private def hit (m : ℕ) : Bool :=
  if m ≤ 600 then decide (Nat.Prime m) else Nat.gcd m wheel == 1

private def oddCount (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => oddCount a n + (if hit (a + 2 * n + 1) then 1 else 0)

private def checkBlock (a K j : ℕ) : Bool :=
  let B := 59874 * 101 ^ j
  let D := 100 ^ j
  decide (K * D ≤ B ∧
    K * ((89000000 + j * 99504) * B + a * D * 10000000) ≤ a * B * 10000000)

private def checkRun : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], a, count, stop, goal => decide (a = stop ∧ count = goal)
  | (len, j) :: rest, a, count, stop, goal =>
    let K := count + oddCount a len
    let b := a + 2 * len
    if b ≤ 60184 then checkRun rest b K stop goal
    else if checkBlock a K j then checkRun rest b K stop goal else false

-- For an upper bound it suffices to ensure that every prime is counted.
private theorem prime_hit {m : ℕ} (hm : m.Prime) : hit m = true := by
  unfold hit
  split
  · exact decide_eq_true hm
  · rename_i h
    rw [beq_iff_eq]
    apply hm.coprime_iff_not_dvd.mpr
    intro hd
    let ps : List ℕ :=
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
       53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
       127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
       199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
       283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
       383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
       467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
       577, 587, 593, 599]
    have hw : wheel = ps.prod := by decide +kernel
    have hs : ∀ q ∈ ps, 0 < q ∧ q ≤ 600 := by decide +kernel
    rw [hw] at hd
    obtain ⟨q, hq, hmdiv⟩ := (Nat.prime_iff.mp hm).dvd_prod_iff.mp hd
    exact h ((Nat.le_of_dvd (hs q hq).1 hmdiv).trans (hs q hq).2)

private theorem count_bound (a len : ℕ) (ha : 4 ≤ a) (he : a % 2 = 0) :
    Nat.count Nat.Prime (a + 2 * len) ≤ Nat.count Nat.Prime a + oddCount a len := by
  induction len with
  | zero => simp [oddCount]
  | succ k ih =>
    have hc : ¬ (a + 2 * k).Prime := by
      intro h
      have := h.eq_two_or_odd
      omega
    rw [show a + 2 * (k + 1) = a + 2 * k + 1 + 1 by omega,
      Nat.count_succ, Nat.count_succ, if_neg hc, Nat.add_zero]
    change _ ≤ Nat.count Nat.Prime a +
      (oddCount a k + if hit (a + 2 * k + 1) then 1 else 0)
    rw [← Nat.add_assoc]
    apply Nat.add_le_add ih
    by_cases hp : (a + 2 * k + 1).Prime
    · rw [if_pos hp, if_pos (prime_hit hp)]
    · rw [if_neg hp]
      exact Nat.zero_le _

private def Covered (a c : ℕ) : Prop :=
  4 ≤ a ∧ a % 2 = 0 ∧ Nat.count Nat.Prime a ≤ c ∧
  ∀ n : ℕ, 60184 ≤ n → n < a → (Nat.primeCounting n : ℝ) * (Real.log n - 11 / 10) ≤ n

private theorem extend {xs : List (ℕ × ℕ)} {a c stop goal : ℕ}
    (ok : checkRun xs a c stop goal = true) (prev : Covered a c) : Covered stop goal := by
  induction xs generalizing a c with
  | nil =>
    simp only [checkRun, decide_eq_true_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact prev
  | cons pair rest ih =>
    obtain ⟨len, j⟩ := pair
    let b := a + 2 * len
    let K := c + oddCount a len
    have step : (b ≤ 60184 ∨ checkBlock a K j = true) ∧ checkRun rest b K stop goal = true := by
      change (if b ≤ 60184 then checkRun rest b K stop goal
        else if checkBlock a K j then checkRun rest b K stop goal else false) = true at ok
      split at ok
      · exact ⟨Or.inl (by assumption), ok⟩
      · split at ok
        · exact ⟨Or.inr (by assumption), ok⟩
        · contradiction
    apply ih step.2
    obtain ⟨ha, he, hc, early⟩ := prev
    have hcount : Nat.count Nat.Prime b ≤ K :=
      (count_bound a len ha he).trans (Nat.add_le_add_right hc _)
    refine ⟨by unfold b; omega, by unfold b; omega, hcount, ?_⟩
    intro n hn hn'
    by_cases h : n < a
    · exact early n hn h
    have test := step.1.resolve_left (by omega)
    simp only [checkBlock, decide_eq_true_eq] at test
    have hpi : Nat.primeCounting n ≤ K :=
      (Nat.count_monotone Nat.Prime (show n + 1 ≤ b from hn')).trans hcount
    exact block_bound n a K j (by omega) (by omega) hpi test.1 test.2

private theorem start : Covered 4 2 := by
  exact ⟨by decide, by decide, by decide, fun n hn hn' => by omega⟩

private def grid1 : List (ℕ × ℕ) :=
  [(800, 0), (800, 0), (800, 0), (800, 0), (800, 0), (800, 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed1 : checkRun grid1 4 2 9604 1185 = true := by
  decide +kernel

private def grid2 : List (ℕ × ℕ) :=
  [(800, 0), (800, 0), (800, 0), (800, 0), (800, 0), (800, 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed2 : checkRun grid2 9604 1185 19204 2176 = true := by
  decide +kernel

private def grid3 : List (ℕ × ℕ) :=
  [(800, 0), (800, 0), (800, 0), (800, 0), (800, 0), (800, 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed3 : checkRun grid3 19204 2176 28804 3136 = true := by
  decide +kernel

private def grid4 : List (ℕ × ℕ) :=
  [(800, 0), (800, 0), (800, 0), (800, 0), (800, 0), (800, 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed4 : checkRun grid4 28804 3136 38404 4052 = true := by
  decide +kernel

private def grid5 : List (ℕ × ℕ) :=
  [(800, 0), (800, 0), (800, 0), (800, 0), (800, 0), (800, 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed5 : checkRun grid5 38404 4052 48004 4946 = true := by
  decide +kernel

private def grid6 : List (ℕ × ℕ) :=
  [(800, 0), (800, 0), (800, 0), (800, 0), (800, 0), (800, 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed6 : checkRun grid6 48004 4946 57604 5836 = true := by
  decide +kernel

private def grid7 : List (ℕ × ℕ) :=
  [(800, 0), (490, 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed7 : checkRun grid7 57604 5836 60184 6076 = true := by
  decide +kernel

private def grid8 : List (ℕ × ℕ) :=
  [(12, 1), (7, 1), (14, 1), (10, 1), (9, 1), (14, 1), (13, 1), (15, 1), (20, 1),
   (18, 1), (24, 1), (46, 1), (29, 1), (21, 1), (22, 1), (15, 1), (15, 1), (33, 2),
   (27, 2), (15, 2), (9, 2), (23, 2), (22, 2), (35, 2), (45, 2), (61, 2), (65, 2),
   (45, 3), (42, 3), (25, 3), (32, 3), (43, 3), (56, 3), (45, 3), (46, 4), (38, 4),
   (48, 4), (57, 4), (61, 4), (57, 4), (60, 5), (74, 5), (73, 5), (90, 5), (75, 6),
   (65, 6), (51, 6), (37, 6), (35, 6), (25, 6), (20, 6), (25, 6), (47, 7), (42, 7),
   (49, 7), (57, 7), (74, 7), (85, 7), (95, 8), (100, 8), (81, 8), (92, 9), (91, 9),
   (74, 9), (70, 9), (65, 10), (63, 10), (78, 10), (96, 10), (85, 10), (95, 11), (84, 11),
   (90, 11), (75, 12), (72, 12), (63, 12), (70, 12), (54, 12), (62, 13), (55, 13), (60, 13),
   (60, 13), (96, 13), (93, 13), (81, 14), (95, 14), (96, 14), (100, 15), (129, 15), (135, 15),
   (125, 16), (121, 16)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed8 : checkRun grid8 60184 6076 70422 6976 = true := by
  decide +kernel

private def grid9 : List (ℕ × ℕ) :=
  [(108, 16), (120, 17), (105, 17), (114, 17), (77, 18), (88, 18), (95, 18), (75, 18), (58, 19),
   (62, 19), (57, 19), (76, 19), (78, 19), (74, 19), (67, 20), (54, 20), (71, 20), (91, 20),
   (95, 20), (78, 21), (87, 21), (97, 21), (77, 21), (76, 22), (84, 22), (84, 22), (75, 22),
   (74, 22), (88, 23), (80, 23), (87, 23), (76, 23), (57, 24), (74, 24), (75, 24), (81, 24),
   (85, 24), (87, 25), (92, 25), (91, 25), (104, 25), (94, 26), (84, 26), (66, 26), (51, 26),
   (53, 26), (66, 26), (79, 27), (72, 27), (93, 27), (81, 27), (87, 27), (104, 28), (105, 28),
   (91, 28), (99, 28), (101, 29), (87, 29), (90, 29), (82, 29), (98, 30), (82, 30)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed9 : checkRun grid9 70422 6976 80700 7898 = true := by
  decide +kernel

private def grid10 : List (ℕ × ℕ) :=
  [(66, 30), (78, 30), (54, 30), (51, 30), (54, 31), (57, 31), (66, 31), (62, 31), (61, 31),
   (65, 31), (46, 32), (59, 32), (42, 32), (39, 32), (43, 32), (48, 32), (39, 32), (29, 32),
   (51, 32), (36, 32), (45, 33), (57, 33), (48, 33), (67, 33), (65, 33), (46, 33), (57, 33),
   (50, 34), (64, 34), (71, 34), (94, 34), (71, 34), (79, 34), (56, 35), (79, 35), (83, 35),
   (85, 35), (86, 35), (82, 35), (84, 36), (69, 36), (84, 36), (96, 36), (105, 36), (75, 37),
   (72, 37), (93, 37), (105, 37), (102, 37), (95, 38), (108, 38), (76, 38), (71, 38), (72, 39),
   (96, 39), (127, 39), (159, 39), (134, 40), (126, 40), (126, 40), (120, 40), (105, 41), (82, 41),
   (72, 41), (83, 41), (90, 41), (102, 42), (99, 42)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed10 : checkRun grid10 80700 7898 91018 8803 = true := by
  decide +kernel

private def grid11 : List (ℕ × ℕ) :=
  [(90, 42), (94, 42), (93, 42), (117, 43), (113, 43), (105, 43), (85, 43), (90, 44), (72, 44),
   (60, 44), (51, 44), (65, 44), (55, 44), (44, 44), (45, 45), (55, 45), (38, 45), (60, 45),
   (84, 45), (66, 45), (64, 45), (75, 45), (69, 46), (66, 46), (59, 46), (66, 46), (61, 46),
   (59, 46), (55, 46), (50, 47), (40, 47), (45, 47), (35, 47), (34, 47), (32, 47), (24, 47),
   (36, 47), (33, 47), (34, 47), (30, 47), (21, 47), (15, 47), (14, 47), (18, 47), (42, 48),
   (37, 48), (29, 48), (30, 48), (45, 48), (30, 48), (37, 48), (45, 48), (48, 48), (30, 48),
   (29, 48), (48, 48), (27, 48), (48, 48), (37, 49), (53, 49), (57, 49), (63, 49), (45, 49),
   (79, 49), (56, 49), (64, 49), (98, 50), (91, 50), (86, 50), (85, 50), (84, 50), (62, 50),
   (57, 51), (60, 51), (67, 51), (80, 51), (78, 51), (61, 51), (66, 51), (74, 52), (85, 52),
   (84, 52), (81, 52), (95, 52), (100, 52), (92, 53), (82, 53)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed11 : checkRun grid11 91018 8803 101346 9705 = true := by
  decide +kernel

private def grid12 : List (ℕ × ℕ) :=
  [(78, 53), (69, 53), (65, 53), (60, 53), (61, 53), (44, 54), (45, 54), (30, 54), (25, 54),
   (29, 54), (37, 54), (35, 54), (28, 54), (26, 54), (28, 54), (47, 54), (49, 54), (54, 54),
   (60, 54), (72, 55), (89, 55), (87, 55), (109, 55), (98, 55), (88, 55), (87, 56), (101, 56),
   (84, 56), (76, 56), (77, 56), (103, 56), (84, 57), (72, 57), (80, 57), (106, 57), (108, 57),
   (96, 58), (83, 58), (88, 58), (69, 58), (74, 58), (64, 58), (66, 58), (74, 59), (126, 59),
   (124, 59), (125, 59), (97, 59), (114, 60), (132, 60), (89, 60), (94, 60), (102, 60), (89, 61),
   (90, 61), (81, 61), (88, 61), (111, 61), (138, 61), (125, 62), (112, 62), (116, 62), (123, 62)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed12 : checkRun grid12 101346 9705 111508 10576 = true := by
  decide +kernel

private def grid13 : List (ℕ × ℕ) :=
  [(132, 62), (123, 63), (114, 63), (117, 63), (139, 63), (134, 64), (81, 64), (96, 64), (121, 64),
   (140, 64), (132, 65), (153, 65), (144, 65), (153, 65), (138, 66), (160, 66), (110, 66), (124, 66),
   (128, 67), (150, 67), (147, 67), (139, 67), (141, 68), (134, 68), (121, 68), (146, 68), (159, 68),
   (135, 69), (151, 69), (179, 69), (145, 70), (143, 70), (172, 70), (156, 70), (120, 71), (132, 71),
   (113, 71), (117, 71)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed13 : checkRun grid13 111508 10576 121786 11458 = true := by
  decide +kernel

private def grid14 : List (ℕ × ℕ) :=
  [(121, 71), (111, 72), (101, 72), (100, 72), (107, 72), (108, 72), (120, 72), (112, 73), (93, 73),
   (104, 73), (115, 73), (90, 73), (105, 73), (104, 74), (109, 74), (110, 74), (100, 74), (117, 74),
   (90, 74), (101, 75), (102, 75), (108, 75), (105, 75), (103, 75), (140, 75), (142, 76), (129, 76),
   (116, 76), (144, 76), (118, 77), (111, 77), (110, 77), (102, 77), (99, 77), (94, 77), (80, 78),
   (87, 78), (109, 78), (110, 78), (99, 78), (91, 78), (93, 78), (108, 79), (122, 79), (117, 79),
   (121, 79), (108, 79)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed14 : checkRun grid14 121786 11458 131958 12325 = true := by
  decide +kernel

private def grid15 : List (ℕ × ℕ) :=
  [(137, 79), (133, 80), (105, 80), (119, 80), (105, 80), (96, 80), (105, 80), (111, 81), (133, 81),
   (120, 81), (113, 81), (147, 81), (147, 82), (144, 82), (114, 82), (112, 82), (126, 82), (120, 83),
   (89, 83), (73, 83), (77, 83), (76, 83), (84, 83), (74, 83), (67, 83), (77, 83), (78, 84),
   (93, 84), (85, 84), (81, 84), (81, 84), (80, 84), (58, 84), (75, 84), (74, 85), (105, 85),
   (100, 85), (101, 85), (85, 85), (92, 85), (112, 85), (92, 85), (91, 86), (74, 86), (73, 86),
   (56, 86), (81, 86), (70, 86), (65, 86), (70, 86), (71, 86), (57, 87), (43, 87), (53, 87),
   (49, 87), (50, 87), (33, 87), (52, 87)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed15 : checkRun grid15 131958 12325 142326 13211 = true := by
  decide +kernel

private def grid16 : List (ℕ × ℕ) :=
  [(63, 87), (60, 87), (63, 87), (71, 87), (69, 87), (99, 87), (118, 88), (98, 88), (102, 88),
   (112, 88), (131, 88), (135, 88), (130, 89), (131, 89), (163, 89), (135, 89), (138, 89), (125, 90),
   (118, 90), (126, 90), (141, 90), (135, 90), (125, 90), (120, 91), (139, 91), (159, 91), (162, 91),
   (143, 91), (112, 92), (110, 92), (85, 92), (102, 92), (101, 92), (100, 92), (102, 92), (93, 93),
   (110, 93), (100, 93), (96, 93), (93, 93), (83, 93), (60, 93), (45, 93), (54, 93), (48, 94),
   (51, 94), (54, 94), (51, 94), (66, 94), (40, 94), (53, 94), (52, 94)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed16 : checkRun grid16 142326 13211 152670 14080 = true := by
  decide +kernel

private def grid17 : List (ℕ × ℕ) :=
  [(60, 94), (44, 94), (37, 94), (53, 94), (39, 94), (70, 94), (65, 94), (51, 95), (49, 95),
   (63, 95), (78, 95), (84, 95), (63, 95), (60, 95), (57, 95), (78, 95), (75, 95), (63, 95),
   (71, 95), (81, 96), (73, 96), (72, 96), (69, 96), (56, 96), (42, 96), (36, 96), (22, 96),
   (59, 96), (60, 96), (64, 96), (89, 96), (102, 97), (91, 97), (107, 97), (91, 97), (54, 97),
   (65, 97), (61, 97), (80, 97), (79, 97), (87, 97), (95, 98), (94, 98), (92, 98), (108, 98),
   (132, 98), (138, 98), (120, 98), (91, 99), (110, 99), (100, 99), (125, 99), (103, 99), (96, 99),
   (96, 99), (116, 99), (114, 100), (111, 100), (109, 100), (143, 100), (150, 100), (132, 100), (120, 101)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed17 : checkRun grid17 152670 14080 163060 14937 = true := by
  decide +kernel

private def grid18 : List (ℕ × ℕ) :=
  [(130, 101), (126, 101), (134, 101), (124, 101), (110, 101), (102, 101), (115, 102), (153, 102), (167, 102),
   (160, 102), (170, 102), (183, 103), (195, 103), (157, 103), (158, 103), (171, 103), (186, 104), (208, 104),
   (245, 104), (241, 104), (228, 105), (198, 105), (195, 105), (197, 105), (225, 106), (205, 106), (197, 106),
   (169, 106), (191, 106)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed18 : checkRun grid18 163060 14937 173140 15763 = true := by
  decide +kernel

private def grid19 : List (ℕ × ℕ) :=
  [(210, 107), (204, 107), (184, 107), (192, 107), (204, 108), (267, 108), (233, 108), (190, 108), (170, 109),
   (184, 109), (230, 109), (232, 109), (215, 110), (184, 110), (191, 110), (165, 110), (144, 110), (147, 111),
   (129, 111), (151, 111), (204, 111), (233, 111), (211, 112), (192, 112), (174, 112), (191, 112), (154, 112)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed19 : checkRun grid19 173140 15763 183510 16626 = true := by
  decide +kernel

private def grid20 : List (ℕ × ℕ) :=
  [(185, 113), (175, 113), (188, 113), (193, 113), (167, 113), (177, 114), (138, 114), (117, 114), (114, 114),
   (135, 114), (135, 114), (115, 114), (110, 115), (114, 115), (130, 115), (146, 115), (142, 115), (153, 115),
   (132, 115), (155, 116), (123, 116), (127, 116), (120, 116), (137, 116), (150, 116), (123, 116), (157, 117),
   (152, 117), (136, 117), (150, 117), (135, 117), (128, 117), (127, 117), (125, 118), (124, 118), (113, 118),
   (117, 118)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed20 : checkRun grid20 183510 16626 193840 17483 = true := by
  decide +kernel

private def grid21 : List (ℕ × ℕ) :=
  [(108, 118), (106, 118), (156, 118), (144, 118), (144, 119), (128, 119), (160, 119), (135, 119), (138, 119),
   (152, 119), (159, 119), (166, 120), (159, 120), (143, 120), (136, 120), (144, 120), (125, 120), (141, 121),
   (141, 121), (144, 121), (150, 121), (132, 121), (147, 121), (171, 121), (175, 122), (200, 122), (174, 122),
   (145, 122), (153, 122), (179, 122), (195, 123), (160, 123), (204, 123)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed21 : checkRun grid21 193840 17483 203868 18291 = true := by
  decide +kernel

private def grid22 : List (ℕ × ℕ) :=
  [(221, 123), (211, 123), (212, 124), (196, 124), (221, 124), (180, 124), (214, 124), (209, 125), (172, 125),
   (168, 125), (170, 125), (142, 125), (149, 125), (180, 126), (145, 126), (129, 126), (123, 126), (102, 126),
   (81, 126), (81, 126), (95, 126), (93, 126), (102, 127), (85, 127), (86, 127), (90, 127), (79, 127),
   (74, 127), (84, 127), (91, 127), (114, 127), (162, 127), (153, 127), (131, 128), (139, 128), (156, 128),
   (132, 128)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed22 : checkRun grid22 203868 18291 214212 19147 = true := by
  decide +kernel

private def grid23 : List (ℕ × ℕ) :=
  [(143, 128), (130, 128), (146, 128), (154, 129), (165, 129), (186, 129), (195, 129), (200, 129), (210, 129),
   (198, 130), (210, 130), (220, 130), (210, 130), (207, 130), (185, 130), (139, 131), (174, 131), (171, 131),
   (174, 131), (176, 131), (160, 131), (161, 132), (153, 132), (180, 132), (165, 132), (141, 132), (151, 132),
   (171, 132), (164, 133), (160, 133)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed23 : checkRun grid23 214212 19147 224610 19988 = true := by
  decide +kernel

private def grid24 : List (ℕ × ℕ) :=
  [(159, 133), (156, 133), (144, 133), (146, 133), (154, 133), (162, 134), (165, 134), (188, 134), (169, 134),
   (150, 134), (201, 134), (162, 134), (162, 135), (153, 135), (135, 135), (129, 135), (83, 135), (100, 135),
   (87, 135), (66, 135), (59, 135), (70, 135), (80, 136), (81, 136), (67, 136), (105, 136), (92, 136),
   (73, 136), (101, 136), (79, 136), (81, 136), (119, 136), (115, 136), (125, 136), (148, 136), (138, 137),
   (162, 137), (194, 137), (171, 137), (165, 137)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed24 : checkRun grid24 224610 19988 234802 20814 = true := by
  decide +kernel

private def grid25 : List (ℕ × ℕ) :=
  [(133, 137), (185, 137), (186, 138), (210, 138), (235, 138), (228, 138), (272, 138), (250, 139), (245, 139),
   (244, 139), (246, 139), (230, 139), (250, 140), (243, 140), (225, 140), (198, 140), (218, 140), (199, 141),
   (218, 141), (219, 141), (238, 141), (207, 141), (170, 141)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed25 : checkRun grid25 234802 20814 244900 21628 = true := by
  decide +kernel

private def grid26 : List (ℕ × ℕ) :=
  [(208, 142), (201, 142), (207, 142), (212, 142), (183, 142), (208, 142), (195, 143), (174, 143), (162, 143),
   (159, 143), (134, 143), (150, 143), (127, 143), (146, 143), (120, 144), (180, 144), (202, 144), (182, 144),
   (156, 144), (165, 144), (160, 144), (147, 145), (183, 145), (210, 145), (197, 145), (175, 145), (191, 145),
   (217, 145), (167, 146)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed26 : checkRun grid26 244900 21628 255136 22452 = true := by
  decide +kernel

private def grid27 : List (ℕ × ℕ) :=
  [(168, 146), (165, 146), (157, 146), (176, 146), (181, 146), (216, 146), (213, 147), (215, 147), (204, 147),
   (195, 147), (202, 147), (198, 147), (227, 147), (219, 148), (225, 148), (259, 148), (272, 148), (264, 148),
   (276, 149), (264, 149), (246, 149), (274, 149), (251, 149)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed27 : checkRun grid27 255136 22452 265270 23252 = true := by
  decide +kernel

private def grid28 : List (ℕ × ℕ) :=
  [(258, 150), (247, 150), (258, 150), (240, 150), (183, 150), (129, 150), (155, 151), (213, 151), (180, 151),
   (168, 151), (154, 151), (180, 151), (164, 151), (151, 151), (153, 152), (158, 152), (160, 152), (165, 152),
   (173, 152), (144, 152), (171, 152), (139, 152), (182, 153), (210, 153), (196, 153), (227, 153), (198, 153),
   (198, 153)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed28 : checkRun grid28 265270 23252 275578 24085 = true := by
  decide +kernel

private def grid29 : List (ℕ × ℕ) :=
  [(195, 153), (177, 154), (157, 154), (158, 154), (163, 154), (182, 154), (204, 154), (220, 154), (188, 154),
   (222, 155), (220, 155), (236, 155), (229, 155), (200, 155), (225, 155), (168, 156), (150, 156), (160, 156),
   (180, 156), (158, 156), (210, 156), (229, 156), (213, 156), (158, 157), (165, 157), (180, 157), (150, 157)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed29 : checkRun grid29 275578 24085 285772 24906 = true := by
  decide +kernel

private def grid30 : List (ℕ × ℕ) :=
  [(195, 157), (213, 157), (235, 157), (239, 158), (300, 158), (307, 158), (261, 158), (282, 158), (266, 158),
   (234, 159), (231, 159), (246, 159), (264, 159), (250, 159), (290, 160), (327, 160), (325, 160), (308, 160),
   (327, 160)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed30 : checkRun grid30 285772 24906 295972 25689 = true := by
  decide +kernel

private def grid31 : List (ℕ × ℕ) :=
  [(345, 161), (354, 161), (358, 161), (365, 161), (393, 162), (412, 162), (375, 162), (365, 162), (420, 163),
   (372, 163), (339, 163), (322, 163), (300, 164), (299, 164)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed31 : checkRun grid31 295972 25689 306010 26489 = true := by
  decide +kernel

private def grid32 : List (ℕ × ℕ) :=
  [(283, 164), (276, 164), (270, 164), (324, 164), (341, 165), (300, 165), (342, 165), (333, 165), (367, 166),
   (359, 166), (364, 166), (350, 166), (312, 166), (328, 167), (321, 167)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed32 : checkRun grid32 306010 26489 315750 27256 = true := by
  decide +kernel

private def grid33 : List (ℕ × ℕ) :=
  [(336, 167), (303, 167), (296, 168), (294, 168), (267, 168), (247, 168), (225, 168), (207, 168), (206, 168),
   (207, 169), (207, 169), (205, 169), (194, 169), (205, 169), (207, 169), (210, 169), (227, 170), (246, 170),
   (222, 170), (195, 170), (189, 170), (174, 170)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed33 : checkRun grid33 315750 27256 325888 28080 = true := by
  decide +kernel

private def grid34 : List (ℕ × ℕ) :=
  [(150, 170), (202, 170), (200, 170), (207, 171), (166, 171), (156, 171), (153, 171), (165, 171), (197, 171),
   (195, 171), (165, 171), (166, 171), (149, 172), (159, 172), (175, 172), (150, 172), (149, 172), (150, 172),
   (138, 172), (150, 172), (187, 172), (188, 172), (172, 173), (177, 173), (186, 173), (180, 173), (168, 173),
   (180, 173), (182, 173), (193, 173)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed34 : checkRun grid34 325888 28080 336198 28888 = true := by
  decide +kernel

private def grid35 : List (ℕ × ℕ) :=
  [(194, 173), (157, 174), (180, 174), (173, 174), (148, 174), (164, 174), (115, 174), (135, 174), (180, 174),
   (213, 174), (213, 174), (225, 175), (213, 175), (207, 175), (198, 175), (210, 175), (182, 175), (204, 175),
   (220, 175), (189, 175), (207, 176), (182, 176), (202, 176), (204, 176), (225, 176), (216, 176), (168, 176)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed35 : checkRun grid35 336198 28888 346446 29697 = true := by
  decide +kernel

private def grid36 : List (ℕ × ℕ) :=
  [(173, 176), (184, 177), (189, 177), (206, 177), (178, 177), (165, 177), (185, 177), (187, 177), (189, 177),
   (167, 177), (183, 177), (196, 178), (186, 178), (164, 178), (156, 178), (177, 178), (136, 178), (162, 178),
   (152, 178), (168, 178), (162, 178), (135, 179), (135, 179), (117, 179), (114, 179), (109, 179), (71, 179),
   (111, 179), (99, 179), (102, 179), (94, 179), (21, 179)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem passed36 : checkRun grid36 346446 29697 355992 30456 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a331020_R1.H2 := by
  intro n hn hu
  have h := start
  have h := extend passed1 h
  have h := extend passed2 h
  have h := extend passed3 h
  have h := extend passed4 h
  have h := extend passed5 h
  have h := extend passed6 h
  have h := extend passed7 h
  have h := extend passed8 h
  have h := extend passed9 h
  have h := extend passed10 h
  have h := extend passed11 h
  have h := extend passed12 h
  have h := extend passed13 h
  have h := extend passed14 h
  have h := extend passed15 h
  have h := extend passed16 h
  have h := extend passed17 h
  have h := extend passed18 h
  have h := extend passed19 h
  have h := extend passed20 h
  have h := extend passed21 h
  have h := extend passed22 h
  have h := extend passed23 h
  have h := extend passed24 h
  have h := extend passed25 h
  have h := extend passed26 h
  have h := extend passed27 h
  have h := extend passed28 h
  have h := extend passed29 h
  have h := extend passed30 h
  have h := extend passed31 h
  have h := extend passed32 h
  have h := extend passed33 h
  have h := extend passed34 h
  have h := extend passed35 h
  have h := extend passed36 h
  exact h.2.2.2 n hn (by omega)
