import OMAReductions.R_oeis_a262785_R1_H1_R1_H2_R1

-- Step oeis-a262785.R1.H1.R1.H2.R1.H1
-- Credit: @DavetheSlayer

namespace Cert262785

private abbrev W := ℕ × ℕ × ℕ × Bool

private def toTuple (w : W) : ℕ × ℕ × ℕ × ℤ :=
  (w.1, w.2.1, w.2.2.1, if w.2.2.2 then 1 else -1)

private def val (p : ℕ) (b : Bool) : ℕ :=
  if b then p * (p + 1) / 2 else p * (p - 1) / 2

private def isSmallPrime (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 || p == 23

private def checkOne (n : ℕ) (w : W) : Bool :=
  w.1 ≤ w.2.1 && isSmallPrime w.2.2.1 && w.1 * w.1 + w.2.1 * w.2.1 + val w.2.2.1 w.2.2.2 == n

private def checkPair (n : ℕ) (w1 w2 : W) : Bool :=
  (w1 != w2) && checkOne n w1 && checkOne n w2

private def checkFrom : ℕ → List (W × W) → Bool
  | _, [] => true
  | n, (w1, w2) :: rest =>
    (n == 538 || checkPair n w1 w2) && checkFrom (n + 2) rest

private def t0 : List (W × W) := [
  ((10, 14, 3, true), (6, 16, 5, false)),
  ((3, 17, 3, true), (0, 17, 5, true)),
  ((4, 17, 2, false), (7, 16, 2, false)),
  ((4, 17, 2, true), (7, 16, 2, true)),
  ((0, 17, 7, false), (8, 15, 7, false)),
  ((9, 15, 3, true), (1, 16, 11, false)),
  ((12, 13, 2, false), (2, 17, 7, false)),
  ((12, 13, 2, true), (12, 13, 3, false)),
  ((11, 14, 2, false), (1, 17, 7, true)),
  ((11, 14, 2, true), (5, 17, 3, true)),
  ((0, 16, 11, true), (10, 12, 13, false)),
  ((5, 17, 5, false), (10, 14, 7, true)),
  ((1, 18, 2, false), (6, 17, 2, false)),
  ((1, 18, 2, true), (6, 17, 2, true)),
  ((0, 18, 3, true), (8, 16, 5, false))
]

private def t1 : List (W × W) := [
  ((11, 14, 5, true), (9, 14, 11, false)),
  ((3, 18, 2, false), (2, 18, 3, true)),
  ((3, 18, 2, true), (3, 18, 3, false)),
  ((9, 16, 2, false), (2, 18, 5, false)),
  ((9, 16, 2, true), (9, 16, 3, false)),
  ((5, 17, 7, true), (5, 8, 23, false)),
  ((7, 17, 3, true), (13, 13, 3, true)),
  ((4, 18, 3, true), (12, 14, 3, true)),
  ((3, 18, 5, true), (7, 17, 5, false)),
  ((5, 18, 2, false), (4, 18, 5, false)),
  ((5, 18, 2, true), (11, 15, 3, true)),
  ((8, 17, 2, false), (3, 18, 7, false)),
  ((8, 17, 2, true), (8, 17, 3, false)),
  ((9, 16, 7, false), (6, 16, 11, true)),
  ((4, 17, 11, false), (7, 16, 11, false))
]

private def t2 : List (W × W) := [
  ((0, 19, 2, false), (10, 16, 3, true)),
  ((0, 19, 2, true), (0, 19, 3, false)),
  ((2, 19, 2, false), (13, 14, 2, false)),
  ((2, 19, 2, true), (13, 14, 2, true)),
  ((12, 15, 2, false), (6, 18, 5, false)),
  ((12, 15, 2, true), (12, 15, 3, false)),
  ((7, 18, 2, false), (11, 15, 7, true)),
  ((7, 18, 2, true), (3, 19, 3, true)),
  ((4, 19, 2, false), (11, 16, 2, false)),
  ((4, 19, 2, true), (11, 16, 2, true)),
  ((0, 19, 7, false), (2, 15, 17, true)),
  ((12, 15, 5, true), (10, 16, 7, true)),
  ((2, 19, 7, false), (13, 14, 7, false)),
  ((7, 18, 5, true), (6, 18, 7, true)),
  ((10, 17, 2, false), (1, 19, 7, true))
]

private def t3 : List (W × W) := [
  ((10, 17, 2, true), (5, 19, 3, true)),
  ((8, 18, 3, true), (7, 18, 7, false)),
  ((5, 19, 5, false), (4, 17, 13, true)),
  ((6, 19, 2, false), (14, 14, 3, true)),
  ((6, 19, 2, true), (13, 15, 3, true)),
  ((1, 20, 2, false), (14, 14, 5, false)),
  ((1, 20, 2, true), (1, 20, 3, false)),
  ((9, 18, 2, false), (0, 20, 3, true)),
  ((9, 18, 2, true), (9, 18, 3, false)),
  ((3, 20, 2, false), (2, 20, 3, true)),
  ((3, 20, 2, true), (3, 20, 3, false)),
  ((2, 20, 5, false), (5, 19, 7, true)),
  ((7, 19, 3, true), (11, 17, 3, true)),
  ((6, 19, 7, false), (4, 18, 13, false)),
  ((9, 18, 5, true), (7, 19, 5, false))
]

private def t4 : List (W × W) := [
  ((14, 15, 2, false), (4, 20, 3, true)),
  ((14, 15, 2, true), (14, 15, 3, false)),
  ((5, 20, 2, false), (8, 19, 2, false)),
  ((5, 20, 2, true), (8, 19, 2, true)),
  ((10, 18, 3, true), (3, 20, 7, false)),
  ((2, 20, 7, true), (4, 19, 11, false)),
  ((12, 17, 2, false), (10, 18, 5, false)),
  ((12, 17, 2, true), (12, 17, 3, false)),
  ((7, 19, 7, true), (11, 17, 7, true)),
  ((5, 20, 5, true), (8, 19, 5, true)),
  ((0, 21, 2, false), (6, 20, 3, true)),
  ((0, 21, 2, true), (0, 21, 3, false)),
  ((2, 21, 2, false), (11, 18, 2, false)),
  ((2, 21, 2, true), (11, 18, 2, true)),
  ((7, 20, 2, false), (5, 17, 17, false))
]

private def t5 : List (W × W) := [
  ((7, 20, 2, true), (7, 20, 3, false)),
  ((12, 17, 7, false), (8, 18, 11, true)),
  ((3, 21, 3, true), (15, 15, 3, true)),
  ((4, 21, 2, false), (14, 16, 3, true)),
  ((4, 21, 2, true), (4, 21, 3, false)),
  ((10, 19, 2, false), (14, 16, 5, false)),
  ((10, 19, 2, true), (13, 17, 3, true)),
  ((2, 21, 7, false), (11, 18, 7, false)),
  ((13, 17, 5, false), (4, 19, 13, true)),
  ((8, 20, 3, true), (1, 21, 7, true)),
  ((5, 21, 3, true), (4, 21, 5, true)),
  ((12, 18, 3, true), (8, 20, 5, false)),
  ((10, 19, 5, true), (5, 21, 5, false)),
  ((6, 21, 2, false), (12, 18, 5, false)),
  ((6, 21, 2, true), (6, 21, 3, false))
]

private def t6 : List (W × W) := [
  ((9, 20, 2, false), (15, 16, 2, false)),
  ((9, 20, 2, true), (15, 16, 2, true)),
  ((1, 22, 2, false), (14, 17, 2, false)),
  ((1, 22, 2, true), (14, 17, 2, true)),
  ((0, 22, 3, true), (10, 18, 11, true)),
  ((6, 21, 5, true), (11, 19, 5, false)),
  ((3, 22, 2, false), (13, 18, 2, false)),
  ((3, 22, 2, true), (13, 18, 2, true)),
  ((2, 22, 5, false), (6, 21, 7, false)),
  ((1, 22, 5, true), (14, 17, 5, true)),
  ((9, 20, 7, false), (15, 16, 7, false)),
  ((7, 20, 11, false), (5, 17, 19, true)),
  ((8, 21, 2, false), (12, 19, 2, false)),
  ((8, 21, 2, true), (12, 19, 2, true)),
  ((5, 22, 2, false), (4, 22, 5, false))
]

private def t7 : List (W × W) := [
  ((5, 22, 2, true), (5, 22, 3, false)),
  ((3, 22, 7, false), (13, 18, 7, false)),
  ((2, 22, 7, true), (3, 21, 11, true)),
  ((16, 16, 3, true), (7, 21, 7, true)),
  ((15, 17, 3, true), (8, 21, 5, true)),
  ((11, 20, 2, false), (16, 16, 5, false)),
  ((11, 20, 2, true), (11, 20, 3, false)),
  ((6, 22, 3, true), (14, 18, 3, true)),
  ((9, 21, 3, true), (4, 22, 7, true)),
  ((0, 23, 2, false), (6, 22, 5, false)),
  ((0, 23, 2, true), (0, 23, 3, false)),
  ((2, 23, 2, false), (7, 22, 2, false)),
  ((2, 23, 2, true), (7, 22, 2, true)),
  ((0, 0, 2, true), (0, 0, 2, true)),
  ((1, 23, 5, false), (13, 19, 5, false))
]

private def t8 : List (W × W) := [
  ((10, 21, 2, false), (15, 17, 7, true)),
  ((10, 21, 2, true), (3, 23, 3, true)),
  ((4, 23, 2, false), (16, 17, 2, false)),
  ((4, 23, 2, true), (16, 17, 2, true)),
  ((15, 18, 2, false), (12, 20, 3, true)),
  ((15, 18, 2, true), (15, 18, 3, false)),
  ((8, 22, 3, true), (12, 20, 5, false)),
  ((10, 21, 5, true), (7, 21, 11, true)),
  ((14, 19, 2, false), (8, 22, 5, false)),
  ((14, 19, 2, true), (5, 23, 3, true)),
  ((10, 21, 7, false), (0, 22, 13, false)),
  ((15, 18, 5, true), (5, 23, 5, false)),
  ((6, 23, 2, false), (9, 22, 2, false)),
  ((6, 23, 2, true), (9, 22, 2, true)),
  ((13, 20, 2, false), (15, 18, 7, false))
]

private def t9 : List (W × W) := [
  ((13, 20, 2, true), (13, 20, 3, false)),
  ((14, 15, 17, true), (3, 17, 23, true)),
  ((8, 22, 7, true), (11, 20, 11, false)),
  ((1, 24, 2, false), (14, 19, 7, false)),
  ((1, 24, 2, true), (1, 24, 3, false)),
  ((0, 24, 3, true), (5, 23, 7, true)),
  ((7, 23, 3, true), (17, 17, 3, true)),
  ((3, 24, 2, false), (12, 21, 2, false)),
  ((3, 24, 2, true), (12, 21, 2, true)),
  ((10, 22, 3, true), (2, 24, 5, false)),
  ((15, 19, 3, true), (1, 24, 5, true)),
  ((8, 23, 2, false), (10, 22, 5, false)),
  ((8, 23, 2, true), (8, 23, 3, false)),
  ((4, 24, 3, true), (1, 24, 7, false)),
  ((3, 24, 5, true), (12, 21, 5, true))
]

private def table : List (W × W) :=
  t0 ++ (t1 ++ (t2 ++ (t3 ++ (t4 ++ (t5 ++ (t6 ++ (t7 ++ (t8 ++ t9))))))))

private theorem checkFrom_append :
    ∀ (m : ℕ) (L1 L2 : List (W × W)),
      checkFrom m (L1 ++ L2) = (checkFrom m L1 && checkFrom (m + 2 * L1.length) L2)
  | _, [], _ => by simp [checkFrom]
  | m, (w1, w2) :: rest, L2 => by
    simp only [List.cons_append, checkFrom, List.length_cons]
    rw [checkFrom_append (m + 2) rest L2]
    have h : m + 2 + 2 * rest.length = m + 2 * (rest.length + 1) := by omega
    rw [h, Bool.and_assoc]

set_option maxHeartbeats 4000000 in
private theorem t0_ok : checkFrom 302 t0 = true := by decide +kernel
private theorem t0_len : t0.length = 15 := by decide
set_option maxHeartbeats 4000000 in
private theorem t1_ok : checkFrom 332 t1 = true := by decide +kernel
private theorem t1_len : t1.length = 15 := by decide
set_option maxHeartbeats 4000000 in
private theorem t2_ok : checkFrom 362 t2 = true := by decide +kernel
private theorem t2_len : t2.length = 15 := by decide
set_option maxHeartbeats 4000000 in
private theorem t3_ok : checkFrom 392 t3 = true := by decide +kernel
private theorem t3_len : t3.length = 15 := by decide
set_option maxHeartbeats 4000000 in
private theorem t4_ok : checkFrom 422 t4 = true := by decide +kernel
private theorem t4_len : t4.length = 15 := by decide
set_option maxHeartbeats 4000000 in
private theorem t5_ok : checkFrom 452 t5 = true := by decide +kernel
private theorem t5_len : t5.length = 15 := by decide
set_option maxHeartbeats 4000000 in
private theorem t6_ok : checkFrom 482 t6 = true := by decide +kernel
private theorem t6_len : t6.length = 15 := by decide
set_option maxHeartbeats 4000000 in
private theorem t7_ok : checkFrom 512 t7 = true := by decide +kernel
private theorem t7_len : t7.length = 15 := by decide
set_option maxHeartbeats 4000000 in
private theorem t8_ok : checkFrom 542 t8 = true := by decide +kernel
private theorem t8_len : t8.length = 15 := by decide
set_option maxHeartbeats 4000000 in
private theorem t9_ok : checkFrom 572 t9 = true := by decide +kernel
private theorem t9_len : t9.length = 15 := by decide

private theorem table_ok : checkFrom 302 table = true := by
  unfold table
  rw [checkFrom_append, t0_ok, t0_len, Bool.true_and]
  rw [show 302 + 2 * 15 = 332 by rfl, checkFrom_append, t1_ok, t1_len, Bool.true_and]
  rw [show 332 + 2 * 15 = 362 by rfl, checkFrom_append, t2_ok, t2_len, Bool.true_and]
  rw [show 362 + 2 * 15 = 392 by rfl, checkFrom_append, t3_ok, t3_len, Bool.true_and]
  rw [show 392 + 2 * 15 = 422 by rfl, checkFrom_append, t4_ok, t4_len, Bool.true_and]
  rw [show 422 + 2 * 15 = 452 by rfl, checkFrom_append, t5_ok, t5_len, Bool.true_and]
  rw [show 452 + 2 * 15 = 482 by rfl, checkFrom_append, t6_ok, t6_len, Bool.true_and]
  rw [show 482 + 2 * 15 = 512 by rfl, checkFrom_append, t7_ok, t7_len, Bool.true_and]
  rw [show 512 + 2 * 15 = 542 by rfl, checkFrom_append, t8_ok, t8_len, Bool.true_and]
  rw [show 542 + 2 * 15 = 572 by rfl]
  exact t9_ok

private theorem table_len : table.length = 150 := by
  simp [table, t0_len, t1_len, t2_len, t3_len, t4_len, t5_len, t6_len, t7_len, t8_len, t9_len]

private theorem prime_of_isSmallPrime {p : ℕ} (h : isSmallPrime p = true) : p.Prime := by
  unfold isSmallPrime at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> norm_num

private theorem toTuple_injective : Function.Injective toTuple := by
  rintro ⟨x1, y1, p1, b1⟩ ⟨x2, y2, p2, b2⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, hb⟩
  cases b1 <;> cases b2 <;> simp at hb ⊢

private theorem checkOne_sound {n : ℕ} {w : W} (h : checkOne n w = true) :
    OMA.S_oeis_a262785.P n (toTuple w).1 (toTuple w).2.1 (toTuple w).2.2.1 (toTuple w).2.2.2 := by
  rcases w with ⟨x, y, p, b⟩
  unfold checkOne at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hxy, hp_b⟩, heq⟩
  have hp : p.Prime := prime_of_isSmallPrime hp_b
  have hp1 : 1 ≤ p := hp.one_lt.le
  refine ⟨hxy, ?_, hp, ?_⟩
  · cases b <;> simp [toTuple]
  · cases b
    · simp only [val, Bool.false_eq_true, ↓reduceIte] at heq
      simp only [toTuple, Bool.false_eq_true, ↓reduceIte]
      have hdiv : (p : ℤ) * ((p : ℤ) + (-1)) / 2 = ((p * (p - 1) / 2 : ℕ) : ℤ) := by
        rw [show (p : ℤ) + (-1) = ((p - 1 : ℕ) : ℤ) by omega]
        exact_mod_cast (rfl : p * (p - 1) / 2 = p * (p - 1) / 2)
      rw [hdiv]
      have heq_z : (x : ℤ) * x + (y : ℤ) * y + ((p * (p - 1) / 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast heq
      linarith
    · simp only [val, ↓reduceIte] at heq
      simp only [toTuple, ↓reduceIte]
      have hdiv : (p : ℤ) * ((p : ℤ) + 1) / 2 = ((p * (p + 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast (rfl : p * (p + 1) / 2 = p * (p + 1) / 2)
      rw [hdiv]
      have heq_z : (x : ℤ) * x + (y : ℤ) * y + ((p * (p + 1) / 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast heq
      linarith

private theorem exists_of_checkFrom :
    ∀ (m : ℕ) (L : List (W × W)), checkFrom m L = true →
      ∀ n : ℕ, m ≤ n → n < m + 2 * L.length → n % 2 = 0 → m % 2 = 0 →
      n ≠ 538 →
      ∃ w1 w2 : W, checkPair n w1 w2 = true
  | _, [], _, n, hlo, hhi, _, _, _ => by simp at hhi; omega
  | m, (w1, w2) :: rest, hok, n, hlo, hhi, hn2, hm2, h538 => by
    simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    by_cases hnm : n = m
    · subst hnm
      refine ⟨w1, w2, ?_⟩
      rcases hok.1 with rfl | hp
      · exact absurd rfl h538
      · exact hp
    · apply exists_of_checkFrom (m + 2) rest hok.2 n (by omega) (by simp at hhi; omega) hn2 (by omega) h538

end Cert262785

theorem OMA.solution : OMA.R_oeis_a262785_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi heven hnot
  have h538 : n ≠ 538 := by
    intro h
    apply hnot
    subst h
    decide
  have hn2 : n % 2 = 0 := by
    rcases heven with ⟨k, rfl⟩
    omega
  have hlo2 : 302 ≤ n := by omega
  have hhi2 : n < 302 + 2 * Cert262785.table.length := by
    rw [Cert262785.table_len]
    omega
  obtain ⟨w1, w2, hpair⟩ := Cert262785.exists_of_checkFrom
    302 Cert262785.table Cert262785.table_ok
    n hlo2 hhi2 hn2 (by decide) h538
  unfold Cert262785.checkPair at hpair
  simp only [Bool.and_eq_true, bne_iff_ne] at hpair
  refine ⟨Cert262785.toTuple w1, Cert262785.toTuple w2, ?_,
    Cert262785.checkOne_sound hpair.1.2,
    Cert262785.checkOne_sound hpair.2⟩
  intro heq
  exact hpair.1.1 (Cert262785.toTuple_injective heq)
