import OMAStatements.S_oeis_a129366_c3

/-!
Complete resolution of the printed order-6 recurrence on OEIS A129366 and its
companion sequence OEIS A129368.

The difference-and-step elimination method for `a`, `C`, `B` and the multipliers
for `reconstructedRec` in `part3` are adapted from `oeis-a129366-c2`.
-/

namespace OMA.P_oeis_a129366_c3

open OMA.S_oeis_a129366_c3

private def C (m : ℕ) : ℚ := catalan m

private def D (m : ℕ) : ℚ := Nat.centralBinom m

private def B (m : ℕ) : ℚ := if m % 2 = 0 then C (m / 2) else 0

private def E (m : ℕ) : ℚ := if m % 2 = 0 then D (m / 2) else 0

private lemma sum_half_eq_sub (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range (n / 2 + 1), f (n - k)) =
      (∑ k ∈ Finset.range (n + 1), f k) - ∑ k ∈ Finset.range ((n + 1) / 2), f k := by
  have hpq : (n + 1) / 2 + (n / 2 + 1) = n + 1 := by omega
  have hsplit : ∑ k ∈ Finset.range (n + 1), f k =
      (∑ k ∈ Finset.range ((n + 1) / 2), f k) +
      ∑ k ∈ Finset.range (n / 2 + 1), f ((n + 1) / 2 + k) := by
    conv_lhs => rw [← hpq]
    exact Finset.sum_range_add f ((n + 1) / 2) (n / 2 + 1)
  have hrefl : ∑ k ∈ Finset.range (n / 2 + 1), f ((n + 1) / 2 + k) =
      ∑ k ∈ Finset.range (n / 2 + 1), f (n - k) := by
    rw [← Finset.sum_range_reflect (fun k => f ((n + 1) / 2 + k)) (n / 2 + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    congr 1
    omega
  linarith

private lemma diff_sum_half (f : ℕ → ℚ) (m : ℕ) :
    (∑ k ∈ Finset.range ((m + 1) / 2 + 1), f (m + 1 - k)) -
      (∑ k ∈ Finset.range (m / 2 + 1), f (m - k)) =
      f (m + 1) - (if m % 2 = 0 then f (m / 2) else 0) := by
  rw [sum_half_eq_sub f (m + 1), sum_half_eq_sub f m, Finset.sum_range_succ _ (m + 1)]
  split
  · rw [show (m + 1 + 1) / 2 = m / 2 + 1 by omega, show (m + 1) / 2 = m / 2 by omega,
        Finset.sum_range_succ _ (m / 2)]
    ring
  · rw [show (m + 1 + 1) / 2 = (m + 1) / 2 by omega]
    ring

private lemma diffA (m : ℕ) : a (m + 1) - a m = C (m + 1) - B m := by
  simpa [a, C, B] using diff_sum_half C m

private lemma diffB (m : ℕ) : b (m + 1) - b m = D (m + 1) - E m := by
  simpa [b, D, E] using diff_sum_half D m

private lemma stepD (m : ℕ) :
    ((m : ℚ) + 1) * D (m + 1) = (4 * (m : ℚ) + 2) * D m := by
  have h := Nat.succ_mul_centralBinom_succ m
  have e := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at e
  unfold D
  linear_combination e

private lemma stepC (m : ℕ) :
    ((m : ℚ) + 2) * C (m + 1) = (4 * (m : ℚ) + 2) * C m := by
  have h := Nat.succ_mul_centralBinom_succ m
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have e := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at e
  unfold C
  apply mul_left_cancel₀ (show (m : ℚ) + 1 ≠ 0 by positivity)
  linear_combination e

private lemma stepB (m : ℕ) :
    ((m : ℚ) + 4) * B (m + 2) = (4 * (m : ℚ) + 4) * B m := by
  unfold B
  rw [show (m + 2) % 2 = m % 2 by omega, show (m + 2) / 2 = m / 2 + 1 by omega]
  split
  · have e : (m : ℚ) = 2 * ((m / 2 : ℕ) : ℚ) := by
      exact_mod_cast (show m = 2 * (m / 2) by omega)
    rw [e]
    linear_combination 2 * stepC (m / 2)
  · ring

private lemma stepE (m : ℕ) :
    ((m : ℚ) + 2) * E (m + 2) = (4 * (m : ℚ) + 4) * E m := by
  unfold E
  rw [show (m + 2) % 2 = m % 2 by omega, show (m + 2) / 2 = m / 2 + 1 by omega]
  split
  · have e : (m : ℚ) = 2 * ((m / 2 : ℕ) : ℚ) := by
      exact_mod_cast (show m = 2 * (m / 2) by omega)
    rw [e]
    linear_combination 2 * stepD (m / 2)
  · ring

private lemma C_pos (m : ℕ) : 0 < C m := by
  induction m with
  | zero =>
    unfold C
    simp [catalan_zero]
  | succ k ih =>
    have h := stepC k
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    nlinarith

private lemma C_mono : Monotone C := by
  apply monotone_nat_of_le_succ
  intro k
  have h := stepC k
  have hc := C_pos k
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  nlinarith

private lemma B_nonneg (m : ℕ) : 0 ≤ B m := by
  unfold B
  split
  · exact le_of_lt (C_pos (m / 2))
  · exact le_rfl

private lemma B_le_C (m : ℕ) : B m ≤ C m := by
  unfold B
  split
  · exact C_mono (Nat.div_le_self m 2)
  · exact le_of_lt (C_pos m)

set_option maxHeartbeats 2000000 in
private lemma part1 : ∀ n : ℕ, 6 ≤ n → printedRec a n < 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 6 m]
  unfold printedRec
  dsimp only
  simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega, Nat.add_sub_cancel]
  push_cast
  set t : ℚ := (m : ℚ)
  set x : ℚ := t + 6
  have diffA0 := diffA (m + 5)
  have diffA1 := diffA (m + 4)
  have diffA2 := diffA (m + 3)
  have diffA3 := diffA (m + 2)
  have diffA4 := diffA (m + 1)
  have diffA5 := diffA m
  have stepC0 := stepC (m + 5)
  push_cast at stepC0
  have stepC1 := stepC (m + 4)
  push_cast at stepC1
  have stepC2 := stepC (m + 3)
  push_cast at stepC2
  have stepC3 := stepC (m + 2)
  push_cast at stepC3
  have stepC4 := stepC (m + 1)
  push_cast at stepC4
  have stepB0 := stepB (m + 3)
  push_cast at stepB0
  have stepB1 := stepB (m + 2)
  push_cast at stepB1
  have stepB2 := stepB (m + 1)
  push_cast at stepB2
  have stepB3 := stepB m
  set LHS : ℚ :=
    x * (12 * x + 35) * (x - 1) * a (m + 6) +
    (x - 1) * (12 * x ^ 2 - 701 * x + 1236) * a (m + 5) +
    2 * (6 * x ^ 3 - 385 * x ^ 2 + 2285 * x - 3432) * a (m + 4) +
    4 * (-405 * x ^ 3 + 5313 * x ^ 2 - 19970 * x + 23175) * a (m + 3) +
    8 * (156 * x ^ 3 - 1724 * x ^ 2 + 5498 * x - 5175) * a (m + 2) +
    16 * (393 * x ^ 3 - 4981 * x ^ 2 + 20393 * x - 26820) * a (m + 1) -
    32 * (x - 5) * (93 * x - 268) * (2 * x - 9) * a m
  have hid :
      x * (x - 3) * (x - 2) * (x - 1) * (x + 1) * LHS =
      (-96 * (2 * x - 9) * (213 * x ^ 6 - 2885 * x ^ 5 + 14375 * x ^ 4 -
        28017 * x ^ 3 + 3612 * x ^ 2 + 41962 * x - 21630)) * C (m + 1) +
      (32 * x * (x - 4) * (x - 3) * (x - 2) *
        (33 * x ^ 3 - 259 * x ^ 2 + 314 * x + 675)) * B (m + 1) +
      (-64 * (x - 5) * (x - 3) * (x - 1) * (x + 1) *
        (174 * x ^ 3 - 1016 * x ^ 2 + 1140 * x + 927)) * B m := by
    dsimp only [LHS, x]
    linear_combination
      (x ^ 2 * (x - 3) * (x - 2) * (x - 1) ^ 2 * (x + 1) * (12 * x + 35)) * diffA0 +
      (6 * x * (x - 3) * (x - 2) ^ 2 * (x - 1) ^ 2 * (x + 1) * (4 * x - 103)) * diffA1 +
      (4 * x * (x - 3) * (x - 2) * (x - 1) * (x + 1) *
        (9 * x ^ 3 - 365 * x ^ 2 + 1618 * x - 2025)) * diffA2 +
      (-8 * x * (x - 3) * (x - 2) * (x - 1) * (x + 1) *
        (198 * x ^ 3 - 2474 * x ^ 2 + 9176 * x - 10575)) * diffA3 +
      (-48 * x * (x - 4) * (x - 3) * (x - 2) * (x - 1) * (x + 1) *
        (7 * x ^ 2 - 97 * x + 225)) * diffA4 +
      (32 * x * (x - 5) * (x - 3) * (x - 2) * (x - 1) * (x + 1) *
        (2 * x - 9) * (93 * x - 268)) * diffA5 +
      (x ^ 2 * (x - 3) * (x - 2) * (x - 1) ^ 2 * (12 * x + 35)) * stepC0 +
      (2 * (x - 3) * (x - 2) * (x - 1) ^ 2 *
        (36 * x ^ 3 - 263 * x ^ 2 + 250 * x + 618)) * stepC1 +
      (4 * (x - 3) * (x - 2) *
        (81 * x ^ 5 - 1062 * x ^ 4 + 3176 * x ^ 3 - 1210 * x ^ 2 - 4365 * x + 1854)) * stepC2 +
      (-8 * (x - 3) *
        (36 * x ^ 6 + 55 * x ^ 5 - 2684 * x ^ 4 + 10199 * x ^ 3 - 6496 * x ^ 2 -
          14958 * x + 9270)) * stepC3 +
      (-16 * (93 * x ^ 7 - 559 * x ^ 6 - 3185 * x ^ 5 + 33225 * x ^ 4 -
        81574 * x ^ 3 + 21934 * x ^ 2 + 117846 * x - 64890)) * stepC4 +
      (-x ^ 2 * (x - 3) * (x - 2) * (x - 1) ^ 2 * (12 * x + 35)) * stepB0 +
      (-6 * (x - 3) * (x - 2) ^ 2 * (x - 1) ^ 2 * (x + 1) * (4 * x - 103)) * stepB1 +
      (-4 * x * (x - 3) * (x - 2) *
        (21 * x ^ 4 - 357 * x ^ 3 + 1172 * x ^ 2 - 337 * x - 2025)) * stepB2 +
      (8 * (x - 3) * (x - 1) * (x + 1) *
        (186 * x ^ 4 - 2093 * x ^ 3 + 7190 * x ^ 2 - 7104 * x - 1854)) * stepB3
  have ht : 0 ≤ t := Nat.cast_nonneg m
  have hpB5 :
      0 ≤ 32 * x * (x - 4) * (x - 3) * (x - 2) *
        (33 * x ^ 3 - 259 * x ^ 2 + 314 * x + 675) := by
    have heq : 32 * x * (x - 4) * (x - 3) * (x - 2) *
        (33 * x ^ 3 - 259 * x ^ 2 + 314 * x + 675) =
        1056 * t ^ 7 + 26560 * t ^ 6 + 269920 * t ^ 5 + 1428896 * t ^ 4 +
        4227104 * t ^ 3 + 6908160 * t ^ 2 + 5639040 * t + 1672704 := by
      dsimp only [x]; ring
    rw [heq]; positivity
  have hpSum :
      (-96 * (2 * x - 9) * (213 * x ^ 6 - 2885 * x ^ 5 + 14375 * x ^ 4 -
        28017 * x ^ 3 + 3612 * x ^ 2 + 41962 * x - 21630)) +
      (32 * x * (x - 4) * (x - 3) * (x - 2) *
        (33 * x ^ 3 - 259 * x ^ 2 + 314 * x + 675)) < 0 := by
    have heq : (-96 * (2 * x - 9) * (213 * x ^ 6 - 2885 * x ^ 5 + 14375 * x ^ 4 -
        28017 * x ^ 3 + 3612 * x ^ 2 + 41962 * x - 21630)) +
      (32 * x * (x - 4) * (x - 3) * (x - 2) *
        (33 * x ^ 3 - 259 * x ^ 2 + 314 * x + 675)) =
        -(39840 * t ^ 7 + 953120 * t ^ 6 + 9333824 * t ^ 5 + 49030720 * t ^ 4 +
          151531072 * t ^ 3 + 279658944 * t ^ 2 + 287365824 * t + 125758656) := by
      dsimp only [x]; ring
    rw [heq]
    have hpos : 0 < 39840 * t ^ 7 + 953120 * t ^ 6 + 9333824 * t ^ 5 + 49030720 * t ^ 4 +
        151531072 * t ^ 3 + 279658944 * t ^ 2 + 287365824 * t + 125758656 := by positivity
    linarith
  have hpB6 :
      -64 * (x - 5) * (x - 3) * (x - 1) * (x + 1) *
        (174 * x ^ 3 - 1016 * x ^ 2 + 1140 * x + 927) ≤ 0 := by
    have heq : -64 * (x - 5) * (x - 3) * (x - 1) * (x + 1) *
        (174 * x ^ 3 - 1016 * x ^ 2 + 1140 * x + 927) =
        -(11136 * t ^ 7 + 313600 * t ^ 6 + 3619840 * t ^ 5 + 22093760 * t ^ 4 +
          76590464 * t ^ 3 + 149700480 * t ^ 2 + 150854400 * t + 58968000) := by
      dsimp only [x]; ring
    rw [heq]
    have hnn : 0 ≤ 11136 * t ^ 7 + 313600 * t ^ 6 + 3619840 * t ^ 5 + 22093760 * t ^ 4 +
        76590464 * t ^ 3 + 149700480 * t ^ 2 + 150854400 * t + 58968000 := by positivity
    linarith
  have hden : 0 < x * (x - 3) * (x - 2) * (x - 1) * (x + 1) := by
    have heq : x * (x - 3) * (x - 2) * (x - 1) * (x + 1) =
        (t + 6) * (t + 3) * (t + 4) * (t + 5) * (t + 7) := by dsimp only [x]; ring
    rw [heq]; positivity
  have hCpos := C_pos (m + 1)
  have hBle := B_le_C (m + 1)
  have hBnn := B_nonneg m
  have hprod : x * (x - 3) * (x - 2) * (x - 1) * (x + 1) * LHS < 0 := by
    rw [hid]
    have h1 : (32 * x * (x - 4) * (x - 3) * (x - 2) *
        (33 * x ^ 3 - 259 * x ^ 2 + 314 * x + 675)) * B (m + 1) ≤
        (32 * x * (x - 4) * (x - 3) * (x - 2) *
        (33 * x ^ 3 - 259 * x ^ 2 + 314 * x + 675)) * C (m + 1) :=
      mul_le_mul_of_nonneg_left hBle hpB5
    have h2 : (-64 * (x - 5) * (x - 3) * (x - 1) * (x + 1) *
        (174 * x ^ 3 - 1016 * x ^ 2 + 1140 * x + 927)) * B m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hpB6 hBnn
    have h3 : ((-96 * (2 * x - 9) * (213 * x ^ 6 - 2885 * x ^ 5 + 14375 * x ^ 4 -
        28017 * x ^ 3 + 3612 * x ^ 2 + 41962 * x - 21630)) +
        (32 * x * (x - 4) * (x - 3) * (x - 2) *
        (33 * x ^ 3 - 259 * x ^ 2 + 314 * x + 675))) * C (m + 1) < 0 :=
      mul_neg_of_neg_of_pos hpSum hCpos
    linarith
  nlinarith

set_option maxHeartbeats 1500000 in
private lemma part2 : ∀ n : ℕ, 6 ≤ n → printedRec b n = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 6 m]
  unfold printedRec
  dsimp only
  simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega, Nat.add_sub_cancel]
  push_cast
  set x : ℚ := (m : ℚ) + 6
  have diffB0 := diffB (m + 5)
  have diffB1 := diffB (m + 4)
  have diffB2 := diffB (m + 3)
  have diffB3 := diffB (m + 2)
  have diffB4 := diffB (m + 1)
  have diffB5 := diffB m
  have stepD0 := stepD (m + 5)
  push_cast at stepD0
  have stepD1 := stepD (m + 4)
  push_cast at stepD1
  have stepD2 := stepD (m + 3)
  push_cast at stepD2
  have stepD3 := stepD (m + 2)
  push_cast at stepD3
  have stepD4 := stepD (m + 1)
  push_cast at stepD4
  have stepE0 := stepE (m + 3)
  push_cast at stepE0
  have stepE1 := stepE (m + 2)
  push_cast at stepE1
  have stepE2 := stepE (m + 1)
  push_cast at stepE2
  have stepE3 := stepE m
  linear_combination
    (x * (x - 1) * (12 * x + 35)) * diffB0 +
    (6 * (x - 2) * (x - 1) * (4 * x - 103)) * diffB1 +
    (4 * (9 * x ^ 3 - 365 * x ^ 2 + 1618 * x - 2025)) * diffB2 +
    (-8 * (198 * x ^ 3 - 2474 * x ^ 2 + 9176 * x - 10575)) * diffB3 +
    (-48 * (x - 4) * (7 * x ^ 2 - 97 * x + 225)) * diffB4 +
    (32 * (x - 5) * (2 * x - 9) * (93 * x - 268)) * diffB5 +
    ((x - 1) * (12 * x + 35)) * stepD0 +
    (2 * (36 * x ^ 2 - 275 * x + 583)) * stepD1 +
    (12 * (27 * x ^ 2 - 287 * x + 629)) * stepD2 +
    (-8 * (x - 4) * (36 * x - 95)) * stepD3 +
    (-16 * (x - 5) * (93 * x - 268)) * stepD4 +
    (-x * (12 * x + 35)) * stepE0 +
    (-6 * (x - 1) * (4 * x - 103)) * stepE1 +
    (-12 * (7 * x ^ 2 - 97 * x + 225)) * stepE2 +
    (8 * (2 * x - 9) * (93 * x - 268)) * stepE3

set_option maxHeartbeats 1500000 in
private lemma part3 : ∀ n : ℕ, 6 ≤ n → reconstructedRec a n = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 6 m]
  unfold reconstructedRec
  dsimp only
  simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega, Nat.add_sub_cancel]
  push_cast
  set x : ℚ := (m : ℚ) + 6
  have diffA0 := diffA (m + 5)
  have diffA1 := diffA (m + 4)
  have diffA2 := diffA (m + 3)
  have diffA3 := diffA (m + 2)
  have diffA4 := diffA (m + 1)
  have diffA5 := diffA m
  have stepC0 := stepC (m + 5)
  push_cast at stepC0
  have stepC1 := stepC (m + 4)
  push_cast at stepC1
  have stepC2 := stepC (m + 3)
  push_cast at stepC2
  have stepC3 := stepC (m + 2)
  push_cast at stepC3
  have stepC4 := stepC (m + 1)
  push_cast at stepC4
  have stepB0 := stepB (m + 3)
  push_cast at stepB0
  have stepB1 := stepB (m + 2)
  push_cast at stepB1
  have stepB2 := stepB (m + 1)
  push_cast at stepB2
  have stepB3 := stepB m
  linear_combination
    (2 * x * (x + 1) * (6 * x - 77)) * diffA0 +
    (6 * x * (x - 1) * (4 * x + 63)) * diffA1 +
    (4 * (9 * x ^ 3 - 161 * x ^ 2 + 952 * x - 942)) * diffA2 +
    (-8 * (198 * x ^ 3 - 1604 * x ^ 2 + 4438 * x - 4257)) * diffA3 +
    (-48 * (x - 4) * (7 * x ^ 2 - 106 * x + 314)) * diffA4 +
    (32 * (x - 5) * (2 * x - 9) * (93 * x - 268)) * diffA5 +
    (2 * x * (6 * x - 77)) * stepC0 +
    (2 * (36 * x ^ 2 - 143 * x - 35)) * stepC1 +
    (12 * (27 * x ^ 2 - 158 * x + 279)) * stepC2 +
    (-8 * (36 * x ^ 2 - 179 * x + 36)) * stepC3 +
    (-16 * (x - 5) * (93 * x - 268)) * stepC4 +
    (-2 * x * (6 * x - 77)) * stepB0 +
    (-6 * (x - 1) * (4 * x + 63)) * stepB1 +
    (-12 * (7 * x ^ 2 - 106 * x + 314)) * stepB2 +
    (8 * (2 * x - 9) * (93 * x - 268)) * stepB3

end OMA.P_oeis_a129366_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a129366_c3.main :=
  ⟨OMA.P_oeis_a129366_c3.part1, OMA.P_oeis_a129366_c3.part2, OMA.P_oeis_a129366_c3.part3⟩
