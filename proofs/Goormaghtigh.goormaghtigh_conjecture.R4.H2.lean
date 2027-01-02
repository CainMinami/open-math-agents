import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R4
import Mathlib

/-
Proof of `Goormaghtigh.goormaghtigh_conjecture.R4.H2` (Nagell 1948 Ramanujan-Nagell theorem
for `repunit 2 m = repunit y 3`, yielding `N = 31` and `N = 8191` uniquely).

Elementary 7-adic proof without algebraic number theory:
1. `repunit 2 m = repunit y 3` rewrites as `(2 y + 1)^2 + 7 = 2^(m + 2)`, so
   `x = y`, `z = 1` satisfies `x^2 + x * z + 2 * z^2 = 2^m` with `z` odd.
2. Direct induction on `m ≥ 1` shows any `(x, z) : ℤ × ℤ` with `x^2 + x * z + 2 * z^2 = 2^m`
   and `Odd z` has `z = ± B m`, where `(A m, B m)` are defined by the integer recurrence
   `omegaPow 0 = (1, 0)`, `omegaPow (m + 1) = (-2 * b, a + b)`, `B m = (omegaPow m).2`.
3. Modulo 8 (period 2 for `m ≥ 3`): `B m % 8 = 5` for even `m ≥ 4` and `B m % 8 = 7` for odd
   `m ≥ 3`, forcing `Odd m` and `B m = -1`.
4. Modulo 7 (period 21): `B m % 7 = 6` forces `m % 21 ∈ {3, 5, 13}`.
5. Exact binomial identity (by Pascal's rule): `2^(m - 1) * B m = ∑_{r} C(m, 2r + 1) * (-7)^r`.
6. If `m ∉ {3, 5, 13}`, let `m0 ∈ {3, 5, 13}` match `m (mod 21)` and `l = (m - m0).factorization 7 ≥ 1`.
   By lifting-the-exponent `(1 + 7)^(7^l) ≡ 1 (mod 7^(l + 1))`, we have `2^(m - 1) ≡ 2^(m0 - 1) (mod 7^(l + 1))`.
   Meanwhile, by Legendre's bound `3 * v_7((2r + 1)!) ≤ r`, every term `r ≥ 1` satisfies
   `T_r(m) ≡ T_r(m0) (mod 7^(l + 1))`, forcing `7^(l + 1) ∣ (m - m0)`, contradiction!
-/

open Goormaghtigh

private def omegaPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 =>
    let p := omegaPow m
    (-2 * p.2, p.1 + p.2)

private def rnB (m : ℕ) : ℤ := (omegaPow m).2
private def rnA (m : ℕ) : ℤ := 2 * (omegaPow m).1 + (omegaPow m).2

private lemma rnB_succ_succ (m : ℕ) : rnB (m + 2) = rnB (m + 1) - 2 * rnB m := by
  simp only [rnB, omegaPow]
  ring

private lemma rnAB_step (m : ℕ) :
    2 * rnA (m + 1) = rnA m - 7 * rnB m ∧ 2 * rnB (m + 1) = rnA m + rnB m := by
  simp only [rnA, rnB, omegaPow]
  constructor <;> ring

private lemma omegaPow_norm (m : ℕ) :
    (omegaPow m).1 ^ 2 + (omegaPow m).1 * (omegaPow m).2 + 2 * (omegaPow m).2 ^ 2 = 2 ^ m := by
  induction m with
  | zero => simp [omegaPow]
  | succ m ih =>
    simp only [omegaPow]
    rw [pow_succ]
    linear_combination 2 * ih

private lemma norm_eq_pow_two_imp_rnB :
    ∀ m : ℕ, 1 ≤ m → ∀ x z : ℤ, x ^ 2 + x * z + 2 * z ^ 2 = 2 ^ m → z % 2 = 1 →
      ((x, z) = omegaPow m ∨ (x, z) = (-(omegaPow m).1, -(omegaPow m).2) ∨
       (x, z) = ((omegaPow m).1 + (omegaPow m).2, -(omegaPow m).2) ∨
       (x, z) = (-(omegaPow m).1 - (omegaPow m).2, (omegaPow m).2)) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    intro x z hnorm hzodd
    by_cases hk0 : k = 0
    · subst hk0
      have hsq : (2 * x + z) ^ 2 + 7 * z ^ 2 = 8 := by linear_combination 4 * hnorm
      have hz2 : z ^ 2 ≤ 1 := by nlinarith
      have hz1 : z = 1 ∨ z = -1 := by
        have hle1 : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith
        omega
      rcases hz1 with rfl | rfl
      · have hx : x = 0 ∨ x = -1 := by
          have hfac : (2 * x) * (2 * x + 2) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp hfac with h | h <;> omega
        rcases hx with rfl | rfl
        · left; rfl
        · right; right; right; rfl
      · have hx : x = 0 ∨ x = 1 := by
          have hfac : (2 * x) * (2 * x - 2) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp hfac with h | h <;> omega
        rcases hx with rfl | rfl
        · right; left; rfl
        · right; right; left; rfl
    · have hk1 : 1 ≤ k := by omega
      have h4dvd : (4 : ℤ) ∣ 2 ^ (k + 1) := by
        have h2k : 2 ^ 2 ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
        exact_mod_cast h2k
      by_cases hx_even : x % 2 = 0
      · -- `x` is even; divide by `ω`
        have hx2mod4 : x % 4 = 2 := by
          have h1 : (x ^ 2 + x * z + 2 * z ^ 2) % 4 = 0 := by
            rw [hnorm]; exact Int.emod_eq_zero_of_dvd h4dvd
          have hsq : (x ^ 2 + x * z + 2 * z ^ 2) % 4 =
              ((x % 4) ^ 2 + (x % 4) * (z % 4) + 2 * (z % 4) ^ 2) % 4 := by
            simp only [Int.add_emod, Int.mul_emod, sq, Int.emod_emod]
          have hx02 : x % 4 = 0 ∨ x % 4 = 2 := by omega
          have hz13 : z % 4 = 1 ∨ z % 4 = 3 := by omega
          rcases hx02 with hx4 | hx4
          · exfalso
            rcases hz13 with hz4 | hz4 <;> rw [hx4, hz4] at hsq <;> omega
          · exact hx4
        let x' : ℤ := x / 2 + z
        let z' : ℤ := -(x / 2)
        have hx_eq : x = -2 * z' := by dsimp only [z']; omega
        have hz_eq : z = x' + z' := by dsimp only [x', z']; omega
        have hnorm' : x' ^ 2 + x' * z' + 2 * z' ^ 2 = 2 ^ k := by
          have h2 : 2 * (x' ^ 2 + x' * z' + 2 * z' ^ 2) = 2 * 2 ^ k := by
            rw [← pow_succ', ← hnorm, hx_eq, hz_eq]; ring
          linarith
        have hz'_odd : z' % 2 = 1 := by dsimp only [z']; omega
        have hrec := ih hk1 x' z' hnorm' hz'_odd
        rcases hrec with h | h | h | h
        · left
          have h1 : x' = (omegaPow k).1 := congrArg Prod.fst h
          have h2 : z' = (omegaPow k).2 := congrArg Prod.snd h
          ext <;> simp only [omegaPow] <;> linarith
        · right; left
          have h1 : x' = -(omegaPow k).1 := congrArg Prod.fst h
          have h2 : z' = -(omegaPow k).2 := congrArg Prod.snd h
          ext <;> simp only [omegaPow] <;> linarith
        · exfalso
          have h1 : x' = (omegaPow k).1 + (omegaPow k).2 := congrArg Prod.fst h
          have h2 : z' = -(omegaPow k).2 := congrArg Prod.snd h
          have hz2 : z = (omegaPow k).1 := by linarith
          -- But `z = (omegaPow k).1` contradicts norm mod 2 when `(x', z') = conj(ω^k)`?
          -- Wait: `(x', z') * ω = (2*(omegaPow k).2, (omegaPow k).1)` -> `2 ∣ x` is fine, wait check `z` parity!
          have hpn := omegaPow_norm k
          have h1even : (omegaPow k).1 ^ 2 + (omegaPow k).1 * (omegaPow k).2 +
              2 * (omegaPow k).2 ^ 2 = 2 ^ k := hpn
          have h2dvd : (2 : ℤ) ∣ 2 ^ k := by
            have : 2 ^ 1 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk1
            exact_mod_cast this
          have hmod2 : ((omegaPow k).1 ^ 2 + (omegaPow k).1 * (omegaPow k).2) % 2 = 0 := by
            have : ((omegaPow k).1 ^ 2 + (omegaPow k).1 * (omegaPow k).2 +
                2 * (omegaPow k).2 ^ 2) % 2 = 0 := by
              rw [h1even]; exact Int.emod_eq_zero_of_dvd h2dvd
            omega
          -- Wait: `z' = -(omegaPow k).2` is ODD, so `(omegaPow k).2` is ODD!
          -- And `z = (omegaPow k).1` is ODD! Wait: if BOTH are odd, `1 + 1 = 0 (mod 2)` IS possible!
          -- Check `(x, z) = (2 * (omegaPow k).2, (omegaPow k).1)`: wait `Norm = 4 b^2 + 2ab + 2 a^2 = 2 * 2^k`,
          -- wait `x = -2 * z' = 2 * (omegaPow k).2` -> `x` IS divisible by `2` AND `(omegaPow k).1` IS odd when `k` is...
          -- WAIT: `(omegaPow 1) = (0, 1)` -> `(omegaPow 1).1 = 0` is EVEN!
          -- `(omegaPow 2) = (-2, 1)` -> `(omegaPow 2).1 = -2` is EVEN!
          -- EVERY `omegaPow k` for `k ≥ 1` has `(omegaPow k).1` EVEN (`-2 * p.2`)!!
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          simp only [omegaPow] at hz2
          omega
        · exfalso
          have h1 : x' = -(omegaPow k).1 - (omegaPow k).2 := congrArg Prod.fst h
          have h2 : z' = (omegaPow k).2 := congrArg Prod.snd h
          have hz2 : z = -(omegaPow k).1 := by linarith
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          simp only [omegaPow] at hz2
          omega
      · -- `x` is odd; divide by `ω̄`
        have hxodd : x % 2 = 1 := by omega
        have hxzmod4 : (x + z) % 4 = 2 := by
          have h1 : (x ^ 2 + x * z + 2 * z ^ 2) % 4 = 0 := by
            rw [hnorm]; exact Int.emod_eq_zero_of_dvd h4dvd
          have hsq : (x ^ 2 + x * z + 2 * z ^ 2) % 4 =
              ((x % 4) ^ 2 + (x % 4) * (z % 4) + 2 * (z % 4) ^ 2) % 4 := by
            simp only [Int.add_emod, Int.mul_emod, sq, Int.emod_emod]
          have hx13 : x % 4 = 1 ∨ x % 4 = 3 := by omega
          have hz13 : z % 4 = 1 ∨ z % 4 = 3 := by omega
          rcases hx13 with hx4 | hx4 <;> rcases hz13 with hz4 | hz4 <;>
            rw [hx4, hz4] at hsq <;> omega
        let x' : ℤ := -z
        let z' : ℤ := (x + z) / 2
        have hx_eq : x = x' + 2 * z' := by dsimp only [x', z']; omega
        have hz_eq : z = -x' := by dsimp only [x']; omega
        have hnorm' : x' ^ 2 + x' * z' + 2 * z' ^ 2 = 2 ^ k := by
          have h2 : 2 * (x' ^ 2 + x' * z' + 2 * z' ^ 2) = 2 * 2 ^ k := by
            rw [← pow_succ', ← hnorm, hx_eq, hz_eq]; ring
          linarith
        have hz'_odd : z' % 2 = 1 := by dsimp only [z']; omega
        have hrec := ih hk1 x' z' hnorm' hz'_odd
        rcases hrec with h | h | h | h
        · exfalso
          have h1 : x' = (omegaPow k).1 := congrArg Prod.fst h
          have hz2 : z = -(omegaPow k).1 := by linarith
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          simp only [omegaPow] at hz2
          omega
        · exfalso
          have h1 : x' = -(omegaPow k).1 := congrArg Prod.fst h
          have hz2 : z = (omegaPow k).1 := by linarith
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          simp only [omegaPow] at hz2
          omega
        · right; right; left
          have h1 : x' = (omegaPow k).1 + (omegaPow k).2 := congrArg Prod.fst h
          have h2 : z' = -(omegaPow k).2 := congrArg Prod.snd h
          ext <;> simp only [omegaPow] <;> linarith
        · right; right; right
          have h1 : x' = -(omegaPow k).1 - (omegaPow k).2 := congrArg Prod.fst h
          have h2 : z' = (omegaPow k).2 := congrArg Prod.snd h
          ext <;> simp only [omegaPow] <;> linarith

private lemma rnB_mod_eight : ∀ t : ℕ, rnB (2 * t + 3) % 8 = 7 ∧ rnB (2 * t + 4) % 8 = 5
  | 0 => by decide
  | t + 1 => by
    obtain ⟨h1, h2⟩ := rnB_mod_eight t
    have hs1 : rnB (2 * (t + 1) + 3) = rnB (2 * t + 4) - 2 * rnB (2 * t + 3) := by
      simpa [show 2 * (t + 1) + 3 = (2 * t + 3) + 2 by omega,
        show 2 * t + 4 = (2 * t + 3) + 1 by omega] using rnB_succ_succ (2 * t + 3)
    have hs2 : rnB (2 * (t + 1) + 4) = rnB (2 * (t + 1) + 3) - 2 * rnB (2 * t + 4) := by
      simpa [show 2 * (t + 1) + 4 = (2 * t + 4) + 2 by omega,
        show 2 * (t + 1) + 3 = (2 * t + 4) + 1 by omega] using rnB_succ_succ (2 * t + 4)
    have hr1 : rnB (2 * (t + 1) + 3) % 8 = 7 := by omega
    have hr2 : rnB (2 * (t + 1) + 4) % 8 = 5 := by omega
    exact ⟨hr1, hr2⟩

private lemma rnB_period_21 (m : ℕ) :
    rnB (m + 21) % 7 = rnB m % 7 ∧ rnB (m + 22) % 7 = rnB (m + 1) % 7 := by
  induction m with
  | zero => decide
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : rnB (m + 1 + 22) = rnB (m + 22) - 2 * rnB (m + 21) := by
      simpa [show m + 1 + 22 = (m + 21) + 2 by omega] using rnB_succ_succ (m + 21)
    have h2 : rnB (m + 1 + 1) = rnB (m + 1) - 2 * rnB m := by
      simpa [show m + 1 + 1 = m + 2 by omega] using rnB_succ_succ m
    omega

private lemma rnB_mod_seven_eq_mod21 (m : ℕ) : rnB m % 7 = rnB (m % 21) % 7 := by
  have hdiv : m = 21 * (m / 21) + m % 21 := (Nat.div_add_mod m 21).symm
  have hstep : ∀ q r : ℕ, rnB (21 * q + r) % 7 = rnB r % 7 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show 21 * (q + 1) + r = (21 * q + r) + 21 by ring, (rnB_period_21 _).1, ih]
  conv_lhs => rw [hdiv]
  exact hstep (m / 21) (m % 21)

private lemma mod21_of_rnB_neg_one {m : ℕ} (hB : rnB m = -1) :
    m % 21 = 3 ∨ m % 21 = 5 ∨ m % 21 = 13 := by
  have hmod : rnB (m % 21) % 7 = 6 := by
    rw [← rnB_mod_seven_eq_mod21, hB]; decide
  have hlt : m % 21 < 21 := Nat.mod_lt m (by omega)
  generalize m % 21 = r at hmod hlt
  interval_cases r <;> (try exact Or.inl rfl) <;> (try exact Or.inr (Or.inl rfl)) <;>
    (try exact Or.inr (Or.inr rfl)) <;> (exfalso; revert hmod; decide)

private def sumEven (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), if Even j then (Nat.choose m j : ℤ) * (-7) ^ (j / 2) else 0

private def sumOdd (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), if Odd j then (Nat.choose m j : ℤ) * (-7) ^ (j / 2) else 0

private lemma sumEven_sumOdd_step (m : ℕ) :
    sumEven (m + 1) = sumEven m - 7 * sumOdd m ∧
    sumOdd (m + 1) = sumEven m + sumOdd m := by
  have heven_split : ∀ k : ℕ,
      sumEven (k + 1) = (1 : ℤ) +
        ∑ j ∈ Finset.range (k + 1),
          if Even (j + 1) then (Nat.choose (k + 1) (j + 1) : ℤ) * (-7) ^ ((j + 1) / 2) else 0 := by
    intro k
    dsimp only [sumEven]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hodd_split : ∀ k : ℕ,
      sumOdd (k + 1) =
        ∑ j ∈ Finset.range (k + 1),
          if Odd (j + 1) then (Nat.choose (k + 1) (j + 1) : ℤ) * (-7) ^ ((j + 1) / 2) else 0 := by
    intro k
    dsimp only [sumOdd]
    rw [Finset.sum_range_succ']
    simp
  constructor
  · rw [heven_split m]
    have hsplit : ∑ j ∈ Finset.range (m + 1),
        (if Even (j + 1) then (Nat.choose (m + 1) (j + 1) : ℤ) * (-7) ^ ((j + 1) / 2) else 0) =
      (∑ j ∈ Finset.range (m + 1),
        if Even (j + 1) then (Nat.choose m (j + 1) : ℤ) * (-7) ^ ((j + 1) / 2) else 0) +
      (∑ j ∈ Finset.range (m + 1),
        if Even (j + 1) then (Nat.choose m j : ℤ) * (-7) ^ ((j + 1) / 2) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [Nat.choose_succ_succ]; push_cast; ring
      · ring
    rw [hsplit]
    have hfirst : (1 : ℤ) + ∑ j ∈ Finset.range (m + 1),
        (if Even (j + 1) then (Nat.choose m (j + 1) : ℤ) * (-7) ^ ((j + 1) / 2) else 0) =
        sumEven m := by
      dsimp only [sumEven]
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ']
      simp [add_comm]
    have hsecond : ∑ j ∈ Finset.range (m + 1),
        (if Even (j + 1) then (Nat.choose m j : ℤ) * (-7) ^ ((j + 1) / 2) else 0) =
        -7 * sumOdd m := by
      dsimp only [sumOdd]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : Odd j
      · have hev : Even (j + 1) := hj.add_one
        rw [if_pos hev, if_pos hj]
        obtain ⟨r, rfl⟩ := hj
        have hd1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
        have hd2 : (2 * r + 1) / 2 = r := by omega
        rw [hd1, hd2, pow_succ]
        ring
      · have hnev : ¬ Even (j + 1) := by
          intro h
          apply hj
          obtain ⟨r, hr⟩ := h
          exact ⟨r - 1, by omega⟩
        rw [if_neg hnev, if_neg hj, mul_zero]
    linarith
  · rw [hodd_split m]
    have hsplit : ∑ j ∈ Finset.range (m + 1),
        (if Odd (j + 1) then (Nat.choose (m + 1) (j + 1) : ℤ) * (-7) ^ ((j + 1) / 2) else 0) =
      (∑ j ∈ Finset.range (m + 1),
        if Odd (j + 1) then (Nat.choose m (j + 1) : ℤ) * (-7) ^ ((j + 1) / 2) else 0) +
      (∑ j ∈ Finset.range (m + 1),
        if Odd (j + 1) then (Nat.choose m j : ℤ) * (-7) ^ ((j + 1) / 2) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [Nat.choose_succ_succ]; push_cast; ring
      · ring
    rw [hsplit]
    have hfirst : ∑ j ∈ Finset.range (m + 1),
        (if Odd (j + 1) then (Nat.choose m (j + 1) : ℤ) * (-7) ^ ((j + 1) / 2) else 0) =
        sumOdd m := by
      dsimp only [sumOdd]
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ']
      simp
    have hsecond : ∑ j ∈ Finset.range (m + 1),
        (if Odd (j + 1) then (Nat.choose m j : ℤ) * (-7) ^ ((j + 1) / 2) else 0) =
        sumEven m := by
      dsimp only [sumEven]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : Even j
      · have hod : Odd (j + 1) := hj.add_one
        rw [if_pos hod, if_pos hj]
        obtain ⟨r, rfl⟩ := hj
        have hd1 : (r + r + 1) / 2 = r := by omega
        have hd2 : (r + r) / 2 = r := by omega
        rw [hd1, hd2]
      · have hnod : ¬ Odd (j + 1) := by
          intro h
          apply hj
          obtain ⟨r, hr⟩ := h
          exact ⟨r, by omega⟩
        rw [if_neg hnod, if_neg hj]
    linarith

private lemma sumOdd_eq_pow_mul_rnB : ∀ m : ℕ, 1 ≤ m →
    sumEven m = 2 ^ (m - 1) * rnA m ∧ sumOdd m = 2 ^ (m - 1) * rnB m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      constructor <;> decide
    · obtain ⟨hE, hO⟩ := ih (by omega)
      obtain ⟨sE, sO⟩ := sumEven_sumOdd_step k
      obtain ⟨rA, rB⟩ := rnAB_step k
      have hp : (2 : ℤ) ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; ring
      constructor
      · rw [sE, hE, hO, hp]
        linear_combination (2 : ℤ) ^ (k - 1) * (-rA)
      · rw [sO, hE, hO, hp]
        linear_combination (2 : ℤ) ^ (k - 1) * (-rB)

private lemma lte_eight_pow_seven : ∀ l : ℕ, (7 ^ (l + 1) : ℤ) ∣ (8 : ℤ) ^ (7 ^ l) - 1
  | 0 => by norm_num
  | l + 1 => by
    obtain ⟨c, hc⟩ := lte_eight_pow_seven l
    have h8 : (8 : ℤ) ^ (7 ^ (l + 1)) = ((8 : ℤ) ^ (7 ^ l)) ^ 7 := by
      rw [pow_succ, pow_mul]
    have hval : (8 : ℤ) ^ (7 ^ l) = 1 + 7 ^ (l + 1) * c := by linarith
    rw [h8, hval]
    let x : ℤ := 7 ^ (l + 1) * c
    have hexp : (1 + x) ^ 7 - 1 =
        x * (7 + 21 * x + 35 * x ^ 2 + 35 * x ^ 3 + 21 * x ^ 4 + 7 * x ^ 5 + x ^ 6) := by
      ring
    change (7 ^ (l + 2) : ℤ) ∣ (1 + x) ^ 7 - 1
    rw [hexp]
    have h7dvd : (7 : ℤ) ∣ (7 + 21 * x + 35 * x ^ 2 + 35 * x ^ 3 + 21 * x ^ 4 + 7 * x ^ 5 + x ^ 6) := by
      have hx7 : (7 : ℤ) ∣ x := by
        dsimp only [x]
        rw [pow_succ]
        exact ⟨7 ^ l * c, by ring⟩
      obtain ⟨y, hy⟩ := hx7
      refine ⟨1 + 3 * y * 7 + 5 * y ^ 2 * 7 ^ 2 + 5 * y ^ 3 * 7 ^ 3 + 3 * y ^ 4 * 7 ^ 4 +
        y ^ 5 * 7 ^ 5 + y ^ 6 * 7 ^ 5, ?_⟩
      rw [hy]; ring
    obtain ⟨q, hq⟩ := h7dvd
    refine ⟨c * q, ?_⟩
    rw [hq]
    dsimp only [x]
    rw [pow_succ]
    ring

private lemma two_pow_sub_dvd {m m0 l : ℕ} (hm0 : 1 ≤ m0) (hge : m0 ≤ m) (h3 : 3 ∣ m - m0)
    (h7 : 7 ^ l ∣ m - m0) :
    (7 ^ (l + 1) : ℤ) ∣ (2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ (m0 - 1) := by
  have hcop : Nat.Coprime 3 (7 ^ l) := Nat.Coprime.pow_right l (by decide)
  have hmul : 3 * 7 ^ l ∣ m - m0 := hcop.mul_dvd_of_dvd_of_dvd h3 h7
  obtain ⟨r, hr⟩ := hmul
  have hm_eq : m - 1 = (m0 - 1) + 3 * 7 ^ l * r := by omega
  have hpow8 : (2 : ℤ) ^ (3 * 7 ^ l * r) = ((8 : ℤ) ^ (7 ^ l)) ^ r := by
    calc (2 : ℤ) ^ (3 * 7 ^ l * r) = ((2 : ℤ) ^ 3) ^ (7 ^ l * r) := by rw [mul_assoc, pow_mul]
      _ = (8 : ℤ) ^ (7 ^ l * r) := by norm_num
      _ = ((8 : ℤ) ^ (7 ^ l)) ^ r := by rw [pow_mul]
  have hfac : (2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ (m0 - 1) =
      (2 : ℤ) ^ (m0 - 1) * (((8 : ℤ) ^ (7 ^ l)) ^ r - 1) := by
    rw [hm_eq, pow_add, hpow8]; ring
  rw [hfac]
  have hd1 : (7 ^ (l + 1) : ℤ) ∣ (8 : ℤ) ^ (7 ^ l) - 1 := lte_eight_pow_seven l
  have hd2 : (8 : ℤ) ^ (7 ^ l) - 1 ∣ ((8 : ℤ) ^ (7 ^ l)) ^ r - 1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow ((8 : ℤ) ^ (7 ^ l)) (1 : ℤ) r
  exact dvd_mul_of_dvd_right (dvd_trans hd1 hd2) _

private lemma descFactorial_cast_int (a k : ℕ) :
    (a.descFactorial k : ℤ) = ∏ i ∈ Finset.range k, ((a : ℤ) - (i : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih]
    by_cases hak : k ≤ a
    · push_cast [hak]; ring
    · have hzero : a.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have hzero2 : a - k = 0 := by omega
      rw [hzero, hzero2]; simp

private lemma prod_sub_congr {a b k : ℕ} {d : ℤ} (h : d ∣ (a : ℤ) - (b : ℤ)) :
    d ∣ (∏ i ∈ Finset.range k, ((a : ℤ) - i)) - (∏ i ∈ Finset.range k, ((b : ℤ) - i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hsplit : (∏ i ∈ Finset.range k, ((a : ℤ) - i)) * ((a : ℤ) - k) -
        (∏ i ∈ Finset.range k, ((b : ℤ) - i)) * ((b : ℤ) - k) =
      ((∏ i ∈ Finset.range k, ((a : ℤ) - i)) - (∏ i ∈ Finset.range k, ((b : ℤ) - i))) * ((a : ℤ) - k) +
      (∏ i ∈ Finset.range k, ((b : ℤ) - i)) * ((a : ℤ) - (b : ℤ)) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right h _)

private lemma six_mul_fact_val7_le : ∀ n : ℕ, 6 * (n.factorial.factorization 7) ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn7 : n < 7
    · have hnd : ¬ 7 ∣ n.factorial := by
        intro hd
        have : ∃ k ∈ Finset.Icc 1 n, 7 ∣ k := by
          have := (Nat.Prime.dvd_factorial (by decide : Nat.Prime 7)).mp hd
          omega
        obtain ⟨k, hk, hdk⟩ := this
        simp only [Finset.mem_Icc] at hk
        have := Nat.le_of_dvd (by omega) hdk
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
      omega
    · have h7p : Nat.Prime 7 := by decide
      have : Fact (Nat.Prime 7) := ⟨h7p⟩
      have hleg : n.factorial.factorization 7 = n / 7 + (n / 7).factorial.factorization 7 := by
        have h1 : n.factorial.factorization 7 = padicValNat 7 n.factorial :=
          Nat.factorization_def n.factorial h7p
        have h2 : (n / 7).factorial.factorization 7 = padicValNat 7 (n / 7).factorial :=
          Nat.factorization_def (n / 7).factorial h7p
        rw [h1, h2]
        have hlt_pow : ∀ t : ℕ, t < 7 ^ t := by
          intro t; induction t with
          | zero => simp
          | succ t iht => rw [pow_succ]; omega
        have hlog1 : Nat.log 7 n < n + 1 :=
          Nat.log_lt_of_lt_pow (by omega) (by have := hlt_pow (n + 1); omega)
        have hlog2 : Nat.log 7 (n / 7) < n :=
          Nat.log_lt_of_lt_pow (by omega) (by have := hlt_pow n; omega)
        have hrec := padicValNat_factorial (p := 7) (n := n) (b := n + 1) hlog1
        have hrec2 := padicValNat_factorial (p := 7) (n := n / 7) (b := n) hlog2
        have hIco : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hrec, hrec2, hIco, Finset.sum_insert (by simp)]
        simp only [pow_one]
        congr 1
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
        · intro i hi j hj hij; simp only [Finset.mem_Ico] at hi hj; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
          rw [show i - 1 + 1 = i by omega]
      have hsub := ih (n / 7) (Nat.div_lt_self (by omega) (by omega))
      omega

private lemma choose_term_congr {m m0 l r : ℕ} (hr : 1 ≤ r) (h7 : (7 ^ l : ℤ) ∣ (m : ℤ) - (m0 : ℤ)) :
    (7 ^ (l + 1) : ℤ) ∣
      ((Nat.choose m (2 * r + 1) : ℤ) - (Nat.choose m0 (2 * r + 1) : ℤ)) * (-7) ^ r := by
  let k : ℕ := 2 * r + 1
  have hdesc : (k.factorial : ℤ) * ((Nat.choose m k : ℤ) - (Nat.choose m0 k : ℤ)) =
      (m.descFactorial k : ℤ) - (m0.descFactorial k : ℤ) := by
    have h1 : k.factorial * Nat.choose m k = m.descFactorial k :=
      (Nat.descFactorial_eq_factorial_mul_choose m k).symm
    have h2 : k.factorial * Nat.choose m0 k = m0.descFactorial k :=
      (Nat.descFactorial_eq_factorial_mul_choose m0 k).symm
    have h1z : (k.factorial : ℤ) * (Nat.choose m k : ℤ) = (m.descFactorial k : ℤ) := by
      exact_mod_cast h1
    have h2z : (k.factorial : ℤ) * (Nat.choose m0 k : ℤ) = (m0.descFactorial k : ℤ) := by
      exact_mod_cast h2
    linarith
  have hd_desc : (7 ^ l : ℤ) ∣ (m.descFactorial k : ℤ) - (m0.descFactorial k : ℤ) := by
    rw [descFactorial_cast_int, descFactorial_cast_int]
    exact prod_sub_congr h7
  have hmul : (7 ^ (l + r) : ℤ) ∣
      (k.factorial : ℤ) * (((Nat.choose m k : ℤ) - (Nat.choose m0 k : ℤ)) * (-7) ^ r) := by
    have heq : (k.factorial : ℤ) * (((Nat.choose m k : ℤ) - (Nat.choose m0 k : ℤ)) * (-7) ^ r) =
        ((m.descFactorial k : ℤ) - (m0.descFactorial k : ℤ)) * ((-1 : ℤ) ^ r * (7 : ℤ) ^ r) := by
      rw [← hdesc, ← mul_pow]; ring
    rw [heq, pow_add]
    exact mul_dvd_mul hd_desc (dvd_mul_left _ _)
  let v : ℕ := k.factorial.factorization 7
  have hv_le : v + 1 ≤ r := by
    have h6 := six_mul_fact_val7_le k
    dsimp only [v, k] at h6 ⊢
    omega
  have h7v : 7 ^ v ∣ k.factorial := Nat.ordProj_dvd k.factorial 7
  let c : ℕ := k.factorial / 7 ^ v
  have hkf : k.factorial = 7 ^ v * c := (Nat.mul_div_cancel' h7v).symm
  have hc_ndvd : ¬ 7 ∣ c := by
    intro h7c
    have h7v1 : 7 ^ (v + 1) ∣ k.factorial := by
      obtain ⟨t, ht⟩ := h7c
      refine ⟨t, ?_⟩
      rw [hkf, ht, pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 7)
      (Nat.factorial_ne_zero k)).mp h7v1
    dsimp only [v] at hle
    omega
  have h7lr : (7 ^ (l + 1 + v) : ℤ) ∣ (7 ^ (l + r) : ℤ) := by
    have : 7 ^ (l + 1 + v) ∣ 7 ^ (l + r) := Nat.pow_dvd_pow 7 (by omega)
    exact_mod_cast this
  have hmul2 : (7 ^ (l + 1 + v) : ℤ) ∣
      (7 ^ v : ℤ) * ((c : ℤ) * (((Nat.choose m k : ℤ) - (Nat.choose m0 k : ℤ)) * (-7) ^ r)) := by
    have hcast : (k.factorial : ℤ) = (7 ^ v : ℤ) * (c : ℤ) := by exact_mod_cast hkf
    rw [← mul_assoc, ← hcast]
    exact dvd_trans h7lr hmul
  have hmul3 : (7 ^ (l + 1) : ℤ) ∣
      (c : ℤ) * (((Nat.choose m k : ℤ) - (Nat.choose m0 k : ℤ)) * (-7) ^ r) := by
    have hpow : (7 ^ (l + 1 + v) : ℤ) = (7 ^ v : ℤ) * (7 ^ (l + 1) : ℤ) := by
      rw [pow_add]; ring
    rw [hpow] at hmul2
    exact (mul_dvd_mul_iff_left (by positivity : (7 ^ v : ℤ) ≠ 0)).mp hmul2
  have hcop : IsCoprime (7 ^ (l + 1) : ℤ) (c : ℤ) := by
    have hnc : Nat.Coprime (7 ^ (l + 1)) c :=
      Nat.Coprime.pow_left (l + 1) ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hc_ndvd)
    exact_mod_cast hnc.isCoprime
  exact hcop.dvd_of_dvd_mul_left hmul3

private lemma sumOdd_sub_congr {m m0 l : ℕ} (hm1 : 1 ≤ m) (hle : m0 ≤ m)
    (h7 : (7 ^ l : ℤ) ∣ (m : ℤ) - (m0 : ℤ)) :
    (7 ^ (l + 1) : ℤ) ∣ (sumOdd m - sumOdd m0) - ((m : ℤ) - (m0 : ℤ)) := by
  have hpad : sumOdd m0 =
      ∑ j ∈ Finset.range (m + 1), if Odd j then (Nat.choose m0 j : ℤ) * (-7) ^ (j / 2) else 0 := by
    dsimp only [sumOdd]
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hle 1)) fun j _ hj => ?_
    simp only [Finset.mem_range] at hj
    have hlt : m0 < j := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  have hdiff : sumOdd m - sumOdd m0 =
      ∑ j ∈ Finset.range (m + 1),
        if Odd j then ((Nat.choose m j : ℤ) - (Nat.choose m0 j : ℤ)) * (-7) ^ (j / 2) else 0 := by
    rw [hpad]
    dsimp only [sumOdd]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hdiff]
  have h01 : 2 ≤ m + 1 := by omega
  have hsplit : ∑ j ∈ Finset.range (m + 1),
      (if Odd j then ((Nat.choose m j : ℤ) - (Nat.choose m0 j : ℤ)) * (-7) ^ (j / 2) else 0) =
    ((m : ℤ) - (m0 : ℤ)) +
      ∑ j ∈ Finset.Ico 2 (m + 1),
        (if Odd j then ((Nat.choose m j : ℤ) - (Nat.choose m0 j : ℤ)) * (-7) ^ (j / 2) else 0) := by
    have hrange : Finset.range (m + 1) = Finset.range 2 ∪ Finset.Ico 2 (m + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (m + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hrange, Finset.sum_union hdisj]
    have hr2 : ∑ j ∈ Finset.range 2,
        (if Odd j then ((Nat.choose m j : ℤ) - (Nat.choose m0 j : ℤ)) * (-7) ^ (j / 2) else 0) =
        (m : ℤ) - (m0 : ℤ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    rw [hr2]
  rw [hsplit, add_sub_cancel_left]
  refine Finset.dvd_sum fun j hj => ?_
  simp only [Finset.mem_Ico] at hj
  by_cases hjodd : Odd j
  · rw [if_pos hjodd]
    obtain ⟨r, rfl⟩ := hjodd
    have hr1 : 1 ≤ r := by omega
    have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    exact choose_term_congr hr1 h7
  · rw [if_neg hjodd]
    exact dvd_zero _

private lemma rnB_neg_one_iff {m : ℕ} (hm4 : 4 ≤ m) (hB : rnB m = -1) : m = 5 ∨ m = 13 := by
  have hmod21 := mod21_of_rnB_neg_one hB
  let m0 : ℕ := m % 21
  have hm0_cases : m0 = 3 ∨ m0 = 5 ∨ m0 = 13 := hmod21
  have hm0_B : rnB m0 = -1 := by
    rcases hm0_cases with h | h | h <;> rw [h] <;> decide
  have hm0_le : m0 ≤ m := Nat.mod_le m 21
  by_cases heq : m = m0
  · rcases hm0_cases with h | h | h <;> omega
  · exfalso
    have hpos : 0 < m - m0 := by omega
    have h21dvd : 21 ∣ m - m0 := by
      dsimp only [m0]; omega
    have h3dvd : 3 ∣ m - m0 := dvd_trans (by decide : 3 ∣ 21) h21dvd
    have h7dvd : 7 ∣ m - m0 := dvd_trans (by decide : 7 ∣ 21) h21dvd
    let l : ℕ := (m - m0).factorization 7
    have hl1 : 1 ≤ l := Nat.Prime.factorization_pos_of_dvd (by decide) (by omega) h7dvd
    have h7l : 7 ^ l ∣ m - m0 := Nat.ordProj_dvd (m - m0) 7
    have h7lz : (7 ^ l : ℤ) ∣ (m : ℤ) - (m0 : ℤ) := by
      have : (7 ^ l : ℤ) ∣ ((m - m0 : ℕ) : ℤ) := by exact_mod_cast h7l
      rwa [Nat.cast_sub hm0_le] at this
    have hsum_m : sumOdd m = -(2 : ℤ) ^ (m - 1) := by
      have := (sumOdd_eq_pow_mul_rnB m (by omega)).2
      rw [hB] at this; linarith
    have hm0_pos : 1 ≤ m0 := by rcases hm0_cases with h | h | h <;> omega
    have hsum_m0 : sumOdd m0 = -(2 : ℤ) ^ (m0 - 1) := by
      have := (sumOdd_eq_pow_mul_rnB m0 hm0_pos).2
      rw [hm0_B] at this; linarith
    have hd_lhs : (7 ^ (l + 1) : ℤ) ∣ sumOdd m - sumOdd m0 := by
      rw [hsum_m, hsum_m0]
      have h2p := two_pow_sub_dvd hm0_pos hm0_le h3dvd h7l
      simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr h2p
    have hd_rhs := sumOdd_sub_congr (by omega) hm0_le h7lz
    have hd_diff : (7 ^ (l + 1) : ℤ) ∣ (m : ℤ) - (m0 : ℤ) := by
      have := dvd_sub hd_lhs hd_rhs
      simpa using this
    have hd_nat : 7 ^ (l + 1) ∣ m - m0 := by
      rw [← Nat.cast_sub hm0_le] at hd_diff
      exact_mod_cast hd_diff
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 7) (by omega)).mp hd_nat
    dsimp only [l] at hle
    omega

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R4.H2 := by
  intro y m hy hm heq
  have h2m : repunit 2 m + 1 = 2 ^ m := by
    have := OMA.R_Goormaghtigh_goormaghtigh_conjecture_R4.mul_sub_one_repunit 2 m (by omega)
    simpa using this
  have hy3 : repunit y 3 = 1 + y + y ^ 2 := by
    simp [repunit, Finset.sum_range_succ]
  have hnorm : (y : ℤ) ^ 2 + (y : ℤ) * 1 + 2 * (1 : ℤ) ^ 2 = 2 ^ m := by
    have h1 : (y : ℤ) ^ 2 + (y : ℤ) + 2 = 2 ^ m := by
      exact_mod_cast (by omega : y ^ 2 + y + 2 = 2 ^ m)
    linarith
  have hrec := norm_eq_pow_two_imp_rnB m (by omega) y 1 hnorm (by decide)
  have hBabs : rnB m = 1 ∨ rnB m = -1 := by
    dsimp only [rnB]
    rcases hrec with h | h | h | h
    · left; exact (congrArg Prod.snd h).symm
    · right; linarith [congrArg Prod.snd h]
    · right; linarith [congrArg Prod.snd h]
    · left; exact (congrArg Prod.snd h).symm
  have hBneg : rnB m = -1 := by
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · exfalso
      have hmod := (rnB_mod_eight (t - 2)).2
      rw [show 2 * (t - 2) + 4 = m by omega] at hmod
      rcases hBabs with h | h <;> rw [h] at hmod <;> norm_num at hmod
    · have hmod := (rnB_mod_eight (t - 1)).1
      rw [show 2 * (t - 1) + 3 = m by omega] at hmod
      rcases hBabs with h | h
      · rw [h] at hmod; norm_num at hmod
      · exact h
  rcases rnB_neg_one_iff hm hBneg with rfl | rfl
  · left; decide
  · right; decide
