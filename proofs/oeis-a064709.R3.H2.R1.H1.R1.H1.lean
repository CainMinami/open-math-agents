import OMAReductions.R_oeis_a064709_R3_H2_R1_H1_R1

/-!
Both conics are orbits of a linear recurrence, reached by descending to (1, 1).
On the factor-five orbit, divisibility by 3 brings in the prime 7.
On the factor-seven orbit, a term past 27 exceeds 81, so divisibility by 81
brings in the prime 19.
-/

open OMA.R_oeis_a064709_R3_H2_R1_H1_R1

def xS : ℕ → ℕ
  | 0 => 1
  | 1 => 27
  | n + 2 => 26 * xS (n + 1) - xS n

def yS : ℕ → ℕ
  | 0 => 1
  | 1 => 25
  | n + 2 => 26 * yS (n + 1) - yS n

def zS : ℕ → ℕ
  | 0 => 1
  | 1 => 21
  | n + 2 => 22 * zS (n + 1) - zS n

def wS : ℕ → ℕ
  | 0 => 1
  | 1 => 23
  | n + 2 => 22 * wS (n + 1) - wS n

def t81 : ℕ → ℕ
  | 0 => 1 | 1 => 27 | 2 => 53 | 3 => 55 | 4 => 0
  | 5 => 26 | 6 => 28 | 7 => 54 | 8 => 80 | _ => 0

def t19 : ℕ → ℕ
  | 0 => 1 | 1 => 8 | 2 => 17 | 3 => 16 | 4 => 0
  | 5 => 3 | 6 => 2 | 7 => 11 | 8 => 18 | _ => 0

def t21 : ℕ → ℕ
  | 0 => 1 | 1 => 0 | 2 => 20 | 3 => 20 | 4 => 0 | 5 => 1 | _ => 0

lemma xS_lt : ∀ n, xS n < xS (n + 1) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hdef : xS (n + 2) = 26 * xS (n + 1) - xS n := by simp [xS]
    have hleN : xS n ≤ 26 * xS (n + 1) :=
      (le_of_lt ih).trans (Nat.le_mul_of_pos_left (xS (n + 1)) (by decide))
    rw [hdef]
    suffices hgt : (xS (n + 1) : ℤ) < ↑(26 * xS (n + 1) - xS n) by exact_mod_cast hgt
    rw [Nat.cast_sub hleN]
    omega

lemma yS_lt : ∀ n, yS n < yS (n + 1) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hdef : yS (n + 2) = 26 * yS (n + 1) - yS n := by simp [yS]
    have hleN : yS n ≤ 26 * yS (n + 1) :=
      (le_of_lt ih).trans (Nat.le_mul_of_pos_left (yS (n + 1)) (by decide))
    rw [hdef]
    suffices hgt : (yS (n + 1) : ℤ) < ↑(26 * yS (n + 1) - yS n) by exact_mod_cast hgt
    rw [Nat.cast_sub hleN]
    omega

lemma zS_lt : ∀ n, zS n < zS (n + 1) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hdef : zS (n + 2) = 22 * zS (n + 1) - zS n := by simp [zS]
    have hleN : zS n ≤ 22 * zS (n + 1) :=
      (le_of_lt ih).trans (Nat.le_mul_of_pos_left (zS (n + 1)) (by decide))
    rw [hdef]
    suffices hgt : (zS (n + 1) : ℤ) < ↑(22 * zS (n + 1) - zS n) by exact_mod_cast hgt
    rw [Nat.cast_sub hleN]
    omega

lemma wS_lt : ∀ n, wS n < wS (n + 1) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hdef : wS (n + 2) = 22 * wS (n + 1) - wS n := by simp [wS]
    have hleN : wS n ≤ 22 * wS (n + 1) :=
      (le_of_lt ih).trans (Nat.le_mul_of_pos_left (wS (n + 1)) (by decide))
    rw [hdef]
    suffices hgt : (wS (n + 1) : ℤ) < ↑(22 * wS (n + 1) - wS n) by exact_mod_cast hgt
    rw [Nat.cast_sub hleN]
    omega

lemma xS_two : xS 2 = 701 := by
  simp [xS]

lemma xS_ge (n : ℕ) (hn : 2 ≤ n) : 701 ≤ xS n := by
  induction n, hn using Nat.le_induction with
  | base => simp [xS_two]
  | succ n hn ih =>
    have := xS_lt n
    omega

lemma xy_step (n : ℕ) :
    xS (n + 1) = 13 * xS n + 14 * yS n ∧ yS (n + 1) = 12 * xS n + 13 * yS n := by
  induction n with
  | zero => simp [xS, yS]
  | succ n ih =>
    obtain ⟨ihx, ihy⟩ := ih
    have hxdef : xS (n + 2) = 26 * xS (n + 1) - xS n := by simp [xS]
    have hydef : yS (n + 2) = 26 * yS (n + 1) - yS n := by simp [yS]
    have hxle : xS n ≤ 26 * xS (n + 1) := by
      have := xS_lt n
      omega
    have hyle : yS n ≤ 26 * yS (n + 1) := by
      have := yS_lt n
      omega
    refine ⟨?_, ?_⟩
    · rw [hxdef, ihx, ihy]; omega
    · rw [hydef, ihx, ihy]; omega

lemma zw_step (n : ℕ) :
    zS (n + 1) = 11 * zS n + 10 * wS n ∧ wS (n + 1) = 12 * zS n + 11 * wS n := by
  induction n with
  | zero => simp [zS, wS]
  | succ n ih =>
    obtain ⟨ihx, ihy⟩ := ih
    have hxdef : zS (n + 2) = 22 * zS (n + 1) - zS n := by simp [zS]
    have hydef : wS (n + 2) = 22 * wS (n + 1) - wS n := by simp [wS]
    have hxle : zS n ≤ 22 * zS (n + 1) := by
      have := zS_lt n
      omega
    have hyle : wS n ≤ 22 * wS (n + 1) := by
      have := wS_lt n
      omega
    refine ⟨?_, ?_⟩
    · rw [hxdef, ihx, ihy]; omega
    · rw [hydef, ihx, ihy]; omega

lemma lin_sub_mod {coef a b r1 r0 m : ℕ} (_hm : 0 < m)
    (ha : a % m = r1) (hb : b % m = r0) (hr1 : r1 < m) (hr0 : r0 < m)
    (hle : b ≤ coef * a) :
    (coef * a - b) % m = (coef * r1 % m + m - r0) % m := by
  have ha' : a ≡ r1 [MOD m] := by
    rw [Nat.ModEq, ha, Nat.mod_eq_of_lt hr1]
  have hb' : b ≡ r0 [MOD m] := by
    rw [Nat.ModEq, hb, Nat.mod_eq_of_lt hr0]
  have hsum : coef * a + m ≡ coef * r1 % m + m [MOD m] :=
    (((ha'.mul_left coef).trans (Nat.mod_modEq (coef * r1) m).symm).add_right m)
  have hsub := Nat.ModEq.sub (a := coef * a + m) (b := coef * r1 % m + m)
    (c := b) (d := r0) (n := m) (by omega) (by omega) hsum hb'
  have hshift : coef * a + m - b = coef * a - b + m := by omega
  rw [hshift] at hsub
  have hdrop : coef * a - b + m ≡ coef * a - b [MOD m] := by
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
  have hcong := hdrop.symm.trans hsub
  rw [Nat.ModEq] at hcong
  simpa [Nat.mod_mod] using hcong

lemma t81_lt (i : ℕ) (hi : i < 9) : t81 i < 81 := by
  interval_cases i <;> decide

lemma t19_lt (i : ℕ) (hi : i < 9) : t19 i < 19 := by
  interval_cases i <;> decide

lemma t21_lt (i : ℕ) (hi : i < 6) : t21 i < 21 := by
  interval_cases i <;> decide

lemma succ_mod9 (n : ℕ) : (n + 1) % 9 = (n % 9 + 1) % 9 := by
  simp [Nat.add_mod]

lemma add2_mod9 (n : ℕ) : (n + 2) % 9 = (n % 9 + 2) % 9 := by
  simp [Nat.add_mod]

lemma succ_mod6 (n : ℕ) : (n + 1) % 6 = (n % 6 + 1) % 6 := by
  simp [Nat.add_mod]

lemma add2_mod6 (n : ℕ) : (n + 2) % 6 = (n % 6 + 2) % 6 := by
  simp [Nat.add_mod]

lemma step81 (i : ℕ) (hi : i < 9) :
    (26 * t81 ((i + 1) % 9) % 81 + 81 - t81 i) % 81 = t81 ((i + 2) % 9) := by
  interval_cases i <;> simp [t81]

lemma step19 (i : ℕ) (hi : i < 9) :
    (26 * t19 ((i + 1) % 9) % 19 + 19 - t19 i) % 19 = t19 ((i + 2) % 9) := by
  interval_cases i <;> simp [t19]

lemma step21 (i : ℕ) (hi : i < 6) :
    (22 * t21 ((i + 1) % 6) % 21 + 21 - t21 i) % 21 = t21 ((i + 2) % 6) := by
  interval_cases i <;> simp [t21]

lemma xS_mod81 (n : ℕ) : xS n % 81 = t81 (n % 9) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [xS, t81]
    | 1 => simp [xS, t81]
    | n + 2 =>
      have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      have hdef : xS (n + 2) = 26 * xS (n + 1) - xS n := by simp [xS]
      have hle : xS n ≤ 26 * xS (n + 1) := by
        have := xS_lt n
        omega
      have hlt : n % 9 < 9 := Nat.mod_lt _ (by decide)
      have hlt1 : (n + 1) % 9 < 9 := Nat.mod_lt _ (by decide)
      rw [hdef, lin_sub_mod (m := 81) (by decide) ih1 ih0 (t81_lt _ hlt1) (t81_lt _ hlt) hle,
        succ_mod9, add2_mod9]
      exact step81 (n % 9) hlt

lemma xS_mod19 (n : ℕ) : xS n % 19 = t19 (n % 9) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [xS, t19]
    | 1 => simp [xS, t19]
    | n + 2 =>
      have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      have hdef : xS (n + 2) = 26 * xS (n + 1) - xS n := by simp [xS]
      have hle : xS n ≤ 26 * xS (n + 1) := by
        have := xS_lt n
        omega
      have hlt : n % 9 < 9 := Nat.mod_lt _ (by decide)
      have hlt1 : (n + 1) % 9 < 9 := Nat.mod_lt _ (by decide)
      rw [hdef, lin_sub_mod (m := 19) (by decide) ih1 ih0 (t19_lt _ hlt1) (t19_lt _ hlt) hle,
        succ_mod9, add2_mod9]
      exact step19 (n % 9) hlt

lemma zS_mod21 (n : ℕ) : zS n % 21 = t21 (n % 6) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [zS, t21]
    | 1 => simp [zS, t21]
    | n + 2 =>
      have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      have hdef : zS (n + 2) = 22 * zS (n + 1) - zS n := by simp [zS]
      have hle : zS n ≤ 22 * zS (n + 1) := by
        have := zS_lt n
        omega
      have hlt : n % 6 < 6 := Nat.mod_lt _ (by decide)
      have hlt1 : (n + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
      rw [hdef, lin_sub_mod (m := 21) (by decide) ih1 ih0 (t21_lt _ hlt1) (t21_lt _ hlt) hle,
        succ_mod6, add2_mod6]
      exact step21 (n % 6) hlt

lemma eightyone_iff (n : ℕ) : 81 ∣ xS n ↔ n % 9 = 4 := by
  constructor
  · intro hd
    have hz : xS n % 81 = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [xS_mod81] at hz
    have hlt : n % 9 < 9 := Nat.mod_lt _ (by decide)
    interval_cases n % 9 <;> simp [t81] at hz <;> omega
  · intro hn
    have : xS n % 81 = 0 := by simpa [t81, hn] using xS_mod81 n
    exact Nat.dvd_of_mod_eq_zero this

lemma nineteen_iff (n : ℕ) : 19 ∣ xS n ↔ n % 9 = 4 := by
  constructor
  · intro hd
    have hz : xS n % 19 = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [xS_mod19] at hz
    have hlt : n % 9 < 9 := Nat.mod_lt _ (by decide)
    interval_cases n % 9 <;> simp [t19] at hz <;> omega
  · intro hn
    have : xS n % 19 = 0 := by simpa [t19, hn] using xS_mod19 n
    exact Nat.dvd_of_mod_eq_zero this

lemma not_pow7 (n : ℕ) (hn : 2 ≤ n) : ¬ ∃ k, xS n = 3 ^ k := by
  intro ⟨k, hk⟩
  have hge := xS_ge n hn
  have hk4 : 4 ≤ k := by
    by_contra hk3
    interval_cases k <;> simp [hk] at hge
  have h81 : 81 ∣ xS n := by
    rw [hk, show (81 : ℕ) = 3 ^ 4 by norm_num]
    exact pow_dvd_pow 3 hk4
  have h19 : 19 ∣ 3 ^ k := by
    rw [← hk]
    exact (nineteen_iff n).2 ((eightyone_iff n).1 h81)
  have hdiv : 19 ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 19) h19
  omega

lemma zS_ge (n : ℕ) (hn : 1 ≤ n) : 21 ≤ zS n := by
  induction n, hn using Nat.le_induction with
  | base => simp [zS]
  | succ n hn ih =>
    exact le_trans ih (le_of_lt (zS_lt n))

lemma not_pow5 (n : ℕ) (hn : 1 ≤ n) : ¬ ∃ k, zS n = 3 ^ k := by
  intro ⟨k, hk⟩
  have hmod := zS_mod21 n
  have hge : 21 ≤ zS n := zS_ge n hn
  by_cases hzero : t21 (n % 6) = 0
  · have h21 : 21 ∣ zS n := by
      have : zS n % 21 = 0 := by simpa [hmod, hzero]
      exact Nat.dvd_of_mod_eq_zero this
    have h7 : 7 ∣ 3 ^ k := by
      have : 7 ∣ zS n := dvd_trans (by decide : 7 ∣ 21) h21
      rwa [hk] at this
    have : 7 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_seven h7
    omega
  · have hr : zS n % 21 = t21 (n % 6) := hmod
    have hlt : n % 6 < 6 := Nat.mod_lt _ (by decide)
    have hnot : ¬ 3 ∣ zS n := by
      intro hd
      have hzero3 : zS n % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
      interval_cases h : n % 6
      · have : zS n % 21 = 1 := by simpa [t21, h] using hr
        have heq : zS n = 21 * (zS n / 21) + 1 := by
          have := Nat.div_add_mod (zS n) 21
          omega
        rw [heq, Nat.add_mod, Nat.mul_mod] at hzero3
        norm_num at hzero3
      · simp [t21, h] at hzero
      · have : zS n % 21 = 20 := by simpa [t21, h] using hr
        have heq : zS n = 21 * (zS n / 21) + 20 := by
          have := Nat.div_add_mod (zS n) 21
          omega
        rw [heq, Nat.add_mod, Nat.mul_mod] at hzero3
        norm_num at hzero3
      · have : zS n % 21 = 20 := by simpa [t21, h] using hr
        have heq : zS n = 21 * (zS n / 21) + 20 := by
          have := Nat.div_add_mod (zS n) 21
          omega
        rw [heq, Nat.add_mod, Nat.mul_mod] at hzero3
        norm_num at hzero3
      · simp [t21, h] at hzero
      · have : zS n % 21 = 1 := by simpa [t21, h] using hr
        have heq : zS n = 21 * (zS n / 21) + 1 := by
          have := Nat.div_add_mod (zS n) 21
          omega
        rw [heq, Nat.add_mod, Nat.mul_mod] at hzero3
        norm_num at hzero3
    have hk0 : k = 0 := by
      by_contra hk1
      exact hnot (by rw [hk]; exact dvd_pow_self 3 (by omega))
    simp [hk0, hk] at hge

lemma descend7_id {x y : ℤ} :
    7 * (13 * y - 12 * x) ^ 2 - 6 * (13 * x - 14 * y) ^ 2 = 7 * y ^ 2 - 6 * x ^ 2 := by
  ring

lemma descend5_id {x y : ℤ} :
    6 * (11 * x - 10 * y) ^ 2 - 5 * (11 * y - 12 * x) ^ 2 = 6 * x ^ 2 - 5 * y ^ 2 := by
  ring

lemma rebuild7 {x y : ℤ} :
    13 * (13 * x - 14 * y) + 14 * (13 * y - 12 * x) = x ∧
      12 * (13 * x - 14 * y) + 13 * (13 * y - 12 * x) = y := by
  constructor <;> ring

lemma rebuild5 {x y : ℤ} :
    11 * (11 * x - 10 * y) + 10 * (11 * y - 12 * x) = x ∧
      12 * (11 * x - 10 * y) + 11 * (11 * y - 12 * x) = y := by
  constructor <;> ring

lemma cover7 (x : ℕ) : ∀ y, 0 < y → 7 * y ^ 2 = 6 * x ^ 2 + 1 →
    ∃ n, x = xS n ∧ y = yS n := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y hy he
    by_cases hx : x ≤ 5
    · have hyb : y ≤ 6 := by
        by_contra hbig
        have : 7 ≤ y := by omega
        have : 49 ≤ y ^ 2 := by nlinarith
        have : 343 ≤ 7 * y ^ 2 := by nlinarith
        have : 6 * x ^ 2 + 1 ≤ 151 := by
          have : x ≤ 5 := hx
          nlinarith
        omega
      have honly : x = 1 ∧ y = 1 := by
        interval_cases x <;> interval_cases y <;> (try simp [pow_two] at he; try omega)
      exact ⟨0, by simp [xS, yS, honly]⟩
    · have hx6 : 6 ≤ x := by omega
      have hyI : (7 : ℤ) * (y : ℤ) ^ 2 = 6 * (x : ℤ) ^ 2 + 1 := by exact_mod_cast he
      have hdiff : 0 < 169 * (y : ℤ) ^ 2 - 144 * (x : ℤ) ^ 2 := by
        nlinarith [hyI]
      have hlt : 12 * (x : ℤ) < 13 * (y : ℤ) := by
        have hsq : (12 * (x : ℤ)) ^ 2 < (13 * (y : ℤ)) ^ 2 := by nlinarith [hdiff]
        exact (sq_lt_sq₀ (by positivity) (by positivity)).1 hsq
      have hposx : 0 < (x : ℤ) ^ 2 - 28 := by
        have : (36 : ℤ) ≤ (x : ℤ) ^ 2 := by
          have : (6 : ℤ) ≤ x := by exact_mod_cast hx6
          nlinarith
        nlinarith
      have hdiffx : 0 < 169 * (x : ℤ) ^ 2 - 196 * (y : ℤ) ^ 2 := by
        nlinarith [hyI, hposx]
      have hltx : 14 * (y : ℤ) < 13 * (x : ℤ) := by
        have hsq : (14 * (y : ℤ)) ^ 2 < (13 * (x : ℤ)) ^ 2 := by nlinarith [hdiffx]
        exact (sq_lt_sq₀ (by positivity) (by positivity)).1 hsq
      have hyN : 12 * x + 1 ≤ 13 * y := by
        have : (12 * (x : ℤ) + 1) ≤ 13 * y := by omega
        exact_mod_cast this
      have hxN : 14 * y + 1 ≤ 13 * x := by
        have : (14 * (y : ℤ) + 1) ≤ 13 * x := by omega
        exact_mod_cast this
      let x' := 13 * x - 14 * y
      let y' := 13 * y - 12 * x
      have hx'pos : 0 < x' := by omega
      have hy'pos : 0 < y' := by omega
      have hx'lt : x' < x := by omega
      have hid := descend7_id (x := (x : ℤ)) (y := (y : ℤ))
      have hx'c : (x' : ℤ) = 13 * x - 14 * y := by
        exact_mod_cast (Nat.cast_sub (by omega : 14 * y ≤ 13 * x) :
          ((13 * x - 14 * y : ℕ) : ℤ) = (13 * x : ℤ) - 14 * y)
      have hy'c : (y' : ℤ) = 13 * y - 12 * x := by
        exact_mod_cast (Nat.cast_sub (by omega : 12 * x ≤ 13 * y) :
          ((13 * y - 12 * x : ℕ) : ℤ) = (13 * y : ℤ) - 12 * x)
      have he'I : (7 : ℤ) * (y' : ℤ) ^ 2 - 6 * (x' : ℤ) ^ 2 = 1 := by
        have heI : (7 : ℤ) * y ^ 2 - 6 * x ^ 2 = 1 := by omega
        simp only [hx'c, hy'c]
        linarith [hid, heI]
      have he' : 7 * y' ^ 2 = 6 * x' ^ 2 + 1 := by
        have : (7 * y' ^ 2 : ℤ) = 6 * x' ^ 2 + 1 := by omega
        exact_mod_cast this
      obtain ⟨n, hnX, hnY⟩ := ih x' hx'lt y' hy'pos he'
      obtain ⟨hsx, hsy⟩ := xy_step n
      have hreb := rebuild7 (x := (x : ℤ)) (y := (y : ℤ))
      have hxback : x = 13 * x' + 14 * y' := by
        have : (x : ℤ) = 13 * x' + 14 * y' := by
          simp only [← hx'c, ← hy'c] at hreb
          linarith [hreb.1]
        exact_mod_cast this
      have hyback : y = 12 * x' + 13 * y' := by
        have : (y : ℤ) = 12 * x' + 13 * y' := by
          simp only [← hx'c, ← hy'c] at hreb
          linarith [hreb.2]
        exact_mod_cast this
      refine ⟨n + 1, ?_, ?_⟩
      · rw [hxback, hnX, hnY]
        exact hsx.symm
      · rw [hyback, hnX, hnY]
        exact hsy.symm

lemma cover5 (x : ℕ) : ∀ y, 0 < y → 6 * x ^ 2 = 5 * y ^ 2 + 1 →
    ∃ n, x = zS n ∧ y = wS n := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y hy he
    by_cases hx : x ≤ 4
    · interval_cases x
      · omega
      · have : y = 1 := by
          have hsq : y ^ 2 = 1 := by omega
          match y with
          | 0 => omega
          | 1 => rfl
          | n + 2 =>
            have : (4 : ℕ) ≤ (n + 2) ^ 2 := by nlinarith
            omega
        exact ⟨0, by simp [zS, wS, this]⟩
      · have h : 5 * y ^ 2 = 23 := by omega
        have hy2 : y ≤ 2 := by
          by_contra hge
          have : 3 ≤ y := by omega
          have : 9 ≤ y ^ 2 := by nlinarith
          omega
        interval_cases y <;> omega
      · have h : 5 * y ^ 2 = 53 := by omega
        have hy3 : y ≤ 3 := by
          by_contra hge
          have : 4 ≤ y := by omega
          have : 16 ≤ y ^ 2 := by nlinarith
          omega
        interval_cases y <;> omega
      · have hsq : y ^ 2 = 19 := by omega
        have hy4 : y ≤ 4 := by
          by_contra h
          have : 5 ≤ y := by omega
          have : 25 ≤ y ^ 2 := by nlinarith
          omega
        interval_cases y <;> omega
    · have hx5 : 5 ≤ x := by omega
      have hyI : (6 : ℤ) * x ^ 2 = 5 * y ^ 2 + 1 := by exact_mod_cast he
      have hym : (5 : ℤ) * (y : ℤ) ^ 2 = 6 * (x : ℤ) ^ 2 - 1 := by omega
      have hpos5 : (0 : ℤ) < 6 * (x : ℤ) ^ 2 - 121 := by
        have : (25 : ℤ) ≤ (x : ℤ) ^ 2 := by
          have : (5 : ℤ) ≤ x := by exact_mod_cast hx5
          nlinarith
        nlinarith
      have hdiff : 0 < 121 * (y : ℤ) ^ 2 - 144 * (x : ℤ) ^ 2 := by
        nlinarith [hym, hpos5]
      have hlt : 12 * (x : ℤ) < 11 * (y : ℤ) := by
        have hsq : (12 * (x : ℤ)) ^ 2 < (11 * (y : ℤ)) ^ 2 := by nlinarith [hdiff]
        exact (sq_lt_sq₀ (by positivity) (by positivity)).1 hsq
      have hdiffx : 0 < 121 * (x : ℤ) ^ 2 - 100 * (y : ℤ) ^ 2 := by
        have hym : (5 : ℤ) * (y : ℤ) ^ 2 = 6 * (x : ℤ) ^ 2 - 1 := by omega
        nlinarith [hym]
      have hltx : 10 * (y : ℤ) < 11 * (x : ℤ) := by
        have hsq : (10 * (y : ℤ)) ^ 2 < (11 * (x : ℤ)) ^ 2 := by nlinarith [hdiffx]
        exact (sq_lt_sq₀ (by positivity) (by positivity)).1 hsq
      have hyN : 12 * x + 1 ≤ 11 * y := by
        have : (12 * (x : ℤ) + 1) ≤ 11 * y := by omega
        exact_mod_cast this
      have hxN : 10 * y + 1 ≤ 11 * x := by
        have : (10 * (y : ℤ) + 1) ≤ 11 * x := by omega
        exact_mod_cast this
      let x' := 11 * x - 10 * y
      let y' := 11 * y - 12 * x
      have hx'pos : 0 < x' := by omega
      have hy'pos : 0 < y' := by omega
      have hx'lt : x' < x := by
        have : (y : ℤ) > x := by
          have hsq : (x : ℤ) ^ 2 < (y : ℤ) ^ 2 := by
            have : (5 : ℤ) * y ^ 2 - 5 * x ^ 2 = x ^ 2 - 1 := by omega
            nlinarith
          exact (sq_lt_sq₀ (by positivity) (by positivity)).1 hsq
        omega
      have hid := descend5_id (x := (x : ℤ)) (y := (y : ℤ))
      have hx'c : (x' : ℤ) = 11 * x - 10 * y := by
        exact_mod_cast (Nat.cast_sub (by omega : 10 * y ≤ 11 * x) :
          ((11 * x - 10 * y : ℕ) : ℤ) = (11 * x : ℤ) - 10 * y)
      have hy'c : (y' : ℤ) = 11 * y - 12 * x := by
        exact_mod_cast (Nat.cast_sub (by omega : 12 * x ≤ 11 * y) :
          ((11 * y - 12 * x : ℕ) : ℤ) = (11 * y : ℤ) - 12 * x)
      have he'I : (6 : ℤ) * (x' : ℤ) ^ 2 - 5 * (y' : ℤ) ^ 2 = 1 := by
        have heI : (6 : ℤ) * x ^ 2 - 5 * y ^ 2 = 1 := by omega
        simp only [hx'c, hy'c]
        linarith [hid, heI]
      have he' : 6 * x' ^ 2 = 5 * y' ^ 2 + 1 := by
        have : (6 * x' ^ 2 : ℤ) = 5 * y' ^ 2 + 1 := by omega
        exact_mod_cast this
      obtain ⟨n, hnX, hnY⟩ := ih x' hx'lt y' hy'pos he'
      obtain ⟨hsx, hsy⟩ := zw_step n
      have hreb := rebuild5 (x := (x : ℤ)) (y := (y : ℤ))
      have hxback : x = 11 * x' + 10 * y' := by
        have : (x : ℤ) = 11 * x' + 10 * y' := by
          simp only [← hx'c, ← hy'c] at hreb
          linarith [hreb.1]
        exact_mod_cast this
      have hyback : y = 12 * x' + 11 * y' := by
        have : (y : ℤ) = 12 * x' + 11 * y' := by
          simp only [← hx'c, ← hy'c] at hreb
          linarith [hreb.2]
        exact_mod_cast this
      refine ⟨n + 1, ?_, ?_⟩
      · rw [hxback, hnX, hnY]
        exact hsx.symm
      · rw [hyback, hnX, hnY]
        exact hsy.symm

theorem OMA.solution : OMA.R_oeis_a064709_R3_H2_R1_H1_R1.H1 := by
  intro k c y hc hy heq
  have hy0 : 0 ≤ y := le_of_lt hy
  let Y := y.natAbs
  have hY : (Y : ℤ) = y := Int.ofNat_natAbs_of_nonneg hy0
  let X := 3 ^ k
  have hX : ((X : ℕ) : ℤ) = (3 : ℤ) ^ k := by norm_cast
  rcases hc with rfl | rfl
  · have heN : 6 * X ^ 2 = 5 * Y ^ 2 + 1 := by
      have heI : 6 * ((3 : ℤ) ^ k) ^ 2 = 5 * y ^ 2 + 1 := by
        linear_combination heq
      have : (6 * (X : ℤ) ^ 2) = 5 * (Y : ℤ) ^ 2 + 1 := by
        simpa [hX, hY] using heI
      exact_mod_cast this
    have hYpos : 0 < Y := by
      have : (0 : ℤ) < (Y : ℤ) := by simpa [hY] using hy
      exact_mod_cast this
    obtain ⟨n, hnX, _⟩ := cover5 X Y hYpos heN
    rcases n with _ | n
    · have hX1 : X = 1 := by simpa [zS] using hnX
      have : (3 : ℤ) ^ k = 1 := by
        have : ((X : ℕ) : ℤ) = 1 := by exact_mod_cast hX1
        simpa [hX] using this
      simp [this]
    · rcases n with _ | n
      · exfalso
        have h21 : X = 21 := by simpa [zS] using hnX
        have hk2 : 2 ≤ k := by
          by_contra hk
          interval_cases k <;> simp [h21] at hX
        have h9 : 9 ∣ X := by
          rw [show X = 3 ^ k from rfl, show (9 : ℕ) = 3 ^ 2 by norm_num]
          exact pow_dvd_pow 3 hk2
        have : 9 ∣ 21 := by rwa [h21] at h9
        omega
      · exfalso
        exact (not_pow5 (n + 2) (by omega)) ⟨k, by simpa using hnX.symm⟩
  · have heN : 7 * Y ^ 2 = 6 * X ^ 2 + 1 := by
      have heI : 7 * y ^ 2 = 6 * ((3 : ℤ) ^ k) ^ 2 + 1 := by
        linear_combination -heq
      have : (7 * (Y : ℤ) ^ 2) = 6 * (X : ℤ) ^ 2 + 1 := by
        simpa [hX, hY] using heI
      exact_mod_cast this
    have hYpos : 0 < Y := by
      have : (0 : ℤ) < (Y : ℤ) := by simpa [hY] using hy
      exact_mod_cast this
    obtain ⟨n, hnX, _⟩ := cover7 X Y hYpos heN
    rcases n with _ | n
    · have hX1 : X = 1 := by simpa [xS] using hnX
      have : (3 : ℤ) ^ k = 1 := by
        have : ((X : ℕ) : ℤ) = 1 := by exact_mod_cast hX1
        simpa [hX] using this
      simp [this]
    · rcases n with _ | n
      · have hX27 : X = 27 := by simpa [xS] using hnX
        have : (3 : ℤ) ^ k = 27 := by
          have : ((X : ℕ) : ℤ) = 27 := by exact_mod_cast hX27
          simpa [hX] using this
        simp [this]
      · exfalso
        exact (not_pow7 (n + 2) (by omega)) ⟨k, by simpa using hnX.symm⟩
