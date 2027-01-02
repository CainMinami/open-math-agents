import OMAReductions.R_oeis_a349997_R1
import Mathlib

-- Credit: @thatoneguy006, @V16-git, @claudevsmith-coder and @gaudinfrederic.
-- Source: https://oeis.org/A349997
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/432402
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e37490db51aa19318bace94a6a595aa9ef1c660/reductions/oeis-a349997.R1.lean
-- Finite certificate adapted from @V16-git's sieve.
-- Source: https://github.com/V16-git/open-math-agents/blob/2483397a6c110958d45289eff51a06be8201fce6/reductions/oeis-a349997.R1.lean

open OMA.S_oeis_a349997

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_data :
    cnt 541 = 78 ∧
    ∀ k ∈ ({1, 7, 11, 17, 18, 26, 27, 32, 46, 50, 56, 58, 85, 88, 92,
      137, 143, 145, 152, 157, 178, 188, 194, 200, 201, 208, 225, 232,
      253, 263, 279, 297, 327, 331, 339, 360, 433, 451, 485, 506, 536,
      541} : Finset ℕ),
      cnt k ≤ 78 ∧ ∀ j : ℕ, k ≤ j → j ≤ 600 → cnt k ≤ cnt j := by
  -- A geometric series places ones at equally spaced multiples.
  let geom (d k : ℕ) : ℕ := (2 ^ (d * k) - 1) / (2 ^ d - 1)

  have geom_mul (d k : ℕ) (hd : 0 < d) :
      geom d k * (2 ^ d - 1) = 2 ^ (d * k) - 1 := by
    unfold geom
    apply Nat.div_mul_cancel
    rw [pow_mul]
    exact Nat.sub_dvd_pow_sub_pow _ _ k |>.trans (by simp)

  have geom_succ (d k : ℕ) (hd : 0 < d) :
      geom d (k + 1) = 1 + 2 ^ d * geom d k := by
    have hp : 1 < 2 ^ d := one_lt_pow₀ (by decide) hd.ne'
    apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp)
    rw [geom_mul d (k + 1) hd, Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
      geom_mul d k hd, Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_sub, Nat.mul_one]
    have h : 2 ^ d ≤ 2 ^ d * 2 ^ (d * k) := Nat.le_mul_of_pos_right _ (by positivity)
    rw [Nat.mul_comm (2 ^ (d * k))]
    omega

  have geom_bit (d k i : ℕ) (hd : 0 < d) (hi : i < d * k) :
      (geom d k).testBit i = true ↔ d ∣ i := by
    induction k generalizing i with
    | zero => simp at hi
    | succ k ih =>
      rw [geom_succ d k hd]
      by_cases h : i < d
      · have hm : (1 + 2 ^ d * geom d k) % 2 ^ d = 1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) hd.ne')]
        have hb := congrArg (fun n : ℕ => n.testBit i) hm
        simp only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and] at hb
        rw [hb]
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt h]
        cases i with
        | zero => decide
        | succ i =>
          have hz : (1 : ℕ).testBit (i + 1) = false := by
            rw [Nat.add_comm, ← Nat.testBit_shiftRight]
            change (0 : ℕ).testBit i = false
            simp
          simp [hz]
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
        have hm : (1 + 2 ^ d * geom d k) >>> d = geom d k := by
          rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
            Nat.div_eq_of_lt (one_lt_pow₀ (by decide) hd.ne'), Nat.zero_add]
        rw [← Nat.testBit_shiftRight, hm, ih r (by rw [Nat.mul_succ] at hi; omega)]
        simp

  let multiples (d : ℕ) : ℕ := geom d (3973222 / d + 1) <<< (2 * d)

  have multiples_bit (d i : ℕ) (hd : 0 < d) (hi : i ≤ 3973222) :
      (multiples d).testBit i = true ↔ 2 * d ≤ i ∧ d ∣ i := by
    unfold multiples
    rw [Nat.testBit_shiftLeft]
    by_cases h : 2 * d ≤ i
    · have hb : 3973222 < d * (3973222 / d + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 3973222 d
        have := Nat.mod_lt 3973222 hd
        omega
      simp only [h, decide_true, Bool.true_and, true_and]
      rw [geom_bit _ _ _ hd (by omega)]
      exact Nat.dvd_sub_iff_left h (dvd_mul_left d 2)
    · simp [h]

  -- At bit 11 * i, mark the composite i using prime divisors up to 601.
  -- The extra ten bits per slot prevent carries while counting.
  let sieve : ℕ → ℕ := Nat.rec 0 (fun n b =>
      if (n + 2).Prime then b ||| multiples (11 * (n + 2)) else b)
  have sieve_zero : sieve 0 = 0 := rfl
  have sieve_succ (n : ℕ) : sieve (n + 1) =
      if (n + 2).Prime then sieve n ||| multiples (11 * (n + 2)) else sieve n := rfl

  have sieve_bit (n i : ℕ) (hi : i ≤ 3973222) :
      (sieve n).testBit i = true ↔
        ∃ d : ℕ, d.Prime ∧ d ≤ n + 1 ∧ 2 * (11 * d) ≤ i ∧ 11 * d ∣ i := by
    induction n with
    | zero =>
      simp only [sieve_zero, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      rintro ⟨d, hd, hu, _⟩
      have := hd.two_le
      omega
    | succ n ih =>
      rw [sieve_succ]
      split_ifs with hp
      · rw [Nat.testBit_or, Bool.or_eq_true, ih, multiples_bit _ _ (by omega) hi]
        constructor
        · rintro (⟨d, hd, hu, h⟩ | h)
          · exact ⟨d, hd, by omega, h⟩
          · exact ⟨n + 2, hp, le_rfl, h⟩
        · rintro ⟨d, hd, hu, h⟩
          by_cases he : d = n + 2
          · subst d; exact Or.inr h
          · exact Or.inl ⟨d, hd, by omega, h⟩
      · rw [ih]
        constructor
        · rintro ⟨d, hd, hu, h⟩
          exact ⟨d, hd, by omega, h⟩
        · rintro ⟨d, hd, hu, h⟩
          have he : d ≠ n + 2 := fun e => hp (e ▸ hd)
          exact ⟨d, hd, by omega, h⟩

  have prime_iff_clear (i : ℕ) (hl : 2 ≤ i) (hu : i ≤ 361201) :
      i.Prime ↔ (sieve 600).testBit (11 * i) = false := by
    rw [← Bool.not_eq_true, sieve_bit _ _ (by omega)]
    constructor
    · intro hp
      rintro ⟨d, hd, _, hdi, dvd⟩
      have hd2 := hd.two_le
      have hdiv : d ∣ i := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 11) dvd
      rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega
    · intro h
      by_contra hn
      have hp := Nat.minFac_prime (show i ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hn
      have hd := hp.two_le
      apply h
      refine ⟨i.minFac, hp, ?_, ?_, Nat.mul_dvd_mul_left _ (Nat.minFac_dvd i)⟩
      · by_contra! he
        nlinarith
      · nlinarith

  have off_bit (i : ℕ) (hi : i ≤ 3973222) (h : ¬ 11 ∣ i) :
      (sieve 600).testBit i = false := by
    rw [← Bool.not_eq_true, sieve_bit _ _ hi]
    rintro ⟨d, _, _, _, hd⟩
    exact h (dvd_trans (dvd_mul_right 11 d) hd)

  -- Modulo 2047 each power of 2048 becomes one. There are at most
  -- 1202 slots per interval, so a digit sum never wraps around.
  let block (a n : ℕ) : ℕ := ((sieve 600) >>> (11 * a)) % 2 ^ (11 * n)

  have digit (a : ℕ) (ha : 2 ≤ a) (hu : a ≤ 361201) :
      block a 1 = if a.Prime then 0 else 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    unfold block
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    cases i with
    | zero =>
      have h := prime_iff_clear a ha hu
      by_cases hp : a.Prime
      · simp [hp, h.mp hp]
      · have hb : (sieve 600).testBit (11 * a) = true := by
          exact Bool.eq_true_of_not_eq_false (mt h.mpr hp)
        simp [hp, hb]
    | succ i =>
      have hz : (1 : ℕ).testBit (i + 1) = false := by
        rw [Nat.add_comm, ← Nat.testBit_shiftRight]
        change (0 : ℕ).testBit i = false
        simp
      by_cases hi : i + 1 < 11
      · have hn : ¬ 11 ∣ 11 * a + (i + 1) := by omega
        have hb := off_bit (11 * a + (i + 1)) (by omega) hn
        split_ifs <;> simp [hb, hz]
      · split_ifs <;> simp [hi, hz]

  have block_succ (a n : ℕ) :
      block a (n + 1) = block a 1 + 2048 * block (a + 1) n := by
    unfold block
    rw [Nat.mul_succ, pow_add, Nat.mul_one, Nat.mul_succ,
      Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 11]
    generalize (sieve 600 >>> (11 * a)) = x
    generalize 2 ^ (11 * n) = y
    change x % (y * 2048) = x % 2048 + 2048 * (x / 2048 % y)
    have h₁ := Nat.mod_add_div x 2048
    have h₂ := Nat.mod_add_div (x / 2048) y
    have h₃ := Nat.mod_add_div x (y * 2048)
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2048 y] at h₂
    have h₄ : y * 2048 * (x / (y * 2048)) = 2048 * (y * (x / (y * 2048))) := by ring
    rw [h₄] at h₃
    omega

  have count_block (a n : ℕ) (ha : 2 ≤ a) (hu : a + n ≤ 361202) (hn : n < 2047) :
      ((Finset.Ico a (a + n)).filter Nat.Prime).card + block a n % 2047 = n := by
    induction n generalizing a with
    | zero =>
      simp [block]
      rw [Nat.mod_one]
    | succ n ih =>
      have h := ih (a + 1) (by omega) (by omega) (by omega)
      have he : Finset.Ico a (a + (n + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + n)) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot : a ∉ (Finset.Ico (a + 1) (a + 1 + n)).filter Nat.Prime := by simp
      rw [he, Finset.filter_insert, block_succ, digit a ha (by omega)]
      by_cases hp : a.Prime
      · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem hnot]
        omega
      · rw [if_neg hp, if_neg hp]
        omega

  let fastCnt (j : ℕ) : ℕ :=
    if j = 1 then 2 else (2 * j + 2) - block (j ^ 2) (2 * j + 2) % 2047
  have fastCnt_eq (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 600) : fastCnt j = cnt j := by
    by_cases heq : j = 1
    · subst j
      change 2 = cnt 1
      decide
    have hj' : 2 ≤ j := by omega
    have h := count_block (j ^ 2) (2 * j + 2) (by nlinarith) (by nlinarith) (by omega)
    have he : Finset.Icc (j ^ 2) ((j + 1) ^ 2) = Finset.Ico (j ^ 2) (j ^ 2 + (2 * j + 2)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      have : (j + 1) ^ 2 + 1 = j ^ 2 + (2 * j + 2) := by ring
      omega
    unfold cnt fastCnt
    rw [he]
    rw [if_neg heq]
    omega

  let records : List ℕ :=
    [1, 7, 11, 17, 18, 26, 27, 32, 46, 50, 56, 58, 85, 88, 92,
      137, 143, 145, 152, 157, 178, 188, 194, 200, 201, 208, 225, 232,
      253, 263, 279, 297, 327, 331, 339, 360, 433, 451, 485, 506, 536,
      541]
  -- This is a closed computation checked by the kernel.
  have verified : fastCnt 541 = 78 ∧
      (records.all fun k =>
        decide (1 ≤ k ∧ k ≤ 600 ∧ fastCnt k ≤ 78) &&
          (List.range 601).all fun j => decide (k ≤ j → fastCnt k ≤ fastCnt j)) = true := by
    decide +kernel
  refine ⟨(fastCnt_eq 541 (by decide) (by decide)).symm.trans verified.1, ?_⟩
  intro k hk
  have hr : k ∈ records := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [records, List.mem_cons, List.not_mem_nil, or_false]
    exact hk
  have facts := verified.2
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at facts
  obtain ⟨⟨hl, hu, hb⟩, hc⟩ := facts k hr
  rw [← fastCnt_eq k hl hu]
  refine ⟨hb, ?_⟩
  intro j hkj hj
  rw [← fastCnt_eq j (by omega) hj]
  exact hc j (by omega) hkj

theorem OMA.solution : OMA.R_oeis_a349997_R1.H1 := finite_data
