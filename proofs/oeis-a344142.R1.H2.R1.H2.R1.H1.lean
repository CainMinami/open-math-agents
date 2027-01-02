import OMAReductions.R_oeis_a344142_R1_H2_R1_H2_R1

/-
Irreducible pentanomials X^n + X^a + X^b + X^c + 1 over GF(2) for every odd 308 < n <= 616.

The bitmask dictionary (`ofMask_*`, `penta_*`, `spread_step`, `ofMask_sq`, `redOnce_dvd`) and the
outline of the Rabin test are adapted from the merged proof of oeis-a344142.R1.H2.R1.H1.
New here: one 2048-bit spread for squaring, forced evaluation of every intermediate residue (so a
whole Frobenius chain is a single check without stored checkpoints), and Bezout identities checked
by schoolbook carry-less multiplication.
-/

namespace A344142B2

open Polynomial

private abbrev mkM (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

private def redOnce (mask a b c n g : Nat) : Nat :=
  let hi := Nat.shiftRight g n
  Nat.xor (Nat.land g mask)
    (Nat.xor hi (Nat.xor (Nat.shiftLeft hi c) (Nat.xor (Nat.shiftLeft hi b) (Nat.shiftLeft hi a))))

private lemma sl_eq (x k : ℕ) : Nat.shiftLeft x k = x * 2 ^ k := Nat.shiftLeft_eq x k

private lemma sr_eq (x k : ℕ) : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k

private lemma tb_land (x y i : ℕ) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) := by
  change (x &&& y).testBit i = _; exact Nat.testBit_and x y i

private lemma tb_lor (x y i : ℕ) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) := by
  change (x ||| y).testBit i = _; exact Nat.testBit_or x y i

private lemma tb_xor (x y i : ℕ) : (Nat.xor x y).testBit i = xor (x.testBit i) (y.testBit i) := by
  change (x ^^^ y).testBit i = _; exact Nat.testBit_xor x y i

private lemma tb_sl (x k i : ℕ) :
    (Nat.shiftLeft x k).testBit i = (decide (k ≤ i) && x.testBit (i - k)) := by
  rw [sl_eq, Nat.testBit_mul_two_pow]

private lemma tb_sr (x k i : ℕ) : (Nat.shiftRight x k).testBit i = x.testBit (k + i) := by
  rw [sr_eq, Nat.testBit_div_two_pow, add_comm]

private noncomputable def ofMask (m : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (Nat.size m), if m.testBit i then X ^ i else 0

private lemma ofMask_coeff (m i : ℕ) :
    (ofMask m).coeff i = if m.testBit i then 1 else 0 := by
  unfold ofMask
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i < Nat.size m
  · rw [Finset.sum_eq_single i]
    · by_cases hb : m.testBit i <;> simp [hb]
    · intro j _ hji
      by_cases hb : m.testBit j <;> simp [hb, Polynomial.coeff_X_pow, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · have hbf : m.testBit i = false := Nat.testBit_lt_two_pow (by
      calc m < 2 ^ Nat.size m := Nat.lt_size_self m
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
    rw [if_neg (by simp [hbf])]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : i ≠ j := by have := Finset.mem_range.mp hj; omega
    by_cases hb : m.testBit j <;> simp [hb, Polynomial.coeff_X_pow, hji]

private lemma ofMask_two : ofMask 2 = (X : (ZMod 2)[X]) := by
  ext i
  rw [ofMask_coeff, Polynomial.coeff_X]
  by_cases h1 : i = 1
  · subst h1; decide
  · have hb : (2 : ℕ).testBit i = false := by
      cases i with
      | zero => decide
      | succ i =>
        cases i with
        | zero => exact absurd rfl h1
        | succ j =>
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 2 < 2 ^ 2)
            (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hb, Ne.symm h1]

private lemma ofMask_xor (x y : ℕ) : ofMask (Nat.xor x y) = ofMask x + ofMask y := by
  ext i
  rw [ofMask_coeff, Polynomial.coeff_add, ofMask_coeff, ofMask_coeff, tb_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

private lemma ofMask_shiftLeft (x k : ℕ) : ofMask (Nat.shiftLeft x k) = X ^ k * ofMask x := by
  ext i
  rw [ofMask_coeff, Polynomial.coeff_X_pow_mul', tb_sl]
  by_cases hki : k ≤ i
  · simp [hki, ofMask_coeff]
  · simp [hki]

private lemma ofMask_split (x n : ℕ) :
    ofMask x = ofMask (Nat.land x (mkM n)) + X ^ n * ofMask (Nat.shiftRight x n) := by
  ext i
  rw [ofMask_coeff, Polynomial.coeff_add, ofMask_coeff, Polynomial.coeff_X_pow_mul',
      tb_land, mkM, sl_eq, one_mul, show Nat.sub (2 ^ n) 1 = 2 ^ n - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
  by_cases hin : n ≤ i
  · have hlt : ¬ i < n := by omega
    simp only [hlt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add,
               hin, ofMask_coeff, tb_sr, Nat.add_sub_cancel' hin]
  · have hlt : i < n := by omega
    simp only [hlt, decide_true, Bool.and_true, hin, ↓reduceIte, add_zero]

private lemma zmod2_add_self (a : (ZMod 2)[X]) : a + a = 0 := by
  ext i
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  generalize a.coeff i = c
  fin_cases c <;> decide

private lemma zmod2_neg_eq (a : (ZMod 2)[X]) : -a = a := by
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg, zmod2_add_self]

private lemma zmod2_sub_eq_add (a b : (ZMod 2)[X]) : a - b = a + b := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

private lemma two_zmod2_poly : (2 : (ZMod 2)[X]) = 0 := by
  have : (2 : ZMod 2) = 0 := by decide
  rw [← Polynomial.C_ofNat, this, Polynomial.C_0]

private noncomputable def penta (n a b c : ℕ) : (ZMod 2)[X] :=
  X ^ n + X ^ a + X ^ b + X ^ c + 1

private lemma penta_natDegree {n a b c : ℕ} (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    (penta n a b c).natDegree = n := by
  unfold penta
  have h1 : (X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]).natDegree < n := by
    have hdeg1 : (1 : (ZMod 2)[X]).natDegree < n := by simp; omega
    have hdegc : (X ^ c : (ZMod 2)[X]).natDegree < n := by simpa using (show c < n by omega)
    have hdegb : (X ^ b : (ZMod 2)[X]).natDegree < n := by simpa using (show b < n by omega)
    have hdega : (X ^ a : (ZMod 2)[X]).natDegree < n := by simpa using han
    calc (X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]).natDegree
        ≤ max (X ^ a + X ^ b + X ^ c : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ < n := max_lt (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
          (max_lt (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hdega hdegb)) hdegc)) hdeg1
  rw [show (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) = X ^ n + (X ^ a + X ^ b + X ^ c + 1) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa using h1

private lemma penta_support_card {n a b c : ℕ} (hc0 : 0 < c) (hcb : c < b) (hba : b < a) (han : a < n) :
    (penta n a b c).support.card = 5 := by
  have hsup : (penta n a b c).support = ({n, a, b, c, 0} : Finset ℕ) := by
    ext i
    simp only [Polynomial.mem_support_iff, penta, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases hn : i = n
    · subst hn; simp [show i ≠ a by omega, show i ≠ b by omega, show i ≠ c by omega, show i ≠ 0 by omega]
    · by_cases ha : i = a
      · subst ha; simp [hn, show i ≠ b by omega, show i ≠ c by omega, show i ≠ 0 by omega]
      · by_cases hb : i = b
        · subst hb; simp [hn, ha, show i ≠ c by omega, show i ≠ 0 by omega]
        · by_cases hc : i = c
          · subst hc; simp [hn, ha, hb, show i ≠ 0 by omega]
          · by_cases h0 : i = 0
            · subst h0; simp [hn, ha, hb, hc]
            · simp [hn, ha, hb, hc, h0]
  rw [hsup]
  simp [Finset.card_insert_of_notMem, show n ≠ a by omega, show n ≠ b by omega, show n ≠ c by omega,
        show n ≠ 0 by omega, show a ≠ b by omega, show a ≠ c by omega, show a ≠ 0 by omega,
        show b ≠ c by omega, show b ≠ 0 by omega, show c ≠ 0 by omega]

private lemma ofMask_sq (m : ℕ) :
    (ofMask m) ^ 2 = ∑ i ∈ Finset.range (Nat.size m), if m.testBit i then X ^ (2 * i) else 0 := by
  have : CharP (ZMod 2)[X] 2 := Polynomial.charP
  have hfrob : ∀ (s : Finset ℕ) (f : ℕ → (ZMod 2)[X]),
      (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_pow_char, ih]
  unfold ofMask
  rw [hfrob]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hb : m.testBit i <;> simp [hb, ← pow_mul, mul_comm]

private lemma redOnce_dvd (a b c n g : ℕ) :
    penta n a b c ∣ ofMask (redOnce (mkM n) a b c n g) - ofMask g := by
  unfold redOnce
  rw [ofMask_xor, ofMask_xor, ofMask_xor, ofMask_xor,
      ofMask_shiftLeft, ofMask_shiftLeft, ofMask_shiftLeft,
      ofMask_split g n, zmod2_sub_eq_add]
  refine ⟨ofMask (Nat.shiftRight g n), ?_⟩
  unfold penta
  ring_nf
  simp [two_zmod2_poly]

private lemma spread_step {W k m y x : ℕ} (hk : 0 < k)
    (hm : ∀ j < W, m.testBit j = decide (j % (2 * k) < k))
    (hy : ∀ j < W, y.testBit j =
      (decide (j % (4 * k) < 2 * k) && x.testBit (j / (4 * k) * (2 * k) + j % (4 * k)))) :
    ∀ j < W, (Nat.land (Nat.lor y (Nat.shiftLeft y k)) m).testBit j =
      (decide (j % (2 * k) < k) && x.testBit (j / (2 * k) * k + j % (2 * k))) := by
  intro j hj
  rw [tb_land, tb_lor, tb_sl, hm j hj]
  by_cases hmod : j % (2 * k) < k
  · simp only [hmod, decide_true, Bool.and_true, Bool.true_and]
    set q := j / (4 * k)
    set r := j % (4 * k)
    have hqr : 4 * k * q + r = j := Nat.div_add_mod j (4 * k)
    have hr_lt : r < 4 * k := Nat.mod_lt j (by omega)
    have h2m : r % (2 * k) = j % (2 * k) := by
      have : j % (4 * k) % (2 * k) = j % (2 * k) := Nat.mod_mod_of_dvd j ⟨2, by ring⟩
      exact this
    have hcases : r < 2 * k ∨ (2 * k ≤ r ∧ r < 3 * k) := by
      have hdm : 2 * k * (r / (2 * k)) + r % (2 * k) = r := Nat.div_add_mod r (2 * k)
      have hlt_q : r / (2 * k) < 2 := Nat.div_lt_of_lt_mul (by linarith)
      have hq2 : r / (2 * k) = 0 ∨ r / (2 * k) = 1 := by
        match hqv : r / (2 * k), hlt_q with
        | 0, _ => exact Or.inl rfl
        | 1, _ => exact Or.inr rfl
        | n + 2, h => omega
      rcases hq2 with h0 | h1
      · left; rw [h0, mul_zero, zero_add] at hdm; rw [← hdm, h2m]; omega
      · right; rw [h1, mul_one, h2m] at hdm; constructor <;> omega
    rcases hcases with hlt | ⟨hge, hlt⟩
    · have hr_eq : r = j % (2 * k) := by
        rw [← h2m, Nat.mod_eq_of_lt hlt]
      have hq2 : j / (2 * k) = 2 * q := by
        apply Nat.div_eq_of_lt_le <;> linarith
      have hidx : q * (2 * k) + r = j / (2 * k) * k + j % (2 * k) := by
        rw [hq2, hr_eq]; ring
      rw [hy j hj]
      have hy_val : (decide (r < 2 * k) && x.testBit (q * (2 * k) + r)) =
          x.testBit (j / (2 * k) * k + j % (2 * k)) := by
        simp only [hlt, decide_true, Bool.true_and, hidx]
      have hright : (decide (k ≤ j) && y.testBit (j - k)) = false := by
        by_cases hkj : k ≤ j
        · simp only [hkj, decide_true, Bool.true_and, hy (j - k) (by omega)]
          have hlt_r : r < k := by rw [hr_eq]; exact hmod
          have hbig : ¬ (j - k) % (4 * k) < 2 * k := by
            by_cases hq0 : q = 0
            · exfalso; rw [hq0, mul_zero, zero_add] at hqr; omega
            · have hjk : (r + 3 * k) + 4 * k * (q - 1) = j - k := by
                have hqpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
                have h1 : 4 * k * (q - 1) + 4 * k = 4 * k * q := by
                  have : (q - 1) + 1 = q := Nat.sub_add_cancel hqpos
                  calc 4 * k * (q - 1) + 4 * k = 4 * k * ((q - 1) + 1) := by ring
                    _ = 4 * k * q := by rw [this]
                omega
              have hmod_jk : (j - k) % (4 * k) = r + 3 * k := by
                rw [← hjk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hmod_jk]; omega
          simp [hbig]
        · simp [hkj]
      rw [hy_val, hright, Bool.or_false]
    · have hkj : k ≤ j := by omega
      have hr_sub : r = 2 * k + j % (2 * k) := by
        have hdm := Nat.div_add_mod r (2 * k)
        have hq1 : r / (2 * k) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hq1, mul_one, h2m] at hdm
        omega
      have hjk_eq : (r - k) + 4 * k * q = j - k := by omega
      have hjk_div : (j - k) / (4 * k) = q := by
        rw [← hjk_eq, Nat.add_mul_div_left _ _ (by omega : 0 < 4 * k), Nat.div_eq_of_lt (by omega), zero_add]
      have hjk_mod : (j - k) % (4 * k) = r - k := by
        rw [← hjk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hq2 : j / (2 * k) = 2 * q + 1 := by
        rw [show j = j % (2 * k) + 2 * k * (2 * q + 1) by linarith,
            Nat.add_mul_div_left _ _ (by omega : 0 < 2 * k),
            Nat.div_eq_of_lt (Nat.mod_lt j (by omega)), zero_add]
      have hidx : q * (2 * k) + (r - k) = j / (2 * k) * k + j % (2 * k) := by
        rw [hq2, show r - k = k + j % (2 * k) by omega]; ring
      rw [hy j hj, hy (j - k) (by omega), hjk_div, hjk_mod]
      have hnot : ¬ j % (4 * k) < 2 * k := by change ¬ r < 2 * k; omega
      have hok : r - k < 2 * k := by omega
      simp only [hnot, decide_false, Bool.false_and, Bool.false_or, hkj, decide_true, Bool.true_and,
                 hok, hidx]
  · simp [hmod]

private def m512 : ℕ :=
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def m256 : ℕ :=
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def m128 : ℕ :=
  0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff

private def m64 : ℕ :=
  0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff

private def m32 : ℕ :=
  0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff

private def m16 : ℕ :=
  0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff

private def m8 : ℕ :=
  0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff

private def m4 : ℕ :=
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f

private def m2 : ℕ :=
  0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333

private def m1 : ℕ :=
  0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

private def sp (k m x : ℕ) : ℕ := Nat.land (Nat.lor x (Nat.shiftLeft x k)) m

/-- Insert a zero after every bit of `x < 2 ^ 1024`. -/
private def spread (x : ℕ) : ℕ :=
  sp 1 m1 (sp 2 m2 (sp 4 m4 (sp 8 m8 (sp 16
    m16 (sp 32 m32 (sp 64 m64 (sp 128 m128 (sp 256 m256 (sp 512 m512 x)))))))))

private lemma hi_false {m E : ℕ} (h : Nat.shiftRight m E = 0) {j : ℕ} (hj : E ≤ j) :
    m.testBit j = false := by
  have h1 := tb_sr m E (j - E)
  rw [h, Nat.zero_testBit, show E + (j - E) = j by omega] at h1
  exact h1.symm

private lemma spread_testBit {x : ℕ} (hx : Nat.shiftRight x 1024 = 0) (j : ℕ) :
    (spread x).testBit j = (decide (j % 2 = 0) && x.testBit (j / 2)) := by
  by_cases hj : j < 2048
  · have h0 : ∀ i < 2048, x.testBit i =
        (decide (i % (4 * 512) < 2 * 512) &&
          x.testBit (i / (4 * 512) * (2 * 512) + i % (4 * 512))) := by
      intro i hi
      simp only [Nat.reduceMul, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, zero_mul, zero_add]
      by_cases h64 : i < 1024
      · simp [h64]
      · simp [h64, hi_false hx (show 1024 ≤ i by omega)]
    have h1 := spread_step (W := 2048) (k := 512) (by omega) (m := m512)
      (by decide +kernel) h0
    have h2 := spread_step (W := 2048) (k := 256) (by omega) (m := m256)
      (by decide +kernel) h1
    have h3 := spread_step (W := 2048) (k := 128) (by omega) (m := m128)
      (by decide +kernel) h2
    have h4 := spread_step (W := 2048) (k := 64) (by omega) (m := m64)
      (by decide +kernel) h3
    have h5 := spread_step (W := 2048) (k := 32) (by omega) (m := m32)
      (by decide +kernel) h4
    have h6 := spread_step (W := 2048) (k := 16) (by omega) (m := m16)
      (by decide +kernel) h5
    have h7 := spread_step (W := 2048) (k := 8) (by omega) (m := m8)
      (by decide +kernel) h6
    have h8 := spread_step (W := 2048) (k := 4) (by omega) (m := m4)
      (by decide +kernel) h7
    have h9 := spread_step (W := 2048) (k := 2) (by omega) (m := m2)
      (by decide +kernel) h8
    have h10 := spread_step (W := 2048) (k := 1) (by omega) (m := m1)
      (by decide +kernel) h9
    have hres := h10 j hj
    have heq : (j % 2 < 1) ↔ (j % 2 = 0) := by omega
    simp only [heq, mul_one] at hres
    by_cases hm : j % 2 = 0
    · simp only [hm, add_zero] at hres ⊢
      exact hres
    · simp only [hm, decide_false, Bool.false_and] at hres ⊢
      exact hres
  · have h1 : (spread x).testBit j = false := by
      unfold spread sp
      rw [tb_land, hi_false (m := m1) (E := 2048) (by decide +kernel) (by omega), Bool.and_false]
    rw [h1, hi_false hx (show 1024 ≤ j / 2 by omega), Bool.and_false]

private lemma ofMask_spread {x : ℕ} (hx : Nat.shiftRight x 1024 = 0) :
    ofMask (spread x) = (ofMask x) ^ 2 := by
  rw [ofMask_sq]
  ext j
  rw [ofMask_coeff, spread_testBit hx, Polynomial.finsetSum_coeff]
  by_cases he : j % 2 = 0
  · simp only [he, decide_true, Bool.true_and]
    by_cases hlt : j / 2 < Nat.size x
    · rw [Finset.sum_eq_single (j / 2)]
      · have h2 : 2 * (j / 2) = j := by omega
        by_cases hb : x.testBit (j / 2) <;> simp [hb, h2]
      · intro i _ hi
        have hne : j ≠ 2 * i := by omega
        by_cases hb : x.testBit i <;> simp [hb, Polynomial.coeff_X_pow, hne]
      · intro habs; exact absurd (Finset.mem_range.mpr hlt) habs
    · have hbf : x.testBit (j / 2) = false := Nat.testBit_lt_two_pow (by
        calc x < 2 ^ Nat.size x := Nat.lt_size_self x
          _ ≤ 2 ^ (j / 2) := Nat.pow_le_pow_right (by omega) (by omega))
      rw [if_neg (by simp [hbf])]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hne : j ≠ 2 * i := by
        have := Finset.mem_range.mp hi
        omega
      by_cases hb : x.testBit i <;> simp [hb, Polynomial.coeff_X_pow, hne]
  · simp only [he, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : j ≠ 2 * i := by omega
    by_cases hb : x.testBit i <;> simp [hb, Polynomial.coeff_X_pow, hne]

/-! ### Certificate checker -/

/-- Evaluate `x` to a literal before continuing. -/
private def force (x : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x

private lemma force_eq (x : ℕ) (f : ℕ → Bool) : force x f = f x := by cases x <;> rfl

private def sqMod (n a b c x : ℕ) : ℕ :=
  redOnce (mkM n) a b c n (redOnce (mkM n) a b c n (spread x))

/-- Square `k` times modulo the pentanomial, then continue with `g`. -/
private def iterC (n a b c k : ℕ) : ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun x g => g x)
    (fun _ ih x g => and (Nat.beq (Nat.shiftRight x 1024) 0)
      (force (sqMod n a b c x) (fun y => ih y g))) k

/-- Carry-less product `acc + v * z`, then continue with `g`. -/
private def clA (k : ℕ) : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → Bool) → Bool)
    (fun v _ acc g => and (Nat.beq v 0) (g acc))
    (fun _ ih v z acc g => force (Nat.shiftRight v 1) (fun v' =>
      force (Nat.xor acc (Nat.mul (Nat.land v 1) z)) (fun acc' =>
        force (Nat.shiftLeft z 1) (fun z' => ih v' z' acc' g)))) k

/-- `1 + u * (X ^ n + X ^ a + X ^ b + X ^ c + 1)`. -/
private def bez (n a b c u : ℕ) : ℕ :=
  Nat.xor 1 (Nat.xor u (Nat.xor (Nat.shiftLeft u c) (Nat.xor (Nat.shiftLeft u b)
    (Nat.xor (Nat.shiftLeft u a) (Nat.shiftLeft u n)))))

private def chkL (n a b c : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], x, r => iterC n a b c r x (fun y => Nat.beq y 2)
  | (s, v, u) :: l, x, r => and (Nat.ble s r) (iterC n a b c s x (fun y =>
      and (clA n v (Nat.xor y 2) 0 (fun w => Nat.beq w (bez n a b c u)))
        (chkL n a b c l y (Nat.sub r s))))

private def sums : ℕ → List (ℕ × ℕ × ℕ) → List ℕ
  | _, [] => []
  | d, (s, _, _) :: l => (d + s) :: sums (d + s) l

private def cover (n : ℕ) (ds : List ℕ) : Bool :=
  decide (∀ e < n, n % e = 0 → ∃ d ∈ ds, d % e = 0)

private def cert (n a b c : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (0 < c ∧ c < b ∧ b < a ∧ a < n) && (cover n (sums 0 l) && chkL n a b c l 2 n)

private lemma ofMask_zero : ofMask 0 = 0 := by
  ext i; rw [ofMask_coeff]; simp

private lemma ofMask_one : ofMask 1 = 1 := by
  ext i
  rw [ofMask_coeff, Polynomial.coeff_one]
  by_cases hi : i = 0
  · subst hi; simp
  · have h1 : (1 : ℕ).testBit i = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact hi
    simp [h1, hi]

private lemma iterC_ok (n a b c : ℕ) : ∀ (k x : ℕ) (g : ℕ → Bool), iterC n a b c k x g = true →
    ∃ y, g y = true ∧ penta n a b c ∣ (ofMask x) ^ (2 ^ k) - ofMask y := by
  intro k
  induction k with
  | zero => intro x g h; exact ⟨x, h, by simp⟩
  | succ k ih =>
    intro x g h
    change and (Nat.beq (Nat.shiftRight x 1024) 0)
      (force (sqMod n a b c x) (fun y => iterC n a b c k y g)) = true at h
    rw [Bool.and_eq_true, force_eq] at h
    obtain ⟨h0, h⟩ := h
    have hx := Nat.eq_of_beq_eq_true h0
    obtain ⟨y, hy, hd⟩ := ih _ _ h
    refine ⟨y, hy, ?_⟩
    have h1 : penta n a b c ∣ ofMask (sqMod n a b c x) - ofMask x ^ 2 := by
      rw [← ofMask_spread hx]
      have := dvd_add (redOnce_dvd a b c n (redOnce (mkM n) a b c n (spread x)))
        (redOnce_dvd a b c n (spread x))
      rwa [sub_add_sub_cancel] at this
    have h2 := dvd_sub hd (h1.trans (sub_dvd_pow_sub_pow _ _ (2 ^ k)))
    have e : ofMask x ^ 2 ^ (k + 1) - ofMask y = ofMask (sqMod n a b c x) ^ 2 ^ k - ofMask y -
        (ofMask (sqMod n a b c x) ^ 2 ^ k - (ofMask x ^ 2) ^ 2 ^ k) := by
      rw [pow_succ', pow_mul]; ring
    rw [e]; exact h2

private lemma clA_ok : ∀ (k v z acc : ℕ) (g : ℕ → Bool), clA k v z acc g = true →
    ∃ r, g r = true ∧ ofMask r = ofMask acc + ofMask v * ofMask z := by
  intro k
  induction k with
  | zero =>
    intro v z acc g h
    change and (Nat.beq v 0) (g acc) = true at h
    rw [Bool.and_eq_true] at h
    have hv := Nat.eq_of_beq_eq_true h.1
    exact ⟨acc, h.2, by rw [hv, ofMask_zero, zero_mul, add_zero]⟩
  | succ k ih =>
    intro v z acc g h
    change force (Nat.shiftRight v 1) (fun v' =>
      force (Nat.xor acc (Nat.mul (Nat.land v 1) z)) (fun acc' =>
        force (Nat.shiftLeft z 1) (fun z' => clA k v' z' acc' g))) = true at h
    rw [force_eq, force_eq, force_eq] at h
    obtain ⟨r, hr, e⟩ := ih _ _ _ _ h
    refine ⟨r, hr, ?_⟩
    have hs : ofMask v = ofMask (Nat.land v 1) + X ^ 1 * ofMask (Nat.shiftRight v 1) :=
      ofMask_split v 1
    have hm : ofMask (Nat.mul (Nat.land v 1) z) = ofMask (Nat.land v 1) * ofMask z := by
      have h01 : Nat.land v 1 = 0 ∨ Nat.land v 1 = 1 := by
        have : Nat.land v 1 = v % 2 := Nat.and_one_is_mod v
        omega
      rcases h01 with h | h <;> rw [h]
      · rw [show Nat.mul 0 z = 0 from Nat.zero_mul z, ofMask_zero, zero_mul]
      · rw [show Nat.mul 1 z = z from Nat.one_mul z, ofMask_one, one_mul]
    rw [e, ofMask_xor, hm, ofMask_shiftLeft, hs]
    ring

private lemma ofMask_bez (n a b c u : ℕ) :
    ofMask (bez n a b c u) = 1 + ofMask u * penta n a b c := by
  unfold bez penta
  simp only [ofMask_xor, ofMask_shiftLeft, ofMask_one]
  ring

private lemma coprime_of_bez {p v y w u : (ZMod 2)[X]} (h : v * (y + X) = 1 + u * p)
    (hd : p ∣ w - y) : IsCoprime p (w - X) := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨-u - v * t, v, ?_⟩
  have hX : (X : (ZMod 2)[X]) + X = 0 := zmod2_add_self X
  have hw : w = y + p * t := by rw [← ht]; ring
  rw [hw]
  linear_combination h - v * hX

private lemma chkL_ok (n a b c : ℕ) : ∀ (l : List (ℕ × ℕ × ℕ)) (x r d : ℕ),
    chkL n a b c l x r = true → penta n a b c ∣ X ^ (2 ^ d) - ofMask x →
    penta n a b c ∣ X ^ (2 ^ (d + r)) - X ∧
      ∀ e ∈ sums d l, IsCoprime (penta n a b c) (X ^ (2 ^ e) - X) := by
  have adv : ∀ x y d k : ℕ, penta n a b c ∣ X ^ (2 ^ d) - ofMask x →
      penta n a b c ∣ (ofMask x) ^ (2 ^ k) - ofMask y →
      penta n a b c ∣ X ^ (2 ^ (d + k)) - ofMask y := by
    intro x y d k h1 h2
    have h3 := dvd_add (h1.trans (sub_dvd_pow_sub_pow _ _ (2 ^ k))) h2
    rwa [sub_add_sub_cancel, ← pow_mul, ← pow_add] at h3
  intro l
  induction l with
  | nil =>
    intro x r d h hx
    obtain ⟨y, hy, hd⟩ := iterC_ok n a b c r x _ h
    have hy' : y = 2 := Nat.eq_of_beq_eq_true hy
    have := adv x y d r hx hd
    rw [hy', ofMask_two] at this
    exact ⟨this, by simp [sums]⟩
  | cons q l ih =>
    obtain ⟨s, v, u⟩ := q
    intro x r d h hx
    rw [chkL, Bool.and_eq_true] at h
    obtain ⟨hs, h⟩ := h
    have hs := Nat.le_of_ble_eq_true hs
    obtain ⟨y, hy, hd⟩ := iterC_ok n a b c s x _ h
    rw [Bool.and_eq_true] at hy
    obtain ⟨hb, hl⟩ := hy
    have hy1 := adv x y d s hx hd
    obtain ⟨h1, h2⟩ := ih y (r - s) (d + s) hl hy1
    rw [show d + s + (r - s) = d + r by omega] at h1
    refine ⟨h1, ?_⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · obtain ⟨w, hw, e⟩ := clA_ok _ _ _ _ _ hb
      have hw := Nat.eq_of_beq_eq_true hw
      rw [hw, ofMask_bez, ofMask_zero, zero_add, ofMask_xor, ofMask_two] at e
      exact coprime_of_bez e.symm hy1
    · exact h2 e he

private lemma irreducible_of_rabin {p : (ZMod 2)[X]} {n : ℕ} (hn : 0 < n) (hd : p.natDegree = n)
    (hfrob : p ∣ X ^ (2 ^ n) - X)
    (hcop : ∀ e < n, e ∣ n → ∃ d, e ∣ d ∧ IsCoprime p (X ^ (2 ^ d) - X)) :
    Irreducible p := by
  have hcard : Nat.card (ZMod 2) = 2 := by simp
  have hp0 : p ≠ 0 := by intro h; simp [h] at hd; omega
  have hnu : ¬ IsUnit p := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnu, ?_⟩
  intro g h hpgh
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hng, hnh⟩
  have hg0 : g ≠ 0 := by intro hg; simp [hg] at hpgh; exact hp0 hpgh
  have hh0 : h ≠ 0 := by intro hh; simp [hh] at hpgh; exact hp0 hpgh
  have hgpos : 0 < g.natDegree := by
    by_contra h0; push Not at h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)] at hng hg0
    exact hng (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hg0)))
  have hhpos : 0 < h.natDegree := by
    by_contra h0; push Not at h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero (show h.natDegree = 0 by omega)] at hnh hh0
    exact hnh (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hh0)))
  have hglt : g.natDegree < n := by
    have := Polynomial.natDegree_mul hg0 hh0
    rw [← hpgh, hd] at this; omega
  obtain ⟨f, hfi, hfg⟩ := WfDvdMonoid.exists_irreducible_factor hng hg0
  have hfp : f ∣ p := dvd_trans hfg ⟨h, hpgh⟩
  have hfrob' : f ∣ X ^ (Nat.card (ZMod 2)) ^ n - X := by
    simpa only [hcard] using dvd_trans hfp hfrob
  have hfdvd : f.natDegree ∣ n := hfi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hfrob'
  have hflt : f.natDegree < n := lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hfg hg0) hglt
  obtain ⟨d, hed, hcopd⟩ := hcop _ hflt hfdvd
  have hf_sub : f ∣ X ^ (2 ^ d) - X := by
    have hsub := (hfi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)).mp hed
    simpa only [hcard] using hsub
  exact hfi.not_isUnit (hcopd.isUnit_of_dvd' hfp hf_sub)

/-- The statement for one degree. -/
private def G (n : ℕ) : Prop :=
  ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p

private lemma of_cert {n a b c : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : cert n a b c l = true) : G n := by
  rw [cert, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, cover, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, hcov, hc⟩ := h
  obtain ⟨hf, hco⟩ := chkL_ok n a b c l 2 n 0 hc (by rw [ofMask_two]; simp)
  rw [zero_add] at hf
  refine ⟨penta n a b c, penta_natDegree h1 h2 h3 h4, penta_support_card h1 h2 h3 h4,
    irreducible_of_rabin (by omega) (penta_natDegree h1 h2 h3 h4) hf ?_⟩
  intro e he hen
  obtain ⟨d, hd, hdd⟩ := hcov e he (Nat.mod_eq_zero_of_dvd hen)
  exact ⟨d, Nat.dvd_of_mod_eq_zero hdd, hco d hd⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c309 : PLift (cert 309 10 6 4
    [(3, 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e0d9,
      0x43),
    (100, 0x1e7f69c3b82bb940237a1a161b5db65782e4a6d66ace353a52e8571b88eeba737a29d3ed05eb53,
      0x7ff71651132e761e23d0f321474a16cfc5014b851cc898dee4ab251ac2c0c7362a7ece2a19725)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c311 : PLift (cert 311 7 5 3
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c313 : PLift (cert 313 7 3 1
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc3,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c315 : PLift (cert 315 10 9 1
    [(45, 0x790fb9c740540fd4df5a304a6940e7a7a9baa60813068a8ad1a1ec25d03368e9c0afd9b73d3c2dc,
      0x28e622fea0254cb3668bcf7356197705530784a0543f834d0654b83dd7621398f6c10683d2bb63),
    (18, 0x7a0eceb50661629c3b580088fc040a6e5c666782f518c830dfab15a0514fe9071f3288acfae4e92,
      0x20316e27897a638b6262742f1ab47bf8dbebc6e3b8527a8d0b9270649feeb8edeb0f7a761ea6dd1),
    (42, 0x2ca3806ac188ca638a8278e5b3376cea7ceaeec88756a98702a9cd6d2109eeca5bdeb7574d2f812,
      0xa9e87dc75004e81b78441b992410d48a42eeee1ca928db04162e4020c5c5a8f56ca17a53fd34d)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c317 : PLift (cert 317 7 4 2
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc6,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c319 : PLift (cert 319 11 2 1
    [(11, 0x540ab04462fd60d98e9d6e65fc7a4fe07b643afec76b0c3925a719cd0c9d00ffdbfaf07d51d12023,
      0xa81542ac94719fb9a5f974a02a69a0ab2a05358fa9d4f1aec1),
    (18, 0xf9ab49364d01c458bc8d22f8fd7b1637ea35919e539e0dcecfcdf16c2835c587189066e339c9b81,
      0x37ddb288bf9a2006cdfcc3a10bb065192a04f3efdd2d66bb1c21b3988c63ef3d1a2c179e44590c2)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c321 : PLift (cert 321 7 5 2
    [(3, 0x5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5f9,
      0x2f),
    (104, 0x22a5dd93d0e16d76c1746a667f0b0a118bace6e2f51366e137ddcfea1b96cccd1a4aed045acc2171,
      0xad667dca04f3eacd6bf8847834ab4fbca5e24084d1f10b014d65c7a24b1b8dae8755dd715fc0f6a)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c323 : PLift (cert 323 10 3 1
    [(17, 0x6b25ad849f5530c19d40a3535e4fb0dc2fe0a79ae081af94c2298faefc6a31c4b4aedd8256469c4e,
      0x1dd92c01e09942b3f7a77c8a9c38160aaf9c8a6fcaa18553efdcf801ec003a7bc51ac5e7814d347f),
    (2, 0x46d80aeaa3aca7368bc3d94dcc9ec4a892541d4bfa16cbf7faf73e16d1bed06538e9b0a2658b67978,
      0x3e8ac1bc18d8b00d2871fb8fba29304531af1253fefc4f650c329242f9a776f9dcd538c72252450f7)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c325 : PLift (cert 325 10 5 2
    [(25, 0x186097e24436273e59ca875a6edb830116a7e69d7cadf9c02c1c1072670d34f00fdbfa279724b21e83,
      0x552650e570d78ea02040316cbcd1c949623d0a6c73d3f2f7cc6abb44431849ab186700991922a4214),
    (40, 0x100d4db9035a90582b858b6b4784b22785e736ea7835f475bf34086b6c336b11dadee52d85fb73700e,
      0x2cca7dc65d3ffc069cd6fd4bd9143e963c753b7d3fa07b85a219a865d7738c496f928b6a91e69e167)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c327 : PLift (cert 327 8 5 2
    [(3, 0x36eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76ebc,
      0x6d),
    (106, 0xcd1107cd9cb88c057ddb9f657721ac594c9593cb9ade721b71677dc0e00510ccf19135bec53339d2,
      0x68f0659ea7c721b8fd4c23483dfc7f06f5c90fe11e76a936ee1b328e8d576a16281826a1db79a08d)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c329 : PLift (cert 329 8 6 3
    [(7, 0xa4fa3803efd3ad19e108f3bf6116c11349f47007dfa75a33c211e77ec22d822693e8e00fbf4eb467c0,
      0x527d1c01f7e9d68cf08479dfb08b6089),
    (40, 0xf6e8dbee7c3ea1d2888b7f1b5bad23cf77c4f816ee41c67312cb55e107b5feb73b1a57e28d2233962b,
      0xd4bf4b115ac40b8f07291c5f4c161da887c31d12fb67633060831a0f2d8effbde42e56a02183962ea)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c331 : PLift (cert 331 10 6 2
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1e,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c333 : PLift (cert 333 8 4 2
    [(9, 0x192a9ee69e5efa4d5532f492f2a16401723e1e2bff6109fbe0c8dff80f7bbdc3ba4aeb4e3d45014c30b7,
      0x6316dfb62d70c3ebe1808bf412cd5ad5869ce6bf1257f13),
    (102, 0xe2a38c02029a47713b747480d07319c218739b9d7e12926cb0a2181739def4605fd6401cb2234bd4b97,
      0x5dd5be98ea174fae618ad6914ba78d55545e0d4b38ebd97649d6fa49776b76d3d3cbd4ab6edfcdb8b54)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c335 : PLift (cert 335 10 7 2
    [(5, 0x3cb5dfe1f96bbfc3f2d77f87e5aeff0fcb5dfe1f96bbfc3f2d77f87e5aeff0fcb5dfe1f96bbfc3f2d6a7,
      0x796bbfc3),
    (62, 0x45db68f75486057e0c4bc1b173581212d77f1d0d21fe84feebf9f49bfe124a9e4a152a845a998c3b31ed,
      0x32e9cee8a3683dc47d24cf42d3ff32f0dc6c213cdb6dd2fdb4f706db7e8c7a69337aff79f57a5ed87fe4)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c337 : PLift (cert 337 10 6 1
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1f,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c339 : PLift (cert 339 16 10 7
    [(3, 0x502040810204081020408102040810204081020408102040810204081020408102040810204081020e210,
      0xa1),
    (110, 0x4fe389cc12e8e83925c2b768819187e0626a88c1bb85e49f7763b80756f50063dc440f93d982dd4dd3538,
      0xc5b3f4302c343b2b9fe6fb7f684cd3148e89c108814d0616684105ab071dda36137507777c9108721061)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c341 : PLift (cert 341 10 8 6
    [(11, 0xb9d24491d4284effad48126e1c0822af16a9953e066bc463b75dc105e9a1b2f501fcd95f6fb4e8dfcbe06,
      0x16489fa9d8871055),
    (20, 0x17650952b8fcb80faa58c6eb492576fd9cc00974b0f7fcc68852106ea6fef4207b468a5ac7cc72249112f7,
      0xe0a4b813155f8b1c8c3d89b3d7b5f03708fbe3d9744b824f673d10a25d9ec8acb7a60d2383974e1e4fb0e)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c343 : PLift (cert 343 10 8 5
    [(49, 0x52ee10ec2cd5690cbaeda71789b8c3c2ad30c573cf49c716c80a1484f65ce37a3c8191b38758337b7d1a1e,
      0x16272c42debf5403bea20a64482ef2ef277094f8761fc145804ecb918166592f1a9ff9f89942fe7666fd49)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c345 : PLift (cert 345 8 4 2
    [(15, 0x14fcb8c63b31d8c26dcea709a11907c24ee9a31d206699eff3025f1031fe46cbfd7176811a5548096917eb9,
      0x7ce5be3cd342038acbb775ca2017ce57c656558b16f50c0c95d370597ecea01fc3d932cf3274e2401cc41f),
    (54, 0x198d35312f61a44613f80820975c6f728b90b1d8105ac5e9069198278b8f150373313a3903a55b6e0bf202b,
      0xd3e1d093af86d75141d8aa30776538afd255ba8dbbad421bc9d4bd502ddffd4780afed41e06eaf70020146),
    (46, 0x9634adcb1115bec01d7c199df1af61af0cef8c77e205f45edf7d7c5d78e32879701cd5568a8bb6eee09212,
      0x4c3787a03982f4772062c7711e704a53fac78d3f1ce0f4fa5770c8abec3e518bced7025e191103c5652e0f)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c347 : PLift (cert 347 11 10 3
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfc,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c349 : PLift (cert 349 6 5 2
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c351 : PLift (cert 351 8 6 3
    [(27, 0x45581cd08a0755aef8578c2b34fea1b7ed9bda57ca28ff99e1a9aa96a398eda6b889ec8ae69b63bbbafe7b9a,
      0x107f66549b146dfb5a4cc0fb87ea237f54d6a620535ba6c025d7b4b0ffd6f333f06b41144b631f0cc2a5ba83),
    (90, 0x7ca6724dbdcb809c16c7a1a6dd5153f40f65f9dbf2fd091b24fe533549016cbc9eba562dcfe2af34e0008d36,
      0x2e4e93d3580654d01e45ee923040ddf1ee4ab3ffea8d401df05390c39e25dc4df2690ad2692d08f8ac154c6b)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c353 : PLift (cert 353 9 7 4
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff38,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c355 : PLift (cert 355 6 5 1
    [(5, 0x7cd4ab0979a95612f352ac25e6a5584bcd4ab0979a95612f352ac25e6a5584bcd4ab0979a95612f352ac25e4a,
      0xf9a95613),
    (66, 0x175fced0dfecbfa3900df727866def8de50192cecdc47368df935cf17684fc00183ded3aab78e443dbcbde4bf,
      0xfd574306f41835e49e019dacf10aa806548569a425402e995c2d388943c2e602c7a6604a09ff86b7e6701fd8)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c357 : PLift (cert 357 11 10 2
    [(21, 0x18e991cc2f5e84c58b4da02acc923d3df534f1a38a68d6e8acb60361705beebe63699af5870b90f472fd603aa3,
      0xbfc6a83697ec46c7e552a0a1a7ed763b4001b4a032b4314cf22c2cf0a6137679a01a9dca6879b6a0384c637f),
    (30, 0xe6ddd9a57392b52503735b3f0437888bded13a8d0440195def8654dd3a484ee30be3579dbe887b0f18a7c7665,
      0x2d8f4bfa3291a50c4ca93f3a15c918c5da72ddb3cf16edf809698564c1fdb08d2de08b4e518904beed1e5573a),
    (68, 0x14d5bf8021c3979e1f808b308945a6ec32b97868d1176136d9a3ad034a700f2a70f29222d4589d8c9d0ebbc10b,
      0xf60938ac5f06d020f70a1ee064f3e6ee801ec40a23b8c2d15b0858274fbc972a4bc30f21fdcaf7fde2b36cfc4)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c359 : PLift (cert 359 9 7 1
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3f,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c361 : PLift (cert 361 7 4 1
    [(19, 0xa4236489f2daa5d02ad1ca20a306373bdde5d0eaa15f952c17066175cc6a195c7ca0a0f23aede5958b1e73c1ed,
      0x5d787e000c585a6cfcc65128a1b83df6361ad0c6096d363db85fd5fee8af8eb49e6d6b05dff9bd9511151a9384)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c363 : PLift (cert 363 8 5 3
    [(33, 0x4fdda57e02a93ae544fa643e8ee59506ffe2b0fa832098a30cc95e51c53f73534c6275369b2cb3e2c6b92102ac7,
      0xcf85f9b581ecdf1cd905725ea47f5129eb733e7ebc7ec9f3bbb332e9778689a25fea2236aebcd7497b1c35745c),
    (88, 0x170b4ed68e16f71ae29a24a514f597274a57e792a192281562afe07dc944ad154a5dca0e7ada98f3547a7b7810d,
      0xdc558f06de45b4636d4c5dc0773b6670986b08bc57b26ab4ecf4bd8ceead508a0d030a1e5e6c086e58fceaba0c)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c365 : PLift (cert 365 9 6 5
    [(5, 0x2e6d62a25cdac544b9b58a89736b1512e6d62a25cdac544b9b58a89736b1512e6d62a25cdac544b9b58a8973698,
      0x1736b151),
    (68, 0x2180b220bf8f4bc3181d4b123a8d7c9918a080e5d5e8d0070ebca5d78a63b118cbb257380079ebf305d050b7235,
      0x1c4dd34e143dfac5e6d3c950f5c66d15bf50106f504adbe48b507f1b6e0b96cac42a891914413853a924ff373d4)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c367 : PLift (cert 367 9 4 2
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff06,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c369 : PLift (cert 369 11 10 2
    [(9, 0x415ccd79afd22f587be2412191216af2e8fa36a9cad30a22d7c4db723bac22694e2d338d73f7612e92146e9e5571,
      0xc3b45c74d7b2574c0243d9b3da96d627775c9f),
    (114, 0xd7998802300c5e76e3605c78ec3dfd19f955162ba74e949e788f919c321c0a59c683f209b97902b0169f31c78ad3,
      0x1179fb6c54533ca4bf9322d087ece75d87f4c6c75d847424b3b33acb32acbb561751d97c010418e10ee43e65ab7c)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c371 : PLift (cert 371 8 3 2
    [(7, 0x44ef8ce39270d187913dc0899367a0fd09df19c724e1a30f227b811326cf41fa13be338e49c3461e44f702264d967,
      0x89df19c724e1a30f227b811326cf41fb),
    (46, 0x47c665a168f6eab8502397f24a25989cb5f7c1907b890fa812974996a32194b0215cb83d6b80c9d3a862199c3b817,
      0x31004d8b4f8bb299aa4956d3a8ef9e5f6c0d559f9b425a28cc676b82190475edd556de2c830c5f32f83444c1b5888)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c373 : PLift (cert 373 8 7 2
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbe,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c375 : PLift (cert 375 4 2 1
    [(75, 0x7e071070682a9d5e70729d2175272b0e57b743ced800656ebedb3a97dfc74c3b229a89a99644531bedcc99b4042dd0,
      0x24c0e39c244aac4edf3ce5e95f85a9be8c8ed750f2891c1388017c1b26023fdf7661a3130a2cb4e79abd6a5f8d20eb),
    (50, 0x2630426347cfbfc8e900832cf312250460967242b4a5fd8a71ce83123b166212fd87ae64d968579c40bea82927131d,
      0xe7389963bbe00a22b0dd5e7bc45cc477560f98639e9fa0824fcdc184224a5abc03a8160abe6bf11a166a09c611623)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c377 : PLift (cert 377 8 3 1
    [(13, 0x15aff75f3fc39f122773e4fcc7bcc8ef6ee54eb02281928749ff2960981dd03a98e8211a5b40f06de65a9040a8a20f6,
      0x54f1e6baccd67a434d4ec0311bfdc76a3b1cb25d2a597a526ecb220768f80084f251bf6a529d622a258722a3bd3),
    (16, 0xbc7bba919a4e54f00633ee460adf880555d9364e50a0b6920284dba31e4073c4f788a4fd68536896307535969ae57b,
      0xa789226a41228baab69c416b6c46897541404a2fb914073e71fd3130f4a395eb166a50246e17dd50c1bec982fbab6)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c379 : PLift (cert 379 10 8 5
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe70,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c381 : PLift (cert 381 5 2 1
    [(3, 0x1c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c98d,
      0xe5),
    (124, 0x542afcffaf55f481237a598282a30d6f239e6d33705f0f9ee7b99cb4a9213773c380eb6e48c8d366bf810432bae5512,
      0x1af0ed4c586f1f8433b811d9eeba397306cddf451f8bebc2704b45dbd0db14091933483d9181f07109d09fc594002e9)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c383 : PLift (cert 383 9 5 1
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c385 : PLift (cert 385 6 4 2
    [(35, 0xff4f13a85f75f43ae99861109c4428d3f58ab3100db579fda2b2257528cc129583b72a65f77be8b1a394b58de8c773f1,
      0x2e26d6befed6b5fe2062c9ae2d656f70f38cd7fdb751d1d7a680b68ec89e5cba6b0c0d375b566142a0436b2768b3456d),
    (20, 0xaa201588b0afe27c29c67d558060061de56a9dada0940df205aa3791262bd943687792653073d054da0b8780325e5726,
      0x1b42441c7bde4cf960014a10cd543b0c760617c1715f19731f12330d4b15d0352fc83954c543a496ed91f67a20f8e0bb),
    (22, 0x1fb38f250e5f256e888abc982dfb084be3759c8fdf5d93398cdebb1b44d189226887c391ef192b5c89dd0202877b30e7e,
      0xe5c146d9336cdd9cbbdc4ba62151463c97aecd147a40df9329d603b6e99e017fa8ddb91cc2062719780c6f2fc93e1c79)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c387 : PLift (cert 387 8 7 1
    [(9, 0x17c826543bdd869041584b80767b7f4e4ac286b4eb00916cde5a4c489493fd5dfcce53145c673f9bbe3ab21cc81e16b78,
      0x7051b45369fc8d4f44de1a73377135a2f),
    (120, 0x41f0fe71dd6cf063f8d6ee529ed99b3cdd83580f1e618dce52dcd6e2402d3f354270146c5c77cdb6129f831af2ccc2833,
      0xbe4d68c8fa4ae1996495bd734acd8761b8a3035d79ded40c929c87ca5336ca99ca55a8c6c451ac60e9e8fb5752fb46a6)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c389 : PLift (cert 389 10 9 5
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef0,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c391 : PLift (cert 391 6 2 1
    [(17, 0x6cc3c7e1c47571ef840549e383b2307f01bcd8a83fe7a1e3d887cce3b7c7915a4f470931191f3182c91bf527cd76e1a030,
      0x1fe42140d0c9a63fc570f96fe307d44fdaac9ee0c2c4efaaee2c760f15a28ec123eb895f835aafa313c5abe61d8ef591db),
    (6, 0x627d9e0ff26814d544eafbabd1367aa6f188409ef1d276c4bf8ad985edcf1c953190c54be32d1f5179a979c9d7df55d9c7,
      0x16e44076fafc881d56aa746fccca526126b358a2af279ea4dcfa80806a80a2cd0744ddc389f79006939008de4d4078f675)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c393 : PLift (cert 393 7 2 1
    [(3, 0x140810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081073,
      0xa1),
    (128, 0x17a4ce13f83526a0d1a098dd09b323231e8a35573e7caaf24e6bfa0fdffb0c8ab78d8eaf7e2678c38472a256b7ac1fb4509,
      0xa6cb5aecf3add40e97dbcee62b832784eb4044015b15e9e0799bd480e6d8f892b169644843578a2e55329d220547953de5)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c395 : PLift (cert 395 11 6 5
    [(5, 0x854956690a92acd2152559a42a4ab34854956690a92acd2152559a42a4ab34854956690a92acd2152559a42a4ab3485416,
      0x10a92acd),
    (74, 0x560d7715ca2889be921248fbb8d710063be7043e5b54e337ce791606668bce4519198a3d13002dc2d99ecf2d223131df818,
      0x3555552d351077e9fa51392e4cbc8fd3343cd2c6d15ce4c687d53f951faa6fb774c2fcc52f8c6fba8c1658d612402b71059)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c397 : PLift (cert 397 12 7 6
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff820,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c399 : PLift (cert 399 11 9 2
    [(21, 0x7c14d2f810da0c57122efae73db1bbcc28f2fb2b30b5d5213fd2eedde84f18fca77e5b9cd5796013332442ef74be87b5df02,
      0x1f71d8b166041ed208b612030fbc9f95eae8aa27299bf49375d5a6350f2e48211489608fdcd234434e664860608eaccf86c3),
    (36, 0x384ad45c167899ba11ea018b82e2fb80dd1f2f8297d2a02f8eddc950a0abdd8cc0b9dcfdf1edd36dbf1f95a1adc8a583c8cc,
      0xba8b18d9afb6d5e05ee7aae50a2276d9fb3a5a25d7cf89de559e09f19407bb8f59575f2855ac8de787219283a236b793fa1),
    (76, 0x5be27d3db240b680bba57842f86a9a85301b2e61e6421a7eb79d4be5086fb48c78b67d2e2cc37da7d779143e7f7083fbcc80,
      0x3048e18eb182620958b13a8a8d1d9d3a83d257f51cae7def720a119b3e7ebd490395d1c69e92fe0ad0fe9a88dce1cb57c9d5)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c401 : PLift (cert 401 12 8 5
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff870,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c403 : PLift (cert 403 9 8 5
    [(13, 0x9f90e8843bc287bf0e4db0effca14673bf0a37e540fe399885aa059d67f17646641106047b42aa66d118253779254055ea40,
      0x12cd3dfebc13e071a6c9a1dc32f6958aae4a5b2163bdd9bbbfc574d99551bc044227e7398743a1),
    (18, 0x7f1f17007ca3e2061df0bf61269db6588cd41b58394fdbe570723af20ec1ead12be53c5530b837c6979b29cc8d81e41d35c3e,
      0x3d7da5937deca62602e06732743f4df7954c5f228fe691f91e00fb2d170130297e72fe1100866433d126e5a3abdf896bdef91)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c405 : PLift (cert 405 13 8 2
    [(81, 0x184169ab60454ef794902c972553bf257bc00f55cc39350f31e7ec11c78594352da583f3989613bac66453434deca76c38f9b6,
      0x71b0165254abca287334215bfb9ab5160a784c03e376c811c3e516d02934cfc21d52f159970faaca104fdce1653e3ebd68e99),
    (54, 0x1922e83e4a02dde20f693876e1e2403a6b28c28eefde2ac79955bee5073b980efa74a6cba4e77eaac7d251228e307b81a73d54,
      0x60c5dd6e8893d88ed8d26ffc5e1f8913f439ef613edf6cff9b6e5c180948d28e45097721966e0f6146607b12760f9091abaf5)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c407 : PLift (cert 407 9 7 5
    [(11, 0x23f18a2651ea18b868cd7fe63fece39a9374d80dea3f321c78e5f605af09f3271fb2888a0e3ceb711fdb07dca397ae708c988f,
      0x14850171b8a7f7f),
    (26, 0x1e38fcae9b5af553e04f394cc43e1fc6a8b9ab114927a2ebe6f0f0a863b2bd037835ad270bd04d26358363bf4742c4124cc73f,
      0x345de8c6691ddbee42c9b9886c4b984ee5fa980fc6c34c655e7b2616fa066f67f653b6fb9cd94036439c8b3c103296fb24265)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c409 : PLift (cert 409 7 5 3
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c411 : PLift (cert 411 12 10 3
    [(3, 0x81020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040804,
      0x1),
    (134, 0x4f1a8d5eff348987ee2757cb8b80b8bae5567b3bf81971c30c1567bd26f1689e31e7949e0f3683c35ba704a8165e0d310fc1d69,
      0xb8f1a60dfc270680ce275893bd1773d1b6b0d7c7fb6befba7c5f9cc6f42871959be40f4c653d7337192919dcdaf4f8cc51fa7b)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c413 : PLift (cert 413 10 7 6
    [(7, 0x1f9eb42f6db915f43b21420be6d8ea9a5f3d685edb722be876428417cdb1d534be7ad0bdb6e457d0ec85082f9b63aa697cf5a2c9,
      0xfcf5a17b6dc8afa1d90a105f36c754d3),
    (52, 0x1d74a94d22ad63fe03b5fe168aaa7cef6f4ff90f2588a7d6d5118ff691e706018e93fbb25a3b9263c07781fb774367587236a7a,
      0x92dbdbfef835269a0c375a765063297f960803f51334921a0ae2c38bba4bf6f2c6ed6940448fcd2439da8457a061edbfbde173)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c415 : PLift (cert 415 9 4 2
    [(5, 0x3708aff0ee115fe1dc22bfc3b8457f87708aff0ee115fe1dc22bfc3b8457f87708aff0ee115fe1dc22bfc3b8457f87708aff0e3a,
      0x6e115fe1),
    (78, 0x49659d04eed312c53f39595ae5183bd78a7c927ad166cae614319ff9ece4c5f9dca03ab1a1d94e1cc05fc3172e4d3aab8feb070e,
      0x1724a2b53decbc7e8b2aa9b9fc7a3a5d75fd39e4d7eb5b6ce7d1e9288ea9bf2124a5c40cd4c4685ba8aebe8b263edd7d321d09e5)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c417 : PLift (cert 417 10 3 1
    [(3, 0xd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7aef2,
      0x6b),
    (136, 0xb48b07cbf68ed30a698c05f7950e6c155cb0e13f545f238ea1b34e4c7a2c9d31289631204c497efa1a2f2a65768b8cbcdad15b1,
      0x390d58dbcebeb0589cf70a2d266a9f62412fd376166d20c53e28c4290a4f074325ac91de4f7fbab0f5a7da853efe204297a5820)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c419 : PLift (cert 419 15 5 4
    [(1, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc008,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c421 : PLift (cert 421 5 4 2
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c423 : PLift (cert 423 9 5 3
    [(9, 0x24012e5025fcb5a48265649abe42956135edc759185a5319257124fef15eda093fb75ae43359c5d7b6c33366da78fd2a8e30398938,
      0x13619c4da79339394505caf99),
    (132, 0x19616b402bcef7a30950c9d06a3c20963e61b96d53a346a89bee1d456ec247d0ca00dd7e5ca0849e30656fe3927dd959ebb22bb9b7,
      0xe2d2136c8caf928d5cda997d7d806a5260c8fc6fa37f705bf0cc0f2109638a909a720de62e134c16daeee2cec940b459cac5893c1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c425 : PLift (cert 425 7 4 3
    [(25, 0x2456dd962acdf622138401acf0feefd7268024a392262cb0b77485fd2ca83f02e4a5b0ee2d140e78447820234056c8558c56a52eb2,
      0x16af18c4f2e6cec9c334c85aac319b82154e5130b26401070cadfa2b28a1b8bf07e19a11204949ade80322aa200147ccba51e7b7c1),
    (60, 0xdd6df4bb6816ba648526aeeb90de45ec8fdb8af778dcade3bf55259411c9ee57b89188422605b6bf2771bfda36ab90dfc66d89c5ee,
      0x5cc0c8a6bbfeac3a1a8cf28003f5fdf3260ed56231b0df279cae8bfb03940d529416126961a6bece0fd2acc553b4d12bbc68043795)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c427 : PLift (cert 427 11 6 5
    [(7, 0x7c1a47e87bc0aff00c9fda04b6591908f8348fd0f7815fe0193fb4096cb23211f0691fa1ef02bfc0327f6812d9646423e0d23f43a0,
      0xf8348fd0f7815fe0193fb4096cb2321),
    (54, 0x1c34d89a1a5762c1ce277568be2984b094d53e43363ca164555aa33f64870ad1c3cb6e67eba80c4b05c09031242f1e3ddf3bdcd7f27,
      0x333d8f943fa593d2424898d7565addf499dae2971e635dbaab1041dff2ff89cc43ada4df7dcce267760781b08623a86d6a14fd565a)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c429 : PLift (cert 429 10 8 7
    [(33, 0xf0d0f1fc364aee088b83d14adc5e660ebe8415d740f8432064ded76a7f61d0c7065c82e2d46981dde39ac1aa58a5874faf89bb0e01d,
      0x21f3b2b051edbaf4c751b77cb551d770008aef3bdfd73f5519064707ae72de509a1cf95855a136cbc89abb075d963cb2f49737cb477),
    (6, 0x4b367b80f2d52dfe5e5bf00918477203bf731557526e29ebc3a78a7329c56ecc5a00dcc1c1530c9c78a92dffcc0b899094770de600f,
      0xa2cdb5aae48ab33c6656e2c4f82ea28cd073b2a7d367d3dd871e69afedc2dd09219fa5c8292e807162fa6608295b9a76e0e235f8ae),
    (104, 0x54106e0155418adb609df1b91b42c3e221dfe8cf9b7fdc1c0725601e43e86484ab0a98e49ccf7eb864ce12cc950c6bda72623f8773c,
      0x3d3177e9f0949971aea63964ce3d946d2d3eeccfac4996871fc89a74757ef51594c24739858705e2c7da2a9b50c6d6f1c1c1631fb55)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c431 : PLift (cert 431 5 3 1
    [(1, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c433 : PLift (cert 433 11 5 3
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0c,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c435 : PLift (cert 435 12 9 5
    [(15, 0x5b4dd3c4b196461a1f0ab6e81918ef557b4034fefc91679a8d764fffe10471d9f49a345ef7275b2a2b3827ceace80f4971ba60418a797,
      0xb690ce8ee2ce4835f8a9e5f3239cc87367d0e115ded85dfde0042ec540cb21d5333bbd5b1b47b94492e8dcbab9497baff5f88ab38cf),
    (72, 0x381ae984619b8c4e679e736be80c141a984c80538400902b1f45129ce5adb09322bbc0e1e54c30e0c4e04d9c31485c063ee0575b6853d,
      0x1203e3a6c68ecc477761694891b8697f778aab878abd9bc08b69c704b0f5c2a4bd7b54f8c798af0e744508adfc34aaa1ce04a658f8953),
    (58, 0x441a58b89f566a8420b3146b0ece1b01d440df942d0eae49fca7749b1be4e5b6c993621bf1c1d3ffe84dd6a00fe7099b6f413ec61bf64,
      0x1d438e74d6b5492289f84aa9de4bd93cfc8869515d56015eeba7eff0808f50af6f9b4b973107b1ce371e88091154a93f786cc62acaad5)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c437 : PLift (cert 437 6 2 1
    [(19, 0x1fa1df9756a9d0689aa260babcc2356b21f9a3fad3c359b3d7433c988e63e7b7151ba006af58b6b2347665556374f2b461c11f244bee2c,
      0x9335b0d1a9c3f4accca5d679033c3c3a589b892f386b4ebd32e0fb3d3f836b8ff5591a4efc8ecb1e47800439c7b99cfdba6ead68f1acf),
    (4, 0x1b7972674e43525b7a5e3ab37f398f994e01ef126c218d21dc06c851996e2ac74040e9077d6373ea671e79500a640e0ddb5f7e00e4377d,
      0xd806d02eb55454caec74921cc050e80628b8a13a6b7461da766412e8afc56233d0a1d20dec5050957bdb84620241cd6e1aa9324166703)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c439 : PLift (cert 439 8 3 2
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff82,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c441 : PLift (cert 441 11 8 1
    [(63, 0x20a304bc3ccaa41d3cc887a2c7a36dd97583e4074980e9faa84d1faf40be0e9aa776b8c1e31243e2d1cb1d23c5d15cf80aef1044670755,
      0x105e1800a4711dce13922030bfccc6aa54790e348e5879bd611672be625d9c2c2708bfe1b15b0317472abf6fe072c666ebb221d397a3),
    (84, 0x3caeed27b0b85643b859da8a72ca1a25c0309540bdb83bda2acc07f2c444331d75d379a8caf23e2979bad1cfd5f1a4bf87944bc87fd823,
      0x1056e91db65640d1241a15982521979ce20528a9fa730c55b39dcd50ea2fe117c3845f2844da6ddbbbddaacb0dda2c7a233a113a1225b4)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c443 : PLift (cert 443 10 6 1
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1f,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c445 : PLift (cert 445 7 6 4
    [(5, 0x17115f914e22bf229c457e45388afc8a7115f914e22bf229c457e45388afc8a7115f914e22bf229c457e45388afc8a7115f914e22bf229bd,
      0xb88afc8b),
    (84, 0x571e1ab58eb7e216a26c5ae971b9c7ad7cbb3d907b6e5ef0d83f67198aaf8b0a7a696eb61785cc54aabbdb94509b1ae8d413a16c6853b08,
      0x2711fb4adf1ac4cecf5ef70003c25c01c4f63c152dedb21ecfe5acffc1e3071bf24a4ce878276c87499006c903bbd186471802ecc03eb01)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c447 : PLift (cert 447 9 6 1
    [(3, 0x36eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76edd7b,
      0x6d),
    (146, 0x3821e505c1c8b7d65513b6028820423771f1ae884b22cbe75e4d7bdc20f526ff56caacdcf1d97228b57af3b34c26741b35be41513bc46e80,
      0xccbd362f158d95e144f8baf5d271ef62969dd99b1d8497c88b371304610ba841a5aac07500ff348b1f34f0cc3d2c7ad191b1bf805ffd73f)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c449 : PLift (cert 449 11 6 4
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc18,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c451 : PLift (cert 451 16 10 1
    [(11, 0x22c55e0db40b97a0ee6db3d0f6b9497ebcb1e6a3f961fae638e1bae0383e253e09113949edbd536b8e9070d8d4eca0ca3d4da9bffea0c048b,
      0x458abc5ee2ab342dd6d55bd0df70e84c1a9c2d81ab550f145d69a0896df52307039c27468eb0d),
    (30, 0x155469f3eb331c4b380fa6b201ccf5086275e64a3ed39ab15bb4b230e3d9625fb8cf2006a32e3a9827ca3165e846f24ac0d9f12b2c8275afe,
      0x417670bd4981f2020398da0548f67362e07098f6f1f62027c76a1365a824fad8f714c4a7e083aca7a85091a164b1588302c77c8d727473c9)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c453 : PLift (cert 453 15 6 4
    [(3, 0x1952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a31dd,
      0xcb),
    (148, 0x1b468a3f9d8a06d2a4ef03f8ef84b74d4a3c9433fb16d5769bdd3e43a2ad662598aa9eb6abe7402b3ccba9532c7e1a3841bc08972507b2d3ef,
      0x3ad6141eeae566455db485b07b3bbdb15eef3ddce22b64fee8634b3fe7432a98caaa0e4a4cb5be7ae64761b00bf5021ec0d67ebf1c131c193)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c455 : PLift (cert 455 11 6 2
    [(35, 0x62c077ed7c399c656c4b9b07efca7308d8627c678e30af8c1e88db652c5816d75a8174627c238ea6843db83c13b6435e55420f03ad81c94914,
      0x2614ebcac64d20f65b27da4995610ece7dbba709691bb05bac518c188eafa24ea8dccc2d6580f271a75c913c24432ddebdc8394478a2212259),
    (30, 0x5e8a4f477374a6370f07d32e96669b4619d8f07494ae7f30ab2fc87bf82f57cae52e937569f6459a36102da85fc6f7d2e59171481991c31cab,
      0x2bdcfcdcb78142bd8ac73541ffd801019233c3a40809a9aeed4d045341fa0a091b9598dbf211d1185a312c4457a2437f877af6a2f4068ebc14),
    (26, 0x5d122a2e475951f81b14f9d0119122a75f512bba1dbbce800202384a70867a2e7abe750726c14538bcf5c0046a26fcaa98b64845bc54e7668c,
      0x3bb28e55b731341e68748984b5d26ac1f0947378f44ad771b1082e93449971b7477888782d7f64078c5f17fee0defaa5b0f4a0e2ec28c09b79)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c457 : PLift (cert 457 11 8 3
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7c,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c459 : PLift (cert 459 12 5 2
    [(27, 0x5619d0bf213b5ceffcce5dd53424a9272f47889e019c200d839860d477721daa96c19261ed21281297d56d80cf5a94fcc5eb33a4924f16e0cad,
      0x1e58e913fa807437ad7053e0e1ff563bb9f7490198cff15ff30a7729223710ef5acd6916e9d4970a9ea8f0c89799d8c7bc9b5cf842957398959),
    (126, 0x490c6fd384479f82b270f5d7da35df13db5cab2b043d15ca7e6d2e97ffb843b9038cb7759a0f6e2e17d3dc145735ae2e300ad9a5c9bcd5c9665,
      0xb5d6f215987ae7befc601bcc5a07f50c136a212cda31c461a85faa61ff4e6517f75e323414ecfab3b2adfe00c5ab58db83c5a97ba29d4bbb91)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c461 : PLift (cert 461 7 6 1
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c463 : PLift (cert 463 11 8 7
    [(1, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc40,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c465 : PLift (cert 465 8 3 2
    [(15, 0x19cf194ef2f9a8400c238e29aa6699e19e34d4a8edc936d79da974f61fcc24dc58f9ad7ab0120ce80593a704320d6296475f3371eeb779da70ca1,
      0x3391dc66e671e03b5a676f3ad644e206ac5617b16608fd102921ed6de7ddf04b881bf14b5cec24476ab2a33e51814b134a8a92aebcc710662e7),
    (78, 0x69c9295f633b4aed2a0e2cb501a42887cfa6434b23672915d073f5d2b45e5aaa49a573083c907d36bda7d648ca8b5700270428ff16ec35101c5d,
      0x14940c9a6496e2b101a0fce75d1c9dbd5e979f33b4f25b8a117f27b636b9955d28272bfcf6783222a07a282cba03243585b481dc6e711e7bf7f9),
    (62, 0x34311ff9518f78f254c356ff912873b31bf76d3fdc6ea401862959a90a42292e0edd6482d2fe1bcfabfee1977df512c90b0f17afabb520687032,
      0x11a811293a83c84a2ffe82a71c696a7e76292ec2751bb479c57b7efb4fef0f4026b786c240e4fbdb4e7b8e14df7214c22b9deae6b7351fcf0179)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c467 : PLift (cert 467 11 6 1
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1f,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c469 : PLift (cert 469 9 5 2
    [(7, 0x1b859a85e60eefd0debc000e15abe2a2370b350bcc1ddfa1bd78001c2b57c5446e166a17983bbf437af0003856af8a88dc2cd42f30777e86f5e1a,
      0xdc2cd42f30777e86f5e00070ad5f151),
    (60, 0x71c0c8b68c617d14e2b7e099447cb0a9999d9b36c92e8be65feee6187ca922d14401aae7146602fd99f4baf7360fa388b82ecde7a79c236521692,
      0x23f32c18420ca0b369d68811926c6b1c06f369badb1370b0adedbd82827c04f32d0751092fb124ccb7da960b3787e204bdbc55df83e4d48b5af07)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c471 : PLift (cert 471 6 3 2
    [(3, 0x2bd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7b9,
      0x57),
    (154, 0x3aa693daf0b22b25de41cf98e679a5f1e0dca72510146bbe247b6e7a150e0ee26d1563daa45acc9fb64fbebbae6eaa65f64739a51398ae9c896760,
      0x5a973ba66c5c3470fad4b1ccf2665f262975ca042ab657afccb01e3832ae7ed9c46dcc5f5aa921182b499ae016a3b53d9588d9e8bafefcf3c5efd)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c473 : PLift (cert 473 8 6 3
    [(11, 0x12c6a7c4691d02361dda60b184d1c87b7f94f421b60d7782bb1abe0033699267767586b60225cc379be3d26d0a61930f7f79dd23ac359e90abc78e1,
      0x96a3027eae77f30c97cec9d474230a7ce5e8fabd3b6cadb),
    (32, 0xc2a13f2085b64b68318ecbb7752cb708ebb10ae6a059e7ad38431fc858ddd71c69547ff8523ca10e9a7ecf82f6bc3c556109d086a56adc1374e608,
      0x64bfa7bbace3c7c9ac3ceced174f5678d503bca486e22deb53940491a2e5b2b615f7bfa61f4879c43c2933077884c35ba756b911a83c8ca704a789)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c475 : PLift (cert 475 9 8 4
    [(25, 0x5733874b49c33ae7f28e58a8f204a9a280ff19adf0cf15f57b6f9e654741f0b2efd1c39dc0d8fd98aa335c277d534c8e715f4f272528ffb52a52941,
      0x2e9127a119526aa58dc76ca2e4070cf95f86656bb57db7d86d0a8510d090cab5c800b5778748135adcca98cfc83e5ba52f540a2455f5f5462831157),
    (70, 0x6c2452ce88bb984ea1a6eed0e426792b3b2298518b504bfed31838ab4553207a182ecf00f334435abd4651458402b39905202e34bf79031ddc6cecd,
      0x25d60b0290d6914173392c943590d76e585e831c81c2a38a5693131e5144f78a4b78e381b4186323f305fe1d677f203b2ee1176fc88d056224cbd5c)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c477 : PLift (cert 477 16 15 7
    [(9, 0x8a2141b62f5247512ace846fc39380bfaba10d7d9d17579890f509d8203414026584cab7182d1a81b0a7c6752c7dab016c33d484a81f572fd945e75,
      0x33dd1efb2896b),
    (150, 0x1f79e1e590d6ff7f2d662b12cef952f688a61e35a1c30d3d42ad1af482addd40693e23631086975a72dda35cbeca0f3f7891eaaf150abd8ebbc4f02c,
      0x2420062419e3ecdc05c7fb650ba7c6cc17f85a5a4c9fc6fa456d2393f5fa0e43b78849c6a12d9b108ef39ac9202b032bbea31e7974cca9c7650ccad)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c479 : PLift (cert 479 9 7 4
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff38,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c481 : PLift (cert 481 10 9 1
    [(13, 0x4b21c89aa16f3496f1edaf70d64bea5dd7b579aadf35d6825cfb4ad7f59d7c00a5ae1b63553f44e13444fb8aef43dea6ad4ad693ba1fd4152556a64e,
      0x6e861ac7ee61d8aaa55512ab2c44714c2d8d19eae72d8b),
    (24, 0x1b321410b5311fb48b526d3f7c4e980c039e4f7fede1380754b83f7ec35df1a0ef7e39d72a1060c7625347c30337b0d4318a61eda11639280790f19da,
      0xaa6cf17a3c1619ae54edf442229c061f652fac6551171a2767cc64d4c25148da59fa05f19b1c397249b36df07d50feb222b4a7603dd615b363f1c257)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c483 : PLift (cert 483 9 6 4
    [(21, 0x3171a303ff45db0a29c5b1ef072e5eec0e40e18bc6efd90bfaa9fb9467ffcfe5a5e51fb98f58e861789bfef47d62d574cfd5e87c85a6469b10dffa60f,
      0xeb78fe7243a6eb91e595d4bbd2191cccaea6d7e5bde3940a7131623fabd28dbd9d8492df48e731fda8366f7bb9cc80f6b7e24dce9aa994bf08412188),
    (48, 0x3f72435bb8c9f8e36d50e99838eeec1409b56ee2ed7e3149d397a5c75a1f7c5a1fb701e3f0a9b7ac31327e68e81652626eba4d94fdc706e72e9647bbe,
      0x57a0a73d58148e95270ed16bacc08a5e395adb42955e1f85bf105cf8501a37ae6f2370cf412c9aa9ba4cb3bbb8c07328fbb1bbc108177dfe29de11dd),
    (92, 0xf4da301672990618921dd121ebaa9ce202abb6698e8e44baf95fa9c464a76d445d15987710e3172aa1d24118b3127f67c3f50eb6dba90369a999216b,
      0x6df938fcacb50779b274fa1bf66c6149d1c942a9066a71fd8937f4dd4d8a6dc0f88466fb75745f52abb8bde2039ad7ca64041eb31229be4c29eafc52)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c485 : PLift (cert 485 17 16 6
    [(5, 0x81ad5187035aa30e06b5461c0d6a8c381ad5187035aa30e06b5461c0d6a8c381ad5187035aa30e06b5461c0d6a8c381ad5187035aa30e06b5461ccc01,
      0x40d6a8c3),
    (92, 0x1e1110c515c3b564cd8aa62bef82a6c2db8bca5852634ef121dc40a58c97c3361d7e0e11a38f799f59a07b8a4f97ecd392cfc18e70d9100cd62a9fe3cf,
      0x8b61e2578f9f43aac82c2266809d8aea2e75efc304d19460c1be2a4d9faf38d9d2d96813dac94e059a430ae5489d26a26f0519d5e9d729c0faf6b2b64)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c487 : PLift (cert 487 9 4 2
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff06,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c489 : PLift (cert 489 9 6 5
    [(3, 0xcf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c23,
      0x67),
    (160, 0x69c6de318f62fe34b2239f239cc44dcb7125d452e9b67d2296797a8ee644c62f623f2d5fa8d5e43fb15d062d3a1e1773151276e86a6ee7dc0fd9eafaa0,
      0x18afe770f81411b20f60a826b0b72ec30f9f9937a3d3ab331a1cfac3135c406891490ebcde9a0069395de3e765c9d67f1ec0d3d4da55ac1d24334f8541)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c491 : PLift (cert 491 11 6 3
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1c,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c493 : PLift (cert 493 10 5 3
    [(17, 0x77b40bc4c415cf8ac77687063096f1259cdf6536e0c24d933a5660fac8c7776448bef28bcebed5e0109412fdcf04c63cda3b6dd4af05750920439dbb4d9,
      0x74fb5a74b4772eb8a6f2e9acd508f00e56835c783e68773a48ee1d19f74f5c3cad35412a0d24dc7c2f204614b71eb405bd999b62d4401f8218d908b),
    (12, 0xd543bfe8b9053e52b69c93ab2f2616001e8284123d472e379cbade8a080135b4ed5358894dfd0e6fa3055219f388cdf1a840c4825d1b597b6a15404e433,
      0xd578e7c95d6ce380d7b690c4b1058eeb9c670446786171db3f32386a4e52f6a327d70c5eefee0a0a653c6feaebb593136ad7065931879cc14b4cf490d3)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c495 : PLift (cert 495 7 5 4
    [(45, 0x4d20adc6f4efec5ad654a681ad2c2a9ea6163f1e1312d83c0ef137267869cbe414838e1628bee95e965613def46b76da1151ddc0246baadf20b8b0e6ec3b,
      0x157b5cddfc9d2e54e0801aacbf4cd158b262ca62b935b091015875513d6696accacf267477f9081b41415ddfc9ef64fa081cdde9e08bc60faaeecc59cfc4),
    (54, 0x6cfa96f51c85b1ea51650c25cbf768ce78099ccfd98ade0462e4c46c32878f52f01ae304dc1f782a7963c155db68fda091085bc2b0c947bef8e2623f34f6,
      0x34167a901ccee0f3388cebd30bb7d0bea59b4399d558c091f712ca3be9a668df8c4a58bf566200ec48ac4f7aeeb8b845e9a0ec768f203e74359858c3b4f9),
    (66, 0x6de384ddfa2b9d4f24bf32c83e1082b453a05d6ac33b5eab61d6b21825e487fa161d681ed647ac703201cb2cc27fd87e82e519fc73109239b3ba7d82986a,
      0x26539b58d4941ce1bbe8204278f0d23f7de5c647dfce1346c880acb2d223a6b93aff2ee5f8dcbb629ccf451100fb90b85968c3b5a78962b1a527aa32225)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c497 : PLift (cert 497 11 9 4
    [(7, 0xbd019184322ff71f83dc9a206dcdd62b7a032308645fee3f07b93440db9bac56f4064610c8bfdc7e0f726881b73758ade80c8c21917fb8fc1ee4d1036c22,
      0x5e80c8c21917fb8fc1ee4d1036e6eb15),
    (64, 0x1e0d52e038c8aa4d4ebd8e512dcd0b040e3d1e4a2b7ff2c82d964f01c5e16d9c84ae83487a638a4014a4dd2606f8e016f38004fc52acff67b1f51b2ab0765,
      0x24595586bb05e5d59e3a04b81ec0810e6277f04dc464d53bac6eaa217196f397951a854807b4d5f9a704ec50778f23c92e8250680335bb048668dec93db8)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c499 : PLift (cert 499 11 6 5
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc10,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c501 : PLift (cert 501 5 4 2
    [(3, 0xcf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f35,
      0x67),
    (164, 0x18b28d3471c88818c9081c67e99f0502884548e3018a3d6308b73112ca8f369db1fdfff6dd1545304e46858663517686594474df1dbc6d8430b2fdcdf290b5,
      0x40ac65e06b5673807eb409571e2c41f56d122bd2414c3ba61b812012a8f4b3f240bc2a84adfeb718646247a0977f4c676b20e3b154db782434548f6a5d895)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c503 : PLift (cert 503 3 2 1
    [(1, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c505 : PLift (cert 505 12 8 5
    [(5, 0xe1eef261c3dde4c387bbc9870f77930e1eef261c3dde4c387bbc9870f77930e1eef261c3dde4c387bbc9870f77930e1eef261c3dde4c387bbc9870f779379,
      0x70f7793),
    (96, 0x1c30a2ce9252f17d147e88d8858170222a8a0b396674028aca348141ac314bc33e421e7ae61531a5b5ca745f9f4e7ad8e8600cbdb8d49748c5dfe707104feea,
      0xad4d4df980783d4777ad4875dcb294776fb876dc01ce996c4bd2b7c3bf5f065d3885c2b07064aa45f934d83cd701d4ab432ca9f9dc22c659e4e81873005221)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c507 : PLift (cert 507 13 6 3
    [(39, 0x4a3ced4449051a278171994854eb6785facb650514f98dda756604390b4759b7c2c8600ca96c16c2f029a9f5585126a9e031a38c3f8a6de3d14c61d115db92d,
      0x1949670dfa9f3ec315dbf35c17327309b86a463cab67c1f3aae3d0ac38add29925bb140b63e8b725bf781e612188cecef719a9b3e634dd2335b939f53084753),
    (130, 0x4f6898b38169b8016edb8c44cbe9b861d64f74c2097833c4614a9bb1c8468762def5873c7bc7ba3757b886bac5f2bfd5fb1df52aef97728a9381018b3079ea2,
      0x2c96a7ca90e2f80728333391ffbca1910aa801664b354042d23a1c2e4c882431725e6ebd50ba0713eb057ef77e9d736f223f7217593acc217a2adb4e5d5cd91)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c509 : PLift (cert 509 8 7 3
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbc,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c511 : PLift (cert 511 10 8 2
    [(7, 0x343ef08e3e5b9d0055899f070a4fa941e87de11c7cb73a00ab133e0e149f5283d0fbc238f96e740156267c1c293ea507a1f78471f2dce802ac4cf838527d4bc7,
      0x687de11c7cb73a00ab133e0e149f5283),
    (66, 0x275de32a99d2bf335b2432e83be535563719ab4889ee7439ec5f6407ef6bbc9414aa9ba158e78d334754b93a107706ce7e5c937b7492b8c9b538e1b5abe4ad9b,
      0xa987b00c60c5ad809496e9c8791f20106e482b94537e85e76fa9dfacc746c98c9fc833072bce757c31c6bd586cbcc2dc0c96b7ea957d0579f9880270494b4d4)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c513 : PLift (cert 513 13 10 8
    [(27, 0xbd5337cb80bb5539ed8f24a65652d9d32885fc843200ac164891544ce461b15cebb1f89e116aac853a7b22c7e3129e35ea40272d6a5ab39b6c583734346aa248,
      0x3c85c5631107d9ecd00570af223d2c6ea34811e2bb1ef910887b31643294d3e8214efe8c33434f770d72be99833516576f079ce2b2917072cb4eb149ad687b99),
    (144, 0x598235896128a8de38e5beb7886ae3509d75403f7ff7f945a4f6b6a498ca5a8b8c251b387e3694fa141973825409495353850fb2aac410ee88aecf717e4280c1,
      0xf91f6ec3a85ccf69ac0c416408e9a256895d3a070bb381ab2e1a58772a3004c93b40e3e82cb378317cafe310b4e5719629d928df196cae039bbfa2fc9517330)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c515 : PLift (cert 515 14 7 4
    [(5, 0xdc644739b8c88e7371911ce6e32239cdc644739b8c88e7371911ce6e32239cdc644739b8c88e7371911ce6e32239cdc644739b8c88e7371911ce6e32239cda8b,
      0x1b8c88e7),
    (98, 0xf864b77fd7afd018e2fab37ce2dd62e0e4a6601702e7b127d06788697abeeea4989e2a679528b119073a98682bc0185d2a11ca8754cd1a52514dade8dc686227,
      0x12443259ecd9d5938b13e9d02c938e5ca7853930f2f382133a71f523fd3c043b0923d17964741752ba5a6efc29761aec59abb417eb8e39179ef84bd64f3e0d56)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c517 : PLift (cert 517 12 10 2
    [(11, 0x78a3f41afcb6eee69ea533b864baf66c70f2e123a7e74126187410751ca0c205f48579a5f2ace9ab22e883a2bd249aa623af62185138f7306d3ab577171ce5bbe,
      0x60fb8163e4c308b2c82e1f8d328b9c0bc8043c52c581c7a779d666cf9587f1b3aa0e2a292af617164b8ab49cece7b516a2248d0becc9ee3a25ff1d7e162f463f),
    (36, 0x1db3f1141f8619dbaf74653a95b01a8bad33866ed5d5d9212f274c5fd8c15e59602c54fd5a990a19858f02cefa0e8ca3c62ae3183583b5fa12be261594d8f289a1,
      0x2addc938e35d1e056944d6487b8874e171b83a74e55f9e44463b0c704b754c2aacc77baec68543b08c0299d3ba2ca417291df2882ccd46b100a30c03357c8264d)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c519 : PLift (cert 519 12 8 2
    [(3, 0x33e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f5fd,
      0x67),
    (170, 0x66ecb149596ba97214eeb53fd606cda1ddaab19f60c6ffe54284763d1df73c23dba1cc93be01b46fd00a245bbaa0357c3ecd366decb3897b99c062be335955097f,
      0x2cda782e2eb799eb8be440194e34a564f85a3eb0ff54f17e0b5f20d8cb1056b56d885f413e9ca12d4616fc229a2d422249fe4b75d129ff57b3c82047085232ef9c)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c521 : PLift (cert 521 9 7 2
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3e,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c523 : PLift (cert 523 13 6 2
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff01e,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c525 : PLift (cert 525 6 4 1
    [(75, 0xf0771ca595c5b5fbe67a830a1af096b5ed0fbfe5274c2ea5d85bab92eb39edcacc226292e2feea402b0b4d84ba087ca640a90af8cabf607950a4dd0a152587cd50d,
      0x44fbb4837325bf3a4f4bb69e95886e1f07850a5cce5ce56b9c23ee359c7cee384a69ea9660ebd5f88f6c288da09e39e2ae26dbb6b2a6f474657456c1b70d618bb15),
    (30, 0x89273fafeacb1a934195f5a93bd5404ae712f6a7782e14f4e6e5ab728aa0a75e96f700a2241aa8acb50958c17444960f3d618e8cf5606f9986906b5733d43b7be7c,
      0x5a0de6e9719615fbcbebfc4c859167caec1fb636c9965cead9634fc15ff1c6c24c024652f8887c5d84771bc8ed94bee06ad120323a7c9d4456d58bff9a206920b17),
    (70, 0x1d961da359c0837e09aeff7ddd7ea138a181e58887aa7e960fbe69a803a1e3ee7a537ed5b13059a6739ebf308740d9bcfaad811d79302561683eb5c41cf356645742,
      0xd218707212dbf752ae48a728c013ce4ad7ae6cd384cf3ff106b29b38c65549b3c15b9cb5fedb90617f2fc92f2f9c65868d056b3c69082c2f026bb8befdcb31eb269)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c527 : PLift (cert 527 9 7 1
    [(17, 0x1ab02ef517d1fd1b108d1a8c66b61c1d9dbb2c0e732ca580145ae33d45a0e774ed449bcc0b8f618d880521e79f5d6878f0c91829f53d07eff74002625042b7c601ed,
      0x19f1d241f26c55f59c993ad6eda48d39a2b3cf8e3bb4f599f0e7d1bca4ef39c27f297c7a34e6bca40400366baca6deb087c484a30ddaa126dd7e3293cee63b64d73),
    (14, 0x16e2d4c9a148893325b1cacc6e8f916e0262de23d71826f4f7f57ef98f7417ca056ce84ec8d3c39fa6eca9b48ddfac1f1b8070850348f5b076850473d61269be3290,
      0x112195962ba62ff8d5c4f84cbcc74980e7f98c8f1dd12ea8e2439ff0a5806bd2662837b60bef5a6147fd434c3239310b803272c270e5ed042156a62602d64eaa4ff)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c529 : PLift (cert 529 7 4 1
    [(23, 0xae52578d9043515837d3bb13373eabf0b9ed8942e978c26c3f504d4aa5161ca169da81de232ede65c966a2fa9ea4db111a4ec2f26ad7210af17a9a759af1c7bad7b7,
      0x6e07a55e8378b757162237d098282d6483c932d78a04627aeae5e3bc431f98117501668b0391f5a1a15c594667bc5def2479cb5395a232d42c44af871609f2feb3b5)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c531 : PLift (cert 531 10 5 4
    [(9, 0x41d603e79df1a3a517908debe41b948826d95f51a06fe14e8e64e373b74e312afad3141d0a2447df7bc28b596306f287d95643ff5fe9efbf41ea4cb35dc9a1ee038d6,
      0x83ac07cf3be3474a2f211bd7c83729104db2bea340dfc29d1cc9c6e76e9c6255f5a6283a14488fbef78516b2c60de50fb2ac87febfd3df7e83d49966bb9343dd),
    (168, 0xe899db155efc64031258bd11e5cfdff04365b66f2151b8b0cc7b7290b96816840bfc5ccf8bcd779aab3a49333dda2a19aa821d8ccd5424425dd7627aad5899b9edfd,
      0x6fbddc44b7884493defeaa61926277bd6c09a6ec35e752e81085c833a3bc415560bbf3a2298d1bc39c343c254306e67f1746d3960502eddd424bbdaed06598ec5359)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c533 : PLift (cert 533 4 3 2
    [(13, 0xc975b791724b1ceee0daddf1666467c411e661bc434d2cd2f0371ba1cc7b9c45430c9e2c91837786638523854b2a1482605ff84e6537aab9b4f3c727537c325033a6b,
      0xb58a7abff484c706e1add41c81a57213d163f1f6f8959b1e85ab77b4320058b3),
    (28, 0x13c42608ebe913507db8d7ac6af58aea6848378c2d28125ec27afcb53ba3df3150e054cb82a51ce043f8c28f9ac42aa88ae56639f711c8fb186969f8b808a681a8c8e8,
      0x983cfe69404b70dcb3722811d418d4bef70ce11bf2f69816ab42386eda84226fb92c2b893e96e28dd9e4fa667a4cf029647e24c5a5f9e85dc19dbd0c5a7eb234bfcbd)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c535 : PLift (cert 535 8 6 2
    [(5, 0x526f49bd24de937a49bd26f4937a4de926f49bd24de937a49bd26f4937a4de926f49bd24de937a49bd26f4937a4de926f49bd24de937a49bd26f4937a4de926f49bdab,
      0xa4de937b),
    (102, 0x611a92d0e97aaf09ee462ce43f37f6c89065fa41eb7cc6fb441ac216704b38ea45adee09a4768a04a514a571ff4350d25f99772cc60888dc8f04bec247e642357d6748,
      0x1b32acf5123e6d4af82a2a72a8e683719eb0b719d5fd40bafd4cbbb33892cce7539b63b2b11c833c7b75579c79beb9d455c7d19375ac0de7d19f7fbf8dacd9a6d08e45)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c537 : PLift (cert 537 10 2 1
    [(3, 0x1c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c99325dd,
      0xe5),
    (176, 0x16fa7d52fdf455700a5018477101440398d67c2d1237ca5864373c306f45f3057aaa0a7f4310d537d4d5d2b0d8480ec1c91044ebeaaf213ceb864ee0d40af894cec5d22,
      0xd17826a54c8057225b3c2afb94e2e9d7bba08c9c841e7ecfbc2b9151139875503951f9e33b55d126c1d4d97964ee1ad2886ce52ccc02e41c21874acdc77c37356ab11f)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c539 : PLift (cert 539 10 5 4
    [(49, 0x37f78988e273ba4a722d3b0698e60bd64b7eacad04251198dc3c3252a62df07d123b61b26c2bf09ff66bd91ecdf1ce6f74d4f31e89bd1bac704247b7d06066012efa7c9,
      0x1d6a8ef321198b1e801deaf10c16e21a43644a043bf96041e1f8cdb1d6c8bf841c9f6f4b76975fe2da28efeb8fdfc56676d90146e3aad2fb8112b399dcb8769d03831dd),
    (28, 0x63950d5a6f67273d3b3ea71e7e54a57d2d246432ed60bd6503fb2900a42f7cf8222476f589f099b35f2661b93f886d5d5538e207ee33a6677c52a8d32230e2f7a63e767,
      0x2aeeb50d465262e12e405ed56e28262ad7a0e3d9f8c8009024dd6032604058678d78ba64fe8874939053f819bc018311272b54d4bb9c9274634cb17e0dc5a95e21440b8)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c541 : PLift (cert 541 13 10 4
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1f8,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c543 : PLift (cert 543 11 7 5
    [(3, 0x4204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081452,
      0x85),
    (178, 0x5bcf7fec5a629ebf87c8929ccb12347a8164369c1b2f9d38a254c82cf596c96e6d67661e6ae98cb1e34b262d90b787a33799bcc97ace7c6a72948d4f7534abc562250a9,
      0x3aaec6cde5111dfb43fe4b759099d812eb46fd36a401814e1d341fd37f47e798e6a16ad399931bc4a2d0b6f7b384d2a1cf2a71984f4b79765959d711349b420097a763)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c545 : PLift (cert 545 13 8 6
    [(5, 0xba08ca6f741194dee82329bdd046537ba08ca6f741194dee82329bdd046537ba08ca6f741194dee82329bdd046537ba08ca6f741194dee82329bdd046537ba08ca6f7ffb,
      0x5d046537),
    (104, 0x1ab33b804a164e74af602e13ed46daaf47c7ede6d9e38fe6c0dd863751ff328effb19eb313390a2444174a48175bcee10da6edb5877945b5e4b3c7b25efcd20749f0ca625,
      0x4029a075cc8039a92eddb1bbeee6f0ce1d12c3c5c839178c9a506c808ec7196778f74b503542ebf40ed94287498ecf84aeb4dd85cfb44e5803866a30e7dc0873a8855308)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c547 : PLift (cert 547 13 7 4
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff038,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c549 : PLift (cert 549 16 4 3
    [(9, 0x17097412edaf1de0111f18f7fa4386a9d02b382545af90fbd28b47284ca535012f5b7b89076ef860feca590e8af4ce2d9af0cf1da0b59f9a7cc76b98a4f448a88e12e89d9e,
      0xb84ba0976d78ef0088f8c7bfd21c354e8159c12a2d7c87de945a39426529a8097adbdc483b77c307f652c87457a6716cd78678ed05acfcd3e63b5cc527a24545),
    (174, 0x16abf36437baa97451a95b4cc878b1816beab790a95204c77f012ddb2cefff863c5c36dd733913a5c964414fa4494d0eaeee453eb2401884681b5dbdbcb92473d5cbfd029c,
      0x8bacc64572415eae1f9cab68fa3909edae006cc3bb3353d3e9c848291a8d4ce718fdd7d304336068f3b33f21eca8935430af3ff597787188c6a86cec38c5cb77d7559dab9)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c551 : PLift (cert 551 9 4 1
    [(19, 0x2243a1d425b4f4ac5c4c700bce9c529d46fa94a19d5efdb2e9b1e42b581bb2c4f218f830de7db482f15353435521176dcfbc3650b98efe0e30280851214ddf45e48246015b,
      0x1e8886e70d6d8ef26efff64fb16a95681f7613dd5cb4c28d4ed9c5388ed48391ac21c5b1604252f5bc471ba2c09fb5cdad3572668477c13a3ac4b8cc7599e0f895ae8762cc),
    (10, 0x6fcd6162e7dd4ad583a5ae3bac65a9677b065f8b51dd4845526506d3e481bdbf51a5557d84bab2c95e5d5484623edbb9f7e3a74ae1b34182c00bea9cdab3fca9115b073f95,
      0x1f9f0c1d790554213f55c29da253a5f630e66dc56ab8faea3b87dc16f2a1c590ea98d1ee37db52e730129cf0aed08ac726115bb21f45aa22b5d8221060a27aef67c61b1f20)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c553 : PLift (cert 553 11 4 3
    [(7, 0x887f50c21f0db7b6505bd0361f184dcf10fea1843e1b6f6ca0b7a06c3e309b9e21fd43087c36ded9416f40d87c61373c43fa8610f86dbdb282de81b0f8c26e7887f50c23d7,
      0x443fa8610f86dbdb282de81b0f8c26e7),
    (72, 0x1d67adc1f9c0aafa780136793f16591c370db4a0bdf6b7aa5be8f294bd23424b199044801e12d68fb69a6301251d1f7c354bc990293c5e6adaf8b4778081cec452d86612d09,
      0x8f8d8eca53cd1a4a4203f99a8a6c5df80ff4e1f0285d4727c2e54bf9b8c3c38561ca073f26dab71c1c52ec97531f352db88b2de7b5c431d44f519fafcfbbfb5907940d579a)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c555 : PLift (cert 555 10 9 4
    [(15, 0x700a3272a1745da5f4f98d6627e3d839351b4c1e283251b0a220d81f925d881ca9a03ef46cc169666088081c44c2ffcdb84f9144723f0a5b9eea63b31fc7230539669851a41,
      0x2da1b1fdf5e759245c4903573c5985d31aac7e6bb9a3f2c4ffd8e7dc4b2474793b5f1b216eeaf2fb15747a94aa57c816fa7e69562bfc0d3b2dd2d2e08ddc1effa731d438734),
    (96, 0x4051b0584014bbdc8ea4c74a4d789f242daf77b6117167fe421b3d75353f5b8b9b6966ec0205a307f433b1939a498d8b44d1e73f1cb42e150395aaf8c7b9ac98de10720ff17,
      0x36aff9104e96dd23e90d816f0e42dcd748d6a471f43d20d95a801c04a37d25de760e1a1014f86d5d225682514e84fcca7d4260eb59447c9dc08e3f899a57ec4befcc7c1cd3),
    (74, 0x612748962f092c9da594b6d3b9b8452ef8bc68c4ec1b986bd1c274ec223aaffb6bd9ac2af08c52e5de4c148625feec1e14cc720afd0fe368368503c881be58954dd5e6307e8,
      0x33ef351f5ca8eed5aee30c0ad26f0ec12f64495fbf6138f45f2292660340b78c04aa9609aea38412de9d1c2bba970a45a68c74b97cacb153edd5515f0486800087796290c69)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c557 : PLift (cert 557 7 6 5
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd0,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c559 : PLift (cert 559 9 7 2
    [(13, 0x419b04c68a9a6b9a23c8543421eba9882fcae85adb242e09111cdb7578018334551846e57068204e83d52c3d553b9f419ce3e32d4b005a9e68f23276673a20ba4b50f4514e3,
      0x8b8cc9c19ad9471ba5599ac009614b217c46d6c1c58b09d00ef6bd08fdfcaea73b12669b72a62dcb894aa7d8a1d6fc2634cf1de8573858b8a1d2fcfdeb),
    (30, 0x46abe6c85ac7e3d141cc414b21168035404b4b13f285ac09d754097b2998180939bbd48fd5c7746c88184caa4d68b59072bca2572a5f52a63cc277be00cf67b71493aa04a4dc,
      0x2e344ef2fbbccbd49f7b54eea092a8bb45ec384b2f2881c14b11da51b405e868f4a44171d9af431cc76a30c299dfc3313cce22750a1dbde1966a65959869bf8afd6ba55fc89d)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c561 : PLift (cert 561 11 7 4
    [(33, 0x11e04ae84735c1ba87fafce25480a17104e59f31048a00f9f7a293e1163c62933acee51957141d0dbf835ab57d528c86ea6533529331b4e60d4391594fc6f2f431f79ebe8de39,
      0x482c34127e0dfbec8a738e200cc330ae2abb31490f5556468fdc5af486894b0c47a6cc8035fa752c051b7dc615053e0e28e9e36640be634b7d5abd522c9b2cc2053320ae3913),
    (18, 0x13314123dbbfa9982125b402cc116650810852fbd7ecac618f9fb8d9ed6ace0fc18b0762050984a12e0d506895c4c6a7ceb11c21079f0c20095e13878868dd55304dc295bb74a,
      0x8876fab4188d788f1c62a4eb09c314e6e3c5b9108aee26c06b0d8d2bdb63e71a35161d881c483e11fd00a7b1047edadd72ac5199b4edf60bf2291e539fe01db980aa5393dedf),
    (136, 0x91058548df10667e1052e9b6241f8b82884194659c7e43b09bcff0723478c8fa00bb939a636265e7f744f688f700a50af405b283a44374f000f13f3ac4dae226d3e5b864ca19,
      0x61d608ef36198b5963dc1c38562008ea7df8beeb7777a33809496a410d5ff505e5736ad77ba8e7cbabef76cdcf8abe479e5700c9fe8ec8e2053c34a3702e8d5e5a41aa1feb2c)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c563 : PLift (cert 563 14 7 3
    [(1, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03c,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c565 : PLift (cert 565 11 6 1
    [(5, 0x13a1889e2743113c4e8622789d0c44f13a1889e2743113c4e8622789d0c44f13a1889e2743113c4e8622789d0c44f13a1889e2743113c4e8622789d0c44f13a1889e274311388,
      0x9d0c44f),
    (108, 0x83083fa932f75cc3483801e28e496323134f0ab0e8f29aa67b5a1404e5781292e062c7bcb2f1277e7dcb496fcc1a2f8c0b3c799525f7dd8decc9a4db5d86bac8c6519bb018f6,
      0x49cf3ac5f574c4dad18791de461898af5c2ddd2798864e428c750b3b37cdae2675ae484606ec10c7a94f1aa9d645ac7354ff53621843e4cc6d460e1effa7a8ecc1d95f43702f)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c567 : PLift (cert 567 11 9 6
    [(81, 0x303182cae94f896687aab401b6d566510aefdc59300492bb1e4b1750164e29932dd36c3cf0aaac3c5d7eb76f17c302fd08464aceed9d9b2b383009b2edcac383aa16038dff7b92,
      0x14b43594b3082a77da71f70b89a2772f87096e9f2682f532dc60dfc1cf371e0785e1299310b53c0c1c937c3f4af27ee6a66886d388b6d5d1a0ce3ec82151f49ed18f6ff254db47),
    (108, 0x26ea1224ae7a14f5b7e9cb0996f5abf210eb071e5a6d29ccc7057a1936cbbb31fc74aed58e077d074a48ba54e4edc40872568e19eb6845293c0da7b129d562de26d72fe30c60cc,
      0x1a42d3d0a2c19820b5698e4e11ff3cefd0fa95b3d8cdc8a574adb5f6c39a9a7a8ad1e70beea7b41a87252143db7a7b1376c73c9348ecb45aecf8d8282437064126cea52226ba3d)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c569 : PLift (cert 569 12 10 1
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ff,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c571 : PLift (cert 571 10 5 2
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0e,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c573 : PLift (cert 573 10 6 4
    [(3, 0x7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd756,
      0x3d),
    (188, 0x9267aeaf82f9865e32bb3e5451155f99b698bba1e9bb48e5b0d32e4385f1f659d57ba0e2796027ff2c640ae6b26d3ba4414cf67c7b457dc234555ebf1db7790323f5278130eab60,
      0x5d701f9dd3ab5298b6edf021686d662afa7d3912c4e2d2ef8f3dffa5544600a50fbe4315f1977c2d89f33a933c7d1b57c43b6a63bab72e9326cdd2570059f77d164f9df1b711bb1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c575 : PLift (cert 575 6 5 3
    [(25, 0x4880865c27fb8557c06ed6e171f6ab0b358d17303a0805489a283584ada56d9c67138d81cc01206d4f66ce9364c655d016bd59f387ded7344da516eeb4a574c3d48ad47d0c11b546,
      0x214b7da270883798b0d4532f020e494bf69f6daafff1e05625e8bdf3cfc8181e4335d088925099e29c4a9bfad892d1803bc422525d05a57bc86436a881353ef5c87f9e9dccaf69ab),
    (90, 0x2f135fed0a47f5ec8b5b881b12f6964093aacafcf0efda97c65cdad2b2fc3f99c32a98800704026cede08df3cf00608d1da0b54fbe81542c43cc40e854a91ec5647950176161f997,
      0x19d06dd1e5d12b175ac34f50331fcc0afe6b6dac1327b72941d551c895702982dbaa35f681c0c0dd2edabb961158c93e3bac0f20d6abf0bb149110a79b61d731ced1f73976664b0b)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c577 : PLift (cert 577 8 3 2
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff82,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c579 : PLift (cert 579 12 9 7
    [(3, 0x5020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810910,
      0xa1),
    (190, 0xd52a4cc19c674796c92c977021e9a61c5d282cd2910c01a9ec48e02cc11c8fa84f58e32fc268246b873bd2b186800d11307fbe97b7288441544fa9b5b8cd04c2a3ed825633fd6165,
      0x4dd98653c1aff4a7edd8e44fffe015752b2d1f17921e486d654d4bde306147d691a7e4454ba6006632af1c70daa998e8d0b263247dd4b1f4ed00a59c287558bf9cc9e8a8c294f55e)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c581 : PLift (cert 581 13 7 6
    [(7, 0x1e9426d0f2a014949a2aaa7260841ef45d284da1e5402929345554e4c1083de8ba509b43ca80525268aaa9c982107bd174a136879500a4a4d15553930420f7a2e9426d0f2a01495771,
      0xf4a136879500a4a4d15553930420f7a3),
    (76, 0x1f99d01a39a7e63df3c340a41069626ac3b39e69d840f0574cd417ecfc84ac37f4d65174817e40ea6f2b5c3982083ac85c589de21fa3c94aa471dc25248e07e44df80c4b1e7ab0a2ab,
      0x83c0cfe98bc6758e2e85e22e3190c565d6d35db9be11b43957f915b40fe548047f933a358b058b30503e0695a492648d6a171995d325eaa0ed0426ffd510e40fd850016d9f9b4f41d)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c583 : PLift (cert 583 8 6 2
    [(11, 0x7e336c392a5f1f9be8ae64870ca9a444cf5bd827f26f77636544b7d88762ee85b68ea856f150acb8303274866b7f735974cb1ba208f73e0cd9cf3b4bf0b719a6b5a26e6cfc3815998f,
      0x663cbed8d1cf2d5962719ec41ea3012745a2f7b16e5e55a8becfec3b75c5699c37b1617436dddfe93),
    (42, 0x6eae46a24e5e4714b4230090e6e76e71a51bf2acdfb41ca359e951693733cf2ccf0f3983efa9fab8a8054b519af20e7fb5dd2056c656d7f4617588b4bffed49841ebbb4136139fe117,
      0x1cebb6521a92efbd73a2374b7e62ffc3371027533c2dc2d0d6c2bc66283c38cab5dcc5df943e9b5ee126859dee20cb1d1f63bf2541bc8ba0d575aaed100a499d9b43f0172430c3d3ad)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c585 : PLift (cert 585 8 3 2
    [(45, 0x62e749d88d9671d501844a682798ce0f92521a73d01b4f0f0bf926b5a47fcc57ff133faf880f6126e81396262391a577478f6ccc3619b9b3db6a09a824df729f0a47ffc294a742c348,
      0x31be746262abac360b657965dfc84b0ff13a0bb5bf52daa1b78fe10c978d0ce31c78e7dc8cc6a08c3f607036bc25e05b8557f77ea445c5fd441f1137f9fbb24a53cd2457fe7a2e926d),
    (72, 0x369963c998f46f71e6ba15745769f7cb6e7c3255488c6abb4c3b3f1e5261d1b8cdd540c498bbd68da825e0d28039580b9afd067079bb772cbca8bcd102a5f58b78f7428d6adfa19f94,
      0x16d54d55d42b374adc4165f8b658bcefb775bf83057432bd50552276904b7061e772e6684d37c5ead133d911b33812277ed28c428dbd33ab3653415c894dfd5dc9d4b9a0bb61415965),
    (78, 0x399fc70cfb9ce13b20eae8a6988e0b25d53b5f87c884670c62e7129039d59f8b421e980d9814232fb7843c73ae24c100288251f6c05d9a14ffee1da28f4c56b8f2fc5052bd8a1772d4,
      0x456b685937cc1a1b04f7fae6954dcf7f6c2111f4d9db3396cf3da7409819ebe0e75d12cf7613ebf024337e3c7295974d5a05e51490778f7e44c00f023531f63393bc745ca051b1f95)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c587 : PLift (cert 587 11 6 1
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1f,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c589 : PLift (cert 589 10 4 3
    [(19, 0x1e1984604bbd1e7283e1b9c39496545803c7e7534f12638486d526eb0a5118a008a9034d3bce0b44900154b6d0e1b590f2058592d2a29ddc417a42b2c5ba73b74d7e99a9b3c51f3b4351,
      0x4f93359002af2cd56e7a1a76dcd9f808d94cc7dc0b68291a61b7ad3411d03769fba828467e4ad19474d753c977180b1c2a70afb617942d922baf1c6ddc6688ef2323b9e6c2764e4da74),
    (12, 0xc27459dc2c61059de60f120887b46fd6668d9cc89b4c64c9ab0eb1c7b2a1f1e33096f0478d3b434c9f593ffee12b4a3df871a54b5c8c9220ca035f8699edbfee9f38abc45f9894ba8a,
      0x3de40b65a48549cc9db2cdc0745b31fc1cf4e47b7e5bf18ef6f6c31aa9b6fa905f134dbdb65243bc1e4acc4cb46c7d85608c7658a15960894fa349e1c28cc947e76eeed2a45be5229f)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c591 : PLift (cert 591 9 6 4
    [(3, 0x5c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3871b4,
      0xb9),
    (194, 0x5161aaf09b161f169ac815b91c7c880abbb99ca280f54970e84b1b48c76af78f44a23b511e9bc8db90468d6408ee20e1a981dd4db74247f6b17f74a36ed54617b251828f24bc91c0767b,
      0x205e14a354a3eb72c31bb99afa42570a8c9cb71bedea922445b0ee32484b60ad29cbb2b37c926f41b62f2f2d626f5d16b2e63b6651ae0f8d94b305b2be0d31b8609f57027ec5b2938c3d)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c593 : PLift (cert 593 9 8 5
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff70,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c595 : PLift (cert 595 9 2 1
    [(35, 0x385e00e8d9ac26ce0e65bfaf96c0e71346c3f0b8f7b39327675c01806af07595b05358b638e638046abdeae9fdb42fb1f3905cef200398b46f5df1e2a77398e856eae091cb89e1997cc96,
      0x1267755fd159dc645d1c1a2643d5b8676592441566f533cdd2efce9e1963a82863ab939b569bf4abcbeddeaa78851bfab030c30733655806064fdda0aea7aa5cfe703a73d35184980e999),
    (50, 0xa6a5fd1fbe7fbd783dd53f79c42fdd8832ee38f50c9d5a8fec32d7f80ce42cf3cf467bdcccffcf77367ab9cd8bcaea8d3c5771ccea119b100c646fd9860107d239b5ca6a3f36f286e273,
      0x514b2b2a382678978f0ef6c90534a4743849150b2a264d805a32524babbaf230de0894a4c53d5b3d7410272af72dfd0f60ebb0fe2913b7ef5391b1054d587b26ccde30ac03091409c0b3),
    (34, 0x5a3547fd4e239815d5d8be978b08e969f505f28ff618472125b46a2283cf48d324d0a21bf0b30d6672e3890d5d092d6aa53d325f5d044d15d73d155f6bbdb856357362d31883ca54e67ea,
      0x16d78889cc06c481fa26d2cb0d348f4d69a06a6da1b1ea7e011713a2e8473d85cff758b35baf827b500a7898a63711d3c6489c8eaaebdbb09585b09268c9519fc497f9828727533d36cad)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c597 : PLift (cert 597 14 12 9
    [(3, 0x108102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081022c42,
      0x85),
    (196, 0x1fe362f5ce5704d2216c174eacbf4c7ddcd8b728f9f2b4cfbda7125cc51d69cf483e4ee89640cd48f4cb3ccbc9bdb0867d17f1f474b20bac5a872e1675a832c3dbc6ed7a9de8c9978b4915,
      0x4fe0df755eb6a4d1db550b7e98dd80d5fcf089ed9d9b18a84bac7072fbc8c19fe061227b0e8a73a147065b0e312945940da8a15f565ef45b2372b7f8d56847aadc96fd7167ce3623ca691)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c599 : PLift (cert 599 9 8 6
    [(1, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff60,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c601 : PLift (cert 601 12 4 1
    [(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff807,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c603 : PLift (cert 603 6 4 3
    [(9, 0x1ff4a1e767041dfaf1314bbe233c973ee62533e27fd4225c634929e3c136a49893f82619fd880319640eff1cdb2f136ab48ec1d072931017b6264397ba4a6486bfe943cece083bf5e26297a,
      0x3fe943cece083bf5e262977c46792e7dcc4a67c4ffa844b8c69253c7826d493127f04c33fb100632c81dfe39b65e26d5691d83a0e526202f6c4c872f7494c90d),
    (192, 0x6193dfee13c669669275e6d2344759be62fb2c80bdbebd5dbcb0caf0f9ecf713aebb8414a510c60770e16228b506ca7a96a000ecc887612ada22acbe5c22f43824804518dc1691eb8b13039,
      0x2258a37d2b7ed11f839e285cd600ff0b9343a443c0505f8c291fca26313c27bc56f2654ddef7fded920d1c519dabd1314a1337feec5f2f0d8f1875b4702ae7c470c61fd22052e4d15967a04)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c605 : PLift (cert 605 10 7 5
    [(55, 0x1428dd0bb0f29092f74f674d10499b568cd31d868ec4f2f7a0f3a4f467695d67229731ac09adce1ec388a3b942cab05276bde2858e39f758d980a1404c4fdc83f670c4ba8aeb28d32cb28419,
      0x91a5b1da074ef2fc8efdb72a724417076c759f2cd8989fde56ea7d29e2da3c364f1c9cda7a5fba7834188eab7622329846214f889f5401f826249081aa773de7d26513ca837911b4425632),
    (66, 0x9a39c62deac4ea7eb0b8948ea5514d63cf034d014e32c237ef54217620fb3431e248f4b1b3b2952e7b4c735bf3c3694fb860a0067b82d15bbb9b25fe7cf709e0433563c7a8148cba0148934,
      0x97da68c8ae8b1a9f0213d32c32eaf954f8cee5b5c527544fbf60988d9edfacf3908d525f115b100761c1b7951c1efb282f0b5813587a0b800daf542d72d7544ef3c52c2e5214b7c0f5f5e9)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c607 : PLift (cert 607 12 9 7
    [(1, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8c0,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c609 : PLift (cert 609 12 9 8
    [(21, 0x13f41bd6cccffad3d474a0fe5d7362e9e3dc903d9d3edaacb255c848ceb028b2400d5e54644a67a2bf3d8bf1334711164db7b2bf022e5c9f5d99615e41c110b2f492d0541d47ae22a1d42766f,
      0x847b456fad33f00a16ea3ebec5685b7f091504ca484bba485cd434e07f9246837043f9759e15f161ff96486b0d7ee3cfc4dcb2cfe4d8244cc7f5d250462a70fb8159f21da1a2a2efe4fc197d),
    (66, 0x378773d662fdf1607e2250b1d6c5f195fc010f53c8de0b5e44e3521b706a9394a6756bd0199e0638b45fe1ca84b707d834ee658893cdf8b1c6e84d06c10fef989c5acf6082ed0148d9bc3102,
      0x1a3d4ebfe9ced49eb049d9c2e40b403bae157fa1d35d25bd838f1073590a7dbec8e7b28bc44cd4f0635919370d001ecbbf20ef14885e34f18cd1090011febbd2e0dc10518adb78d23c2caf0f),
    (116, 0xa936e5441f846743f1fdd860f66a3efaac3a33549195ce806fb689c7acef6c67ced6e8b314a58832b39961fcee6c5df0ca4eca0bd78a8d235c2662c1fa223a34af0a1ea7bb7c10a1dd364b7f,
      0x18ab841dc4600c29dbe368807526c600552b7fc668312d5d4a3094d4d64f05754b0d84afbb5d8010c1dc3568e50b569a201703b308db6058fdd91228dd7b7bf38233e8a90dc80257471ffd19)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c611 : PLift (cert 611 10 4 2
    [(13, 0x1cebeee84415c70ce6a189cb5844ab8369099bd151bb1f13cbea25d66863fefe9f7d07f40314850d11b25a896f94f66d0012af411391ba967746ea93d2119f429207d3695fcb0be3a3a7f68f4,
      0x1c83905a285fc944375ad4bdf9914f7a79ea42ef691e7794aae30aa99e2256d1cb9fc8b93a9da5ef85972bbe79d310d),
    (34, 0x6c5c768aaa40f453d15a25716a957edd204a93d38b5c5a53bdfbce1edae2fadafeb735e662f76d720e6c00e70e267e1f4e16e333d58a04c95facd6e2ca491947544af19595e2940cbb1cddb22,
      0x3c9d7c9105d650028485adff0da9dd373332d454bb10ccceea22f2ee84faa4622f53decdbf60f46d60af0502069b05e3656f15b687e18e0bc1b1dc4df049c52683e4f9ccac23a75f2032d0001)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c613 : PLift (cert 613 19 10 4
    [(1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc01f8,
      0x1)] = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c615 : PLift (cert 615 7 6 1
    [(15, 0x119ebfb88fcb1d43a3735628c81e23fa365a4ec04af4d4a6eaa514618e65d98f96e89443ac01eacd79f4ed3c8072fcc8b39110a458378eaca8a1309811623232f3164b0848e3d630fe22cf0425,
      0x314fea48b8ee189d1d273f2089c8784d0d602d1b41397c5324fcb97e482836df9b12b5b50458d283c961768c630a6023b23042b553be76a828cd03cef911d7ddd86c6679),
    (108, 0x404d4d6391422bb72dd3fe84d24e77806576964afde891362671a32627a743947f14a3144511417e7d7ee126e33415296399c6d98d918bc30407718bcc1f739a4ea1a61eba0ba2ce5916b25a81,
      0x315da98d05da01917a0cc2e058be53cdc1e6b2cf6c444a9f43feb7cfa978594aeaf602f9ccb8201e781d756849fe44e1d01168965acaabebf9fc39a3d3625f8813c2d3adb9a567d6038491a3b0),
    (82, 0x39015f877df01e6a81c4e2718b1ef465ef96f8c3eaf09aadd5aba67261f5603b025ca3efda8fadfee82cd2cf6cfe2bf448b21c16a99ed24f2e13140dc0ec31ae1edac65132cb8d754bbae745d6,
      0xc1a5a6cf920dcde933b6d871dfa78a3af9d9b70cc0059a22e1fcf94692bdd08d79ec7dfa8c00cc134b3652315c3943aee897af835c944036f49f7bdc0d26061af1e63196066126431fd2ddde7)] = true) :=
  ⟨by decide +kernel⟩

private lemma dispatch (k : ℕ) (hk : k < 154) : G (2 * (k + 154) + 1) := by
  match k, hk with
  | 0, _ => exact of_cert c309.down
  | 1, _ => exact of_cert c311.down
  | 2, _ => exact of_cert c313.down
  | 3, _ => exact of_cert c315.down
  | 4, _ => exact of_cert c317.down
  | 5, _ => exact of_cert c319.down
  | 6, _ => exact of_cert c321.down
  | 7, _ => exact of_cert c323.down
  | 8, _ => exact of_cert c325.down
  | 9, _ => exact of_cert c327.down
  | 10, _ => exact of_cert c329.down
  | 11, _ => exact of_cert c331.down
  | 12, _ => exact of_cert c333.down
  | 13, _ => exact of_cert c335.down
  | 14, _ => exact of_cert c337.down
  | 15, _ => exact of_cert c339.down
  | 16, _ => exact of_cert c341.down
  | 17, _ => exact of_cert c343.down
  | 18, _ => exact of_cert c345.down
  | 19, _ => exact of_cert c347.down
  | 20, _ => exact of_cert c349.down
  | 21, _ => exact of_cert c351.down
  | 22, _ => exact of_cert c353.down
  | 23, _ => exact of_cert c355.down
  | 24, _ => exact of_cert c357.down
  | 25, _ => exact of_cert c359.down
  | 26, _ => exact of_cert c361.down
  | 27, _ => exact of_cert c363.down
  | 28, _ => exact of_cert c365.down
  | 29, _ => exact of_cert c367.down
  | 30, _ => exact of_cert c369.down
  | 31, _ => exact of_cert c371.down
  | 32, _ => exact of_cert c373.down
  | 33, _ => exact of_cert c375.down
  | 34, _ => exact of_cert c377.down
  | 35, _ => exact of_cert c379.down
  | 36, _ => exact of_cert c381.down
  | 37, _ => exact of_cert c383.down
  | 38, _ => exact of_cert c385.down
  | 39, _ => exact of_cert c387.down
  | 40, _ => exact of_cert c389.down
  | 41, _ => exact of_cert c391.down
  | 42, _ => exact of_cert c393.down
  | 43, _ => exact of_cert c395.down
  | 44, _ => exact of_cert c397.down
  | 45, _ => exact of_cert c399.down
  | 46, _ => exact of_cert c401.down
  | 47, _ => exact of_cert c403.down
  | 48, _ => exact of_cert c405.down
  | 49, _ => exact of_cert c407.down
  | 50, _ => exact of_cert c409.down
  | 51, _ => exact of_cert c411.down
  | 52, _ => exact of_cert c413.down
  | 53, _ => exact of_cert c415.down
  | 54, _ => exact of_cert c417.down
  | 55, _ => exact of_cert c419.down
  | 56, _ => exact of_cert c421.down
  | 57, _ => exact of_cert c423.down
  | 58, _ => exact of_cert c425.down
  | 59, _ => exact of_cert c427.down
  | 60, _ => exact of_cert c429.down
  | 61, _ => exact of_cert c431.down
  | 62, _ => exact of_cert c433.down
  | 63, _ => exact of_cert c435.down
  | 64, _ => exact of_cert c437.down
  | 65, _ => exact of_cert c439.down
  | 66, _ => exact of_cert c441.down
  | 67, _ => exact of_cert c443.down
  | 68, _ => exact of_cert c445.down
  | 69, _ => exact of_cert c447.down
  | 70, _ => exact of_cert c449.down
  | 71, _ => exact of_cert c451.down
  | 72, _ => exact of_cert c453.down
  | 73, _ => exact of_cert c455.down
  | 74, _ => exact of_cert c457.down
  | 75, _ => exact of_cert c459.down
  | 76, _ => exact of_cert c461.down
  | 77, _ => exact of_cert c463.down
  | 78, _ => exact of_cert c465.down
  | 79, _ => exact of_cert c467.down
  | 80, _ => exact of_cert c469.down
  | 81, _ => exact of_cert c471.down
  | 82, _ => exact of_cert c473.down
  | 83, _ => exact of_cert c475.down
  | 84, _ => exact of_cert c477.down
  | 85, _ => exact of_cert c479.down
  | 86, _ => exact of_cert c481.down
  | 87, _ => exact of_cert c483.down
  | 88, _ => exact of_cert c485.down
  | 89, _ => exact of_cert c487.down
  | 90, _ => exact of_cert c489.down
  | 91, _ => exact of_cert c491.down
  | 92, _ => exact of_cert c493.down
  | 93, _ => exact of_cert c495.down
  | 94, _ => exact of_cert c497.down
  | 95, _ => exact of_cert c499.down
  | 96, _ => exact of_cert c501.down
  | 97, _ => exact of_cert c503.down
  | 98, _ => exact of_cert c505.down
  | 99, _ => exact of_cert c507.down
  | 100, _ => exact of_cert c509.down
  | 101, _ => exact of_cert c511.down
  | 102, _ => exact of_cert c513.down
  | 103, _ => exact of_cert c515.down
  | 104, _ => exact of_cert c517.down
  | 105, _ => exact of_cert c519.down
  | 106, _ => exact of_cert c521.down
  | 107, _ => exact of_cert c523.down
  | 108, _ => exact of_cert c525.down
  | 109, _ => exact of_cert c527.down
  | 110, _ => exact of_cert c529.down
  | 111, _ => exact of_cert c531.down
  | 112, _ => exact of_cert c533.down
  | 113, _ => exact of_cert c535.down
  | 114, _ => exact of_cert c537.down
  | 115, _ => exact of_cert c539.down
  | 116, _ => exact of_cert c541.down
  | 117, _ => exact of_cert c543.down
  | 118, _ => exact of_cert c545.down
  | 119, _ => exact of_cert c547.down
  | 120, _ => exact of_cert c549.down
  | 121, _ => exact of_cert c551.down
  | 122, _ => exact of_cert c553.down
  | 123, _ => exact of_cert c555.down
  | 124, _ => exact of_cert c557.down
  | 125, _ => exact of_cert c559.down
  | 126, _ => exact of_cert c561.down
  | 127, _ => exact of_cert c563.down
  | 128, _ => exact of_cert c565.down
  | 129, _ => exact of_cert c567.down
  | 130, _ => exact of_cert c569.down
  | 131, _ => exact of_cert c571.down
  | 132, _ => exact of_cert c573.down
  | 133, _ => exact of_cert c575.down
  | 134, _ => exact of_cert c577.down
  | 135, _ => exact of_cert c579.down
  | 136, _ => exact of_cert c581.down
  | 137, _ => exact of_cert c583.down
  | 138, _ => exact of_cert c585.down
  | 139, _ => exact of_cert c587.down
  | 140, _ => exact of_cert c589.down
  | 141, _ => exact of_cert c591.down
  | 142, _ => exact of_cert c593.down
  | 143, _ => exact of_cert c595.down
  | 144, _ => exact of_cert c597.down
  | 145, _ => exact of_cert c599.down
  | 146, _ => exact of_cert c601.down
  | 147, _ => exact of_cert c603.down
  | 148, _ => exact of_cert c605.down
  | 149, _ => exact of_cert c607.down
  | 150, _ => exact of_cert c609.down
  | 151, _ => exact of_cert c611.down
  | 152, _ => exact of_cert c613.down
  | 153, _ => exact of_cert c615.down
  | _ + 154, hk => exact absurd hk (by omega)

end A344142B2

theorem OMA.solution : OMA.R_oeis_a344142_R1_H2_R1_H2_R1.H1 := by
  rintro n hlo hhi ⟨m, rfl⟩
  have h := A344142B2.dispatch (m - 154) (by omega)
  rw [show 2 * (m - 154 + 154) + 1 = 2 * m + 1 by omega] at h
  exact h
