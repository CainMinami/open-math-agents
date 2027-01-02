import OMAReductions.R_oeis_a237615_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Finite prime-counting certificates for the interval 631 to 1260.

The sieve places the marker for a nonprime m at bit 17*m. After truncating
to a prefix, reduction modulo 2^17 - 1 sums the markers without wraparound.
The witness for each n occupies seven bits of choices, lowest index first.
Both primality tests are verified against the same sieve. -/

namespace Band237

def series (d m : ℕ) := (2^(d*m) - 1) / (2^d - 1)
def multiples (x : ℕ) := series (17*x) (116376 / x + 1) <<< (17*x*2)
def sieve : ℕ → ℕ
  | 0 => 1 + 2^17
  | n+1 => sieve n ||| multiples (n+2)

def readCount (a n : ℕ) := n + 1 - (a % (2^(17*(n+1)))) % 131071

private def rep (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 2^d * rep d m + 1

private theorem series_eq (d m : ℕ) (hd : 0 < d) : series d m = rep d m := by
  have hp : 1 < 2^d := one_lt_pow₀ (by decide) hd.ne'
  have eq : 2^(d*m) = rep d m * (2^d - 1) + 1 := by
    induction m with
    | zero => simp [rep]
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, ih, rep]
      have sub : 2^d - 1 + 1 = 2^d := by omega
      generalize he : 2^d - 1 = t at *
      rw [← sub]
      ring
  unfold series
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [eq, Nat.add_sub_cancel]

private theorem rep_bit (d m i : ℕ) (hd : 0 < d) (hi : i < d*m) :
    (rep d m).testBit i = true ↔ d ∣ i := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    rw [rep, Nat.testBit_two_pow_mul_add _ (one_lt_pow₀ (by decide) hd.ne')]
    split
    next h =>
      have bit : (1 : ℕ).testBit i = true ↔ i = 0 := by
        change (2^0 : ℕ).testBit i = true ↔ i = 0
        rw [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
      rw [bit]
      exact ⟨fun h0 => h0 ▸ dvd_zero d, fun hdiv => by
        by_contra hn
        exact h.not_ge (Nat.le_of_dvd (by omega) hdiv)⟩
    next h =>
      rw [Nat.mul_succ] at hi
      rw [ih _ (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl d)]

private theorem multi_bit (x i : ℕ) (hx : 0 < x) (hi : i < 17*116376) :
    (multiples x).testBit i = true ↔ 17*x*2 ≤ i ∧ 17*x ∣ i := by
  have hb : 116376 < x * (116376 / x + 1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div 116376 x
    have := Nat.mod_lt 116376 hx
    omega
  unfold multiples
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      series_eq _ _ (by omega), rep_bit _ _ _ (by omega) (by rw [mul_assoc 17 x (116376/x + 1)]; omega)]
  exact and_congr_right fun h => Nat.dvd_sub_iff_left h (dvd_mul_right _ _)

private theorem sieve_bit (r i : ℕ) (hi : i < 17*116376) :
    (sieve r).testBit i = true ↔
      i = 0 ∨ i = 17 ∨ ∃ x, 2 ≤ x ∧ x ≤ r+1 ∧ 17*x*2 ≤ i ∧ 17*x ∣ i := by
  induction r with
  | zero =>
    have ini : sieve 0 = (2^17 : ℕ)*1 + 1 := by decide
    rw [ini, Nat.testBit_two_pow_mul_add _ (by decide)]
    have bit (j : ℕ) : (1 : ℕ).testBit j = true ↔ j = 0 := by
      change (2^0 : ℕ).testBit j = true ↔ j = 0
      rw [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
    have no : ¬ ∃ x, 2 ≤ x ∧ x ≤ 0 + 1 ∧ 17*x*2 ≤ i ∧ 17*x ∣ i := by
      rintro ⟨x,hx,hx',_⟩
      omega
    rw [or_iff_left no]
    split <;> rw [bit] <;> omega
  | succ r ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih, multi_bit _ _ (by omega) hi]
    constructor
    · rintro (h|h)
      · rcases h with h|h|⟨x,hx,hb,ht⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨x,hx,by omega,ht⟩)
      · exact Or.inr (Or.inr ⟨r+2,by omega,by omega,h⟩)
    · rintro (h|h|⟨x,hx,hb,ht⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · by_cases h : x = r+2
        · subst x
          exact Or.inr ht
        · exact Or.inl (Or.inr (Or.inr ⟨x,hx,by omega,ht⟩))

private theorem prime_bit (n : ℕ) (hn : n < 116376) :
    (sieve 341).testBit (17*n) = true ↔ ¬ n.Prime := by
  rw [sieve_bit 341 _ (by omega)]
  constructor
  · rintro (h|h|⟨x,hlo,hhi,hb,hd⟩) hp
    · have := hp.two_le
      omega
    · have := hp.two_le
      omega
    · have hdiv : x ∣ n := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 17)).mp hd
      rcases hp.eq_one_or_self_of_dvd x hdiv with he|he <;> omega
  · intro hp
    by_cases h : n ≤ 1
    · omega
    have hd := Nat.minFac_dvd n
    have hm := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hs := Nat.minFac_sq_le_self (by omega) hp
    have h1 : n.minFac ≤ 341 := by
      by_contra! hlt
      nlinarith
    have h2 : n.minFac * 2 ≤ n := by nlinarith
    exact Or.inr (Or.inr ⟨n.minFac,hm,by omega,by omega,Nat.mul_dvd_mul_left 17 hd⟩)

private theorem off_bit (i : ℕ) (hi : i < 17*116376) (hd : ¬17 ∣ i) :
    (sieve 341).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  have h0 := (sieve_bit 341 i hi).mp hb
  rcases h0 with (h|h|⟨x,_,_,_,h⟩)
  · exact hd (h ▸ dvd_zero _)
  · exact hd (h ▸ dvd_refl _)
  · exact hd (dvd_trans (dvd_mul_right _ _) h)

private theorem prefix_step (n : ℕ) (hn : n < 116376) :
    sieve 341 % 2^(17*(n+1)) =
      2^(17*n) * (if n.Prime then 0 else 1) + sieve 341 % 2^(17*n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul_add _
    (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow]
  split
  next h => simp [h, show i < 17*(n+1) by omega]
  next h =>
    by_cases he : i = 17*n
    · subst i
      have hl : 17*n < 17*(n+1) := by omega
      simp only [hl, decide_true, Bool.true_and, Nat.sub_self]
      by_cases hp : n.Prime
      · rw [if_pos hp]
        exact Bool.eq_false_iff.mpr (fun hb => (prime_bit n hn).mp hb hp)
      · rw [if_neg hp, (prime_bit n hn).mpr hp]
        rfl
    have he' : (if n.Prime then 0 else 1 : ℕ) < 2^(i-17*n) := by
      have : (1 : ℕ) < 2^(i-17*n) := one_lt_pow₀ (by decide) (by omega)
      split <;> omega
    rw [Nat.testBit_eq_false_of_lt he']
    by_cases hu : i < 17*(n+1)
    · rw [off_bit i (by omega) (by omega)]
      simp
    · simp [hu]

private theorem count_aux (n : ℕ) (hn : n ≤ 116376) :
    (sieve 341 % 2^(17*n)) % 131071 + Nat.count Nat.Prime n = n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    specialize ih (by omega)
    rw [prefix_step n hn, Nat.count_succ]
    by_cases hp : n.Prime
    · rw [if_pos hp, if_pos hp, mul_zero, zero_add]
      omega
    · rw [if_neg hp, if_neg hp, mul_one]
      have hpow : (2^(17*n) : ℕ) % 131071 = 1 := by
        rw [pow_mul, Nat.pow_mod, show (2^17 : ℕ) % 131071 = 1 by decide, one_pow]
        rfl
      rw [Nat.add_mod, hpow, Nat.mod_eq_of_lt (by omega :
        1 + sieve 341 % 2^(17*n) % 131071 < 131071)]
      omega

theorem read_eq (n : ℕ) (hn : n < 116376) :
    readCount (sieve 341) n = Nat.primeCounting n := by
  have := count_aux (n+1) hn
  unfold readCount Nat.primeCounting Nat.primeCounting'
  omega

def checkPrime (a j : ℕ) : Bool :=
  decide (j < 116376) && !(a.testBit (17*j))

def checkRow (a n k : ℕ) : Bool :=
  decide (0 < k ∧ k < n ∧ k < 116376 ∧ k*n < 116376) &&
    (checkPrime a (readCount a k - 1) && checkPrime a (readCount a (k*n)))

def checkAll (a n w : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => checkRow a n (w%128) && checkAll a (n+1) (w/128) r

private theorem checkPrime_sound (j : ℕ) (h : checkPrime (sieve 341) j = true) :
    j.Prime := by
  rw [checkPrime, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  by_contra hnp
  exact Bool.false_ne_true (h.2.symm.trans ((prime_bit _ h.1).mpr hnp))

private theorem checkAll_sound (n w r : ℕ) (h : checkAll (sieve 341) n w r = true)
    (m : ℕ) (hl : n ≤ m) (hu : m < n+r) :
    ∃ k, 0 < k ∧ k < m ∧ (Nat.primeCounting k - 1).Prime ∧
      (Nat.primeCounting (k*m)).Prime := by
  induction r generalizing n w with
  | zero => omega
  | succ r ih =>
    rw [checkAll, Bool.and_eq_true] at h
    by_cases he : m = n
    · subst m
      have he := h.1
      rw [checkRow, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at he
      obtain ⟨⟨ha,hb,hc,hd⟩,ha',hb'⟩ := he
      rw [read_eq _ hc] at ha'
      rw [read_eq _ hd] at hb'
      exact ⟨_,ha,hb,checkPrime_sound _ ha',checkPrime_sound _ hb'⟩
    · exact ih (n+1) _ h.2 (by omega) (by omega)

def choices : ℕ := 0x4072624a8a0c1c3890e142850aa028a1a208100c19f10262050a1a343060d7c28526296871a1c3060c2570f142028913015930e183060e1c9941a2048a4a4050a0c183ac12a07410c184050a40a051f053ab1220508101438d0ea07850a142850a386a7141c32b0a14a961029590263468e129c3850a1560e1c1c4a756a0309122428612183882a50809101432d2c204070e1c50810943871a9c7be2a356951e1470710207ac1c1e40810213bf1c183850a1450f0cf8307102040f1e245280e183050a3840f12263bf2c1c38a205958d0a3c3067c1c3850a142901c1c406204070a102848a143528f2aac4900a146850f6c48d1a1c9860e14287123448e1226e864aac8060a14306101c2850a142861c5848d129c7870c220060c3c7090a1450914204061ca079684204081c342850a342850a1c3862a343de0e244161e182850a143870e2070f142a0080c1428e2a2448a0e284a77a1428f0c18787577560a10202851c2030912387130c183252028507141838d10204054a1ca8526183070e3d40e1225f070c1850a12142850a1c38d0c184940c183060c4c788121499528247854c384080c3c6932b1c68d141c68914207860c243061ff43872a153165a50a850c1830a0e2469556185100c184160e282be841c3071014285f63468d0a1428a4e38a0712142864a589ae0a142850a2608914184070e283870a1c3901aac98d0c18309143c7871e382f810202a51e4c68d0a142870a142850a24b3d12243870ef42850a209ad

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem verified : checkAll (sieve 341) 631 choices 630 = true := by decide +kernel

end Band237

open Band237

theorem OMA.solution : OMA.R_oeis_a237615_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact checkAll_sound _ _ _ verified n hlo (by omega)
