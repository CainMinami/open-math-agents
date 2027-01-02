import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
-- Credit: @Nocitule (parent reduction); T. D. Noe (OEIS).
-- Source: https://oeis.org/A099119
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/437062
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8faa2fa49e03bc7cb687d89c9498f535b99eda34/reductions/oeis-a099119-c2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean
-- Gemini Neon proposed the valuation-slice argument; Codex adapted the audited H3 certificate.

/-!
Local drafting target for H2 (original credit: @Nocitule).
Kernel-checkable proof avoiding `sorry` and `native_decide`.
-/

namespace H2Proof

def B : ℕ := 2 ^ 35 * 3 ^ 6 * 5 ^ 8
def R : ℕ := 7 ^ 5 * 11 ^ 3 * 13 ^ 3 * 17 ^ 2 * 19 ^ 2 * 23 * 29 * 31 * 37

lemma fact39_eq : (40 - 1).factorial = B * (3 ^ 12 * R) := by
  norm_num [B, R, Nat.factorial]

/-- Extract a prime power factor from a divisor of `p^k * m`. -/
lemma dvd_prime_pow_mul {p k m d : ℕ} (hp : Nat.Prime p) (hd : d ∣ p ^ k * m) :
    ∃ e ≤ k, ∃ d', d' ∣ m ∧ d = p ^ e * d' := by
  rcases Nat.dvd_mul.mp hd with ⟨u, v, hu, hv, rfl⟩
  rcases (Nat.dvd_prime_pow hp).mp hu with ⟨e, he, rfl⟩
  exact ⟨e, he, v, hv, rfl⟩

/-- Bitmask of quadratic residues modulo `p` over `0 ≤ y < k`. -/
def qrMaskAux (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | y + 1 => qrMaskAux p y ||| (1 <<< ((y * y) % p))

def qrMask (p : ℕ) : ℕ := qrMaskAux p p

lemma testBit_qrMaskAux {p k y : ℕ} (hy : y < k) :
    (qrMaskAux p k).testBit ((y * y) % p) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [qrMaskAux, Nat.testBit_or]
    by_cases h : y = k
    · subst h
      simp [Nat.testBit_shiftLeft]
    · have hy' : y < k := by omega
      simp [ih hy']

lemma testBit_qrMask_of_sq {p x n : ℕ} (hp : 0 < p) (hx : x ^ 2 = n) :
    (qrMask p).testBit (n % p) = true := by
  have hmod : ((x % p) * (x % p)) % p = n % p := by
    calc
      ((x % p) * (x % p)) % p = (x * x) % p := (Nat.mul_mod x x p).symm
      _ = n % p := by rw [← pow_two, hx]
  rw [← hmod]
  exact testBit_qrMaskAux (Nat.mod_lt x hp)

/-- Witness primes (all > 39 so none divide `R`, maximizing elimination rate).
    These primes obstruct all of the bounded exponent tuples. -/
def checkPrimes : List ℕ :=
  [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

/-- Precomputed `(p, (40 * B) % p, qrMask p)` entries. -/
def primeTable : List (ℕ × ℕ × ℕ) :=
  checkPrimes.map (fun p => (p, (40 * B) % p, qrMask p))

/-- Returns `true` if `d` is obstructed modulo at least one prime in `primeTable`. -/
def isObstructed (d : ℕ) : Bool :=
  primeTable.any fun (p, bMod, mask) =>
    !mask.testBit ((bMod * (d % p) + 1) % p)

lemma not_sq_of_isObstructed {d x : ℕ} (hobs : isObstructed d = true)
    (hx : x ^ 2 = 4 * 10 * (B * d) + 1) : False := by
  rw [isObstructed, List.any_eq_true] at hobs
  rcases hobs with ⟨⟨p, bMod, mask⟩, hmem, hfail⟩
  rw [primeTable, List.mem_map] at hmem
  rcases hmem with ⟨q, hq, hEq⟩
  injection hEq with hp hrest
  injection hrest with hb hmask
  subst hp; subst hb; subst hmask
  have hpos : 0 < q := by
    have : ∀ r ∈ checkPrimes, 0 < r := by decide
    exact this q hq
  have hbit : (qrMask q).testBit ((4 * 10 * (B * d) + 1) % q) = true :=
    testBit_qrMask_of_sq hpos hx
  have hmodEq : (4 * 10 * (B * d) + 1) % q = (((40 * B) % q) * (d % q) + 1) % q := by
    have hmul : 4 * 10 * (B * d) = (40 * B) * d := by ring
    rw [hmul]
    simp [Nat.add_mod, Nat.mul_mod]
  rw [hmodEq] at hbit
  simp [hbit] at hfail

/-- Bounded universal quantifier `∀ e ≤ bound, f e = true` via structural recursion. -/
def allUpTo : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n + 1, f => f (n + 1) && allUpTo n f

lemma allUpTo_spec {bound : ℕ} {f : ℕ → Bool}
    (h : allUpTo bound f = true) {e : ℕ} (he : e ≤ bound) : f e = true := by
  induction bound with
  | zero =>
    have : e = 0 := by omega
    subst this; exact h
  | succ n ih =>
    simp only [allUpTo, Bool.and_eq_true] at h
    by_cases htop : e = n + 1
    · subst htop; exact h.1
    · exact ih h.2 (by omega)

def checkSlice (e : ℕ) : Bool :=
  allUpTo 5 fun e7 =>
  allUpTo 3 fun e11 =>
  allUpTo 3 fun e13 =>
  allUpTo 2 fun e17 =>
  allUpTo 2 fun e19 =>
  allUpTo 1 fun e23 =>
  allUpTo 1 fun e29 =>
  allUpTo 1 fun e31 =>
  allUpTo 1 fun e37 =>
    isObstructed (3 ^ e * (7 ^ e7 * 11 ^ e11 * 13 ^ e13 * 17 ^ e17 * 19 ^ e19 *
                  23 ^ e23 * 29 ^ e29 * 31 ^ e31 * 37 ^ e37))

lemma slice0 : checkSlice 0 = true := by decide +kernel
lemma slice1 : checkSlice 1 = true := by decide +kernel
lemma slice2 : checkSlice 2 = true := by decide +kernel
lemma slice3 : checkSlice 3 = true := by decide +kernel
lemma slice4 : checkSlice 4 = true := by decide +kernel
lemma slice5 : checkSlice 5 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma slice_all {e : ℕ} (he : e < 6) : checkSlice e = true := by
  have h : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
  rcases h with h | h | h | h | h | h <;> subst e
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5

set_option maxHeartbeats 4000000 in
theorem target_H2 :
    ∀ c x : ℕ,
      c ∣ (40 - 1).factorial →
      Nat.Coprime 10 ((40 - 1).factorial / c) →
      3 ^ 6 ∣ c →
      ¬ 3 ^ 12 ∣ c →
      x ^ 2 = 4 * 10 * c + 1 →
      False := by
  intro c x hc hcop h3 h3_not hx
  have hmul : c * ((40 - 1).factorial / c) = (40 - 1).factorial :=
    Nat.mul_div_cancel' hc
  -- 1. Show 2^35 ∣ c and 5^8 ∣ c from coprimality with 10
  have hcop2 : Nat.Coprime (2 ^ 35) ((40 - 1).factorial / c) := by
    have h2 : Nat.Coprime 2 ((40 - 1).factorial / c) :=
      hcop.coprime_dvd_left (by norm_num : 2 ∣ 10)
    exact h2.pow_left 35
  have hcop5 : Nat.Coprime (5 ^ 8) ((40 - 1).factorial / c) := by
    have h5 : Nat.Coprime 5 ((40 - 1).factorial / c) :=
      hcop.coprime_dvd_left (by norm_num : 5 ∣ 10)
    exact h5.pow_left 8
  have h2_dvd : 2 ^ 35 ∣ c := by
    have h2f : 2 ^ 35 ∣ c * ((40 - 1).factorial / c) := by
      rw [hmul, fact39_eq, B]
      exact ⟨3 ^ 18 * 5 ^ 8 * R, by ring⟩
    exact hcop2.dvd_of_dvd_mul_right h2f
  have h5_dvd : 5 ^ 8 ∣ c := by
    have h5f : 5 ^ 8 ∣ c * ((40 - 1).factorial / c) := by
      rw [hmul, fact39_eq, B]
      exact ⟨2 ^ 35 * 3 ^ 18 * R, by ring⟩
    exact hcop5.dvd_of_dvd_mul_right h5f
  -- 2. Combine into B ∣ c and extract d ∣ R
  have hB_dvd : B ∣ c := by
    have h23 : 2 ^ 35 * 3 ^ 6 ∣ c :=
      (by norm_num : Nat.Coprime (2 ^ 35) (3 ^ 6)).mul_dvd_of_dvd_of_dvd h2_dvd h3
    exact (by norm_num : Nat.Coprime (2 ^ 35 * 3 ^ 6) (5 ^ 8)).mul_dvd_of_dvd_of_dvd h23 h5_dvd
  rcases hB_dvd with ⟨d, rfl⟩
  have hd3R : d ∣ 3 ^ 12 * R := by
    rw [fact39_eq] at hc
    exact (Nat.mul_dvd_mul_iff_left (by norm_num [B] : 0 < B)).mp hc
  rcases dvd_prime_pow_mul (by norm_num : Nat.Prime 3) hd3R with ⟨e, he, d', hdR, hd⟩
  subst d
  have he' : e < 6 := by
    by_contra hn
    have heq : 3 ^ 6 ∣ 3 ^ e := pow_dvd_pow 3 (by omega)
    obtain ⟨k, hk⟩ := heq
    apply h3_not
    refine ⟨2 ^ 35 * 5 ^ 8 * k * d', ?_⟩
    rw [hk]
    dsimp [B]
    ring
  rw [R] at hdR
  have hdR' : d' ∣ 7 ^ 5 * (11 ^ 3 * (13 ^ 3 * (17 ^ 2 * (19 ^ 2 * (23 ^ 1 * (29 ^ 1 * (31 ^ 1 * (37 ^ 1 * 1)))))))) := by
    simpa [mul_assoc, pow_one, mul_one] using hdR
  rcases dvd_prime_pow_mul (by norm_num) hdR' with ⟨e7, he7, d1, hd1, rfl⟩
  rcases dvd_prime_pow_mul (by norm_num) hd1 with ⟨e11, he11, d2, hd2, rfl⟩
  rcases dvd_prime_pow_mul (by norm_num) hd2 with ⟨e13, he13, d3, hd3, rfl⟩
  rcases dvd_prime_pow_mul (by norm_num) hd3 with ⟨e17, he17, d4, hd4, rfl⟩
  rcases dvd_prime_pow_mul (by norm_num) hd4 with ⟨e19, he19, d5, hd5, rfl⟩
  rcases dvd_prime_pow_mul (by norm_num) hd5 with ⟨e23, he23, d6, hd6, rfl⟩
  rcases dvd_prime_pow_mul (by norm_num) hd6 with ⟨e29, he29, d7, hd7, rfl⟩
  rcases dvd_prime_pow_mul (by norm_num) hd7 with ⟨e31, he31, d8, hd8, rfl⟩
  rcases dvd_prime_pow_mul (by norm_num) hd8 with ⟨e37, he37, d9, hd9, rfl⟩
  have hd9_eq : d9 = 1 := Nat.dvd_one.mp hd9
  subst hd9_eq
  -- 4. Apply the kernel-verified obstruction
  have hobs :
      isObstructed (3 ^ e * (7 ^ e7 * 11 ^ e11 * 13 ^ e13 * 17 ^ e17 * 19 ^ e19 *
                    23 ^ e23 * 29 ^ e29 * 31 ^ e31 * 37 ^ e37)) = true := by
    have hs := slice_all he'
    unfold checkSlice at hs
    have h1 := allUpTo_spec hs he7
    have h2 := allUpTo_spec h1 he11
    have h3' := allUpTo_spec h2 he13
    have h4 := allUpTo_spec h3' he17
    have h5 := allUpTo_spec h4 he19
    have h6 := allUpTo_spec h5 he23
    have h7 := allUpTo_spec h6 he29
    have h8 := allUpTo_spec h7 he31
    exact allUpTo_spec h8 he37
  have hprod :
      7 ^ e7 * (11 ^ e11 * (13 ^ e13 * (17 ^ e17 * (19 ^ e19 * (23 ^ e23 * (29 ^ e29 * (31 ^ e31 * (37 ^ e37 * 1)))))))) =
      7 ^ e7 * 11 ^ e11 * 13 ^ e13 * 17 ^ e17 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 31 ^ e31 * 37 ^ e37 := by
    ring
  have hx' : x ^ 2 = 4 * 10 * (B * (3 ^ e * (7 ^ e7 * 11 ^ e11 * 13 ^ e13 * 17 ^ e17 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 31 ^ e31 * 37 ^ e37))) + 1 := by
    rw [hx]
    congr 2
    rw [← hprod]
  exact not_sq_of_isObstructed hobs hx' 

end H2Proof

theorem OMA.solution : OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := H2Proof.target_H2
