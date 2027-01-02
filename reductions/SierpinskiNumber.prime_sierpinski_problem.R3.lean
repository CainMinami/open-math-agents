import FormalConjectures.Wikipedia.SierpinskiNumber

/-
Reduction `SierpinskiNumber.prime_sierpinski_problem.R3` of the Prime Sierpinski Problem:
`IsLeast {k | k.IsSierpinskiNumber ∧ k.Prime} 271129`.

Inside this reduction we establish unconditionally:
1. Mendelsohn's (1976) upper witness `271129.IsSierpinskiNumber` (via the period-24 covering set
   `{3, 5, 7, 13, 17, 241}`) and `271129.Prime`.
2. **Proth's Primality Theorem (1878)** (`isPrime_of_proth`), together with
   `not_isSierpinskiNumber_of_proth` (reused directly by `R3.H1` and `R3.H2`).
3. Unconditional elimination of `p = 2` and all primes `p < 271129` having a small-exponent
   prime witness `2*p + 1`, `4*p + 1`, or `8*p + 1` (covering all Sophie Germain primes and
   `n = 2, 3` prime witnesses) inside `main`.
4. Exact zero-over-strengthening split (`prime_sierpinski_problem ↔ H1 ∧ H2 ∧ H3`) into purely public:
   - `H1`: every prime `p < 1000` with `p ≠ 383` is not a Sierpinski number (all 167 primes `< 1000`
     except `383`, including `47 * 2^583 + 1` and `881 * 2^1027 + 1`);
   - `H2`: every prime `1000 ≤ p < 2400` with `p ≠ 1201` is not a Sierpinski number (all 188 primes
     in `[1000, 2400)` except `1201`, including `1699 * 2^426 + 1` and `1741 * 2^304 + 1`);
   - `H3`: remaining primes below `271129` (`p = 383`, `p = 1201`, or `2400 ≤ p < 271129`) with no
     prime among `2*p + 1`, `4*p + 1`, `8*p + 1`.
-/

namespace OMA.R_SierpinskiNumber_prime_sierpinski_problem_R3

/-- If `k * 2 ^ n + 1` is prime for some `n`, then `k` is not a Sierpinski number. -/
theorem not_isSierpinskiNumber_of_prime_witness {k n : ℕ} (hp : (k * 2 ^ n + 1).Prime) :
    ¬ k.IsSierpinskiNumber :=
  fun hs => (hs.2 n).2 hp

/-- Mendelsohn's (1976) covering set `{3, 5, 7, 13, 17, 241}` of period `24` proves that
    `271129` is a Sierpinski number. -/
theorem isSierpinskiNumber_271129 : (271129 : ℕ).IsSierpinskiNumber := by
  refine ⟨by decide, fun n => ⟨?_, ?_⟩⟩
  · have h : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega
  · have hcov : ∃ p ∈ ([3, 5, 7, 13, 17, 241] : List ℕ), p ∣ 271129 * 2 ^ n + 1 := by
      have hbase : ∀ r : Fin 24,
          ∃ p ∈ ([3, 5, 7, 13, 17, 241] : List ℕ), p ∣ 271129 * 2 ^ r.val + 1 := by decide
      obtain ⟨p, hpmem, hpdvd⟩ := hbase ⟨n % 24, Nat.mod_lt n (by decide)⟩
      refine ⟨p, hpmem, ?_⟩
      have hp24 : (2 : ℕ) ^ 24 ≡ 1 [MOD p] := by fin_cases hpmem <;> decide
      have he2 : (2 : ℕ) ^ n ≡ 2 ^ (n % 24) [MOD p] := by
        conv_lhs => rw [← Nat.div_add_mod n 24, pow_add, pow_mul]
        calc ((2 : ℕ) ^ 24) ^ (n / 24) * 2 ^ (n % 24)
            ≡ 1 ^ (n / 24) * 2 ^ (n % 24) [MOD p] := Nat.ModEq.mul_right _ (hp24.pow _)
          _ = 2 ^ (n % 24) := by rw [one_pow, one_mul]
      have he3 : 271129 * 2 ^ n + 1 ≡ 271129 * 2 ^ (n % 24) + 1 [MOD p] :=
        (he2.mul_left 271129).add_right 1
      exact Nat.modEq_zero_iff_dvd.mp (he3.trans (Nat.modEq_zero_iff_dvd.mpr hpdvd))
    intro hprime
    obtain ⟨p, hpmem, hpdvd⟩ := hcov
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rcases hprime.eq_one_or_self_of_dvd p hpdvd with h | h <;> fin_cases hpmem <;> omega

/-- `271129` is prime. -/
theorem prime_271129 : (271129 : ℕ).Prime := by norm_num

/-- **Proth's Primality Theorem (1878)**: if `1 ≤ k`, `1 ≤ n`, `k < 2 ^ n`, and
    `a ^ (k * 2 ^ (n - 1)) % (k * 2 ^ n + 1) = k * 2 ^ n`, then `k * 2 ^ n + 1` is prime. -/
theorem isPrime_of_proth {k n a : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hlt : k < 2 ^ n)
    (hmod : a ^ (k * 2 ^ (n - 1)) % (k * 2 ^ n + 1) = k * 2 ^ n) :
    (k * 2 ^ n + 1).Prime := by
  set N := k * 2 ^ n + 1
  have h2n_ge2 : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  have hN_ge3 : 3 ≤ N := by dsimp only [N]; nlinarith
  have hN_odd : N % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := h2dvd
    have heq : N = 2 * (k * t) + 1 := by dsimp only [N]; rw [ht]; ring
    omega
  by_contra hnotprime
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ N := Nat.minFac_dvd N
  have hp2_le : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hp_ne2 : p ≠ 2 := by
    intro h2
    have : 2 ∣ N := h2 ▸ hpdvd
    omega
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hNdvd : N ∣ a ^ (k * 2 ^ (n - 1)) + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
    have : k * 2 ^ n + 1 % N = N := by
      have h1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    rw [this, Nat.mod_self]
  have hpdvd_a : p ∣ a ^ (k * 2 ^ (n - 1)) + 1 := dvd_trans hpdvd hNdvd
  have : Fact p.Prime := ⟨hp⟩
  have ha_half : (a : ZMod p) ^ (k * 2 ^ (n - 1)) = -1 := by
    have h0 : ((a ^ (k * 2 ^ (n - 1)) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hpdvd_a
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have ha_full : (a : ZMod p) ^ (k * 2 ^ n) = 1 := by
    have hexp : k * 2 ^ n = k * 2 ^ (n - 1) * 2 := by
      have : 2 ^ n = 2 ^ (n - 1) * 2 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [this]; ring
    rw [hexp, pow_mul, ha_half]
    norm_num
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hk2_pos : 0 < k * 2 ^ (n - 1) := mul_pos (by omega) (pow_pos (by decide) _)
    rw [h0, zero_pow hk2_pos.ne'] at ha_half
    have h1 : (1 : ZMod p) = 0 := by
      have := congrArg Neg.neg ha_half
      simpa using this.symm
    exact one_ne_zero h1
  set d := orderOf (a : ZMod p)
  have hd_dvd : d ∣ k * 2 ^ n := orderOf_dvd_of_pow_eq_one ha_full
  have hd_ndvd : ¬ d ∣ k * 2 ^ (n - 1) := by
    intro hdvd
    have h1 : (a : ZMod p) ^ (k * 2 ^ (n - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    rw [ha_half] at h1
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have h2' : (2 : ZMod p) = 0 := by linear_combination -h1
      simpa using h2'
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by decide) hp2
    omega
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0, zero_dvd_iff] at hd_dvd
    have : 0 < k * 2 ^ n := mul_pos (by omega) (pow_pos (by decide) _)
    omega)
  have h2n_dvd_d : 2 ^ n ∣ d := by
    have hkn_ne0 : k * 2 ^ n ≠ 0 := (mul_pos (by omega) (pow_pos (by decide) _)).ne'
    have hkn1_ne0 : k * 2 ^ (n - 1) ≠ 0 := (mul_pos (by omega) (pow_pos (by decide) _)).ne'
    have hd_fact_le : ∀ q : ℕ, d.factorization q ≤ (k * 2 ^ n).factorization q :=
      (Nat.factorization_le_iff_dvd hd_pos.ne' hkn_ne0).mpr hd_dvd
    have hfact2 : n ≤ d.factorization 2 := by
      by_contra hlt2
      have hle_all : ∀ q : ℕ, d.factorization q ≤ (k * 2 ^ (n - 1)).factorization q := by
        intro q
        by_cases hq2 : q = 2
        · subst hq2
          have h1 : (k * 2 ^ n).factorization 2 = k.factorization 2 + n := by
            rw [Nat.factorization_mul (by omega) (pow_ne_zero n (by decide)),
                Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.prime_two.factorization_self, mul_one]
          have h2 : (k * 2 ^ (n - 1)).factorization 2 = k.factorization 2 + (n - 1) := by
            rw [Nat.factorization_mul (by omega) (pow_ne_zero (n - 1) (by decide)),
                Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.prime_two.factorization_self, mul_one]
          have := hd_fact_le 2
          omega
        · have h2q : (2 : ℕ).factorization q = 0 := by
            by_cases hqp : q.Prime
            · exact Nat.factorization_eq_zero_of_not_dvd
                (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h))
            · exact Nat.factorization_eq_zero_of_not_prime 2 hqp
          have h1 : (k * 2 ^ n).factorization q = k.factorization q := by
            rw [Nat.factorization_mul (by omega) (pow_ne_zero n (by decide)),
                Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                h2q, mul_zero, add_zero]
          have h2 : (k * 2 ^ (n - 1)).factorization q = k.factorization q := by
            rw [Nat.factorization_mul (by omega) (pow_ne_zero (n - 1) (by decide)),
                Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                h2q, mul_zero, add_zero]
          have := hd_fact_le q
          omega
      exact hd_ndvd ((Nat.factorization_le_iff_dvd hd_pos.ne' hkn1_ne0).mp hle_all)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hd_pos.ne').mpr hfact2
  have hd_dvd_p1 : d ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have h2n_dvd_p1 : 2 ^ n ∣ p - 1 := dvd_trans h2n_dvd_d hd_dvd_p1
  have h2n_le_p1 : 2 ^ n ≤ p - 1 := Nat.le_of_dvd (by omega) h2n_dvd_p1
  have hp_gt : 2 ^ n < p := by omega
  have hsq_gt : N < p ^ 2 := by
    dsimp only [N]
    nlinarith
  omega

/-- Direct Sierpinski exclusion from a Proth witness `a ^ (k * 2 ^ (n - 1)) ≡ -1 [MOD k * 2^n + 1]`. -/
theorem not_isSierpinskiNumber_of_proth {k n a : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hlt : k < 2 ^ n)
    (hmod : a ^ (k * 2 ^ (n - 1)) % (k * 2 ^ n + 1) = k * 2 ^ n) :
    ¬ k.IsSierpinskiNumber :=
  not_isSierpinskiNumber_of_prime_witness (isPrime_of_proth hk hn hlt hmod)

/-- Every prime `p < 1000` with `p ≠ 383` is not a Sierpinski number (all 167 primes `< 1000`
    except `383`). -/
def H1 : Prop :=
  ∀ p : ℕ, p < 1000 → p ≠ 383 → p.Prime → ¬ p.IsSierpinskiNumber

/-- Every prime `1000 ≤ p < 2400` with `p ≠ 1201` is not a Sierpinski number (all 188 primes
    in `[1000, 2400)` except `1201`). -/
def H2 : Prop :=
  ∀ p : ℕ, 1000 ≤ p → p < 2400 → p ≠ 1201 → p.Prime → ¬ p.IsSierpinskiNumber

/-- Remaining primes below `271129` (`p = 383`, `p = 1201`, or `2400 ≤ p < 271129`) with no
    small-exponent prime witness at `n = 1, 2, 3` (`2*p + 1`, `4*p + 1`, `8*p + 1` non-prime). -/
def H3 : Prop :=
  ∀ p : ℕ, (p = 383 ∨ p = 1201 ∨ (2400 ≤ p ∧ p < 271129)) → p.Prime →
    ¬ (2 * p + 1).Prime → ¬ (4 * p + 1).Prime → ¬ (8 * p + 1).Prime →
    ¬ p.IsSierpinskiNumber

theorem main : H1 → H2 → H3 → type_of% @SierpinskiNumber.prime_sierpinski_problem := by
  intro h1 h2 h3
  refine ⟨⟨isSierpinskiNumber_271129, prime_271129⟩, ?_⟩
  rintro p ⟨hs, hp⟩
  by_contra hlt
  have hp271 : p < 271129 := Nat.lt_of_not_ge hlt
  by_cases h1000 : p < 1000
  · by_cases h383 : p = 383
    · by_cases hp1 : (2 * p + 1).Prime
      · exact not_isSierpinskiNumber_of_prime_witness (n := 1) (by simpa [mul_comm] using hp1) hs
      · by_cases hp2 : (4 * p + 1).Prime
        · exact not_isSierpinskiNumber_of_prime_witness (n := 2) (by simpa [mul_comm] using hp2) hs
        · by_cases hp3 : (8 * p + 1).Prime
          · exact not_isSierpinskiNumber_of_prime_witness (n := 3) (by simpa [mul_comm] using hp3) hs
          · exact h3 p (Or.inl h383) hp hp1 hp2 hp3 hs
    · exact h1 p h1000 h383 hp hs
  · by_cases h2400 : p < 2400
    · by_cases h1201 : p = 1201
      · by_cases hp1 : (2 * p + 1).Prime
        · exact not_isSierpinskiNumber_of_prime_witness (n := 1) (by simpa [mul_comm] using hp1) hs
        · by_cases hp2 : (4 * p + 1).Prime
          · exact not_isSierpinskiNumber_of_prime_witness (n := 2) (by simpa [mul_comm] using hp2) hs
          · by_cases hp3 : (8 * p + 1).Prime
            · exact not_isSierpinskiNumber_of_prime_witness (n := 3) (by simpa [mul_comm] using hp3) hs
            · exact h3 p (Or.inr (Or.inl h1201)) hp hp1 hp2 hp3 hs
      · exact h2 p (by omega) h2400 h1201 hp hs
    · by_cases hp1 : (2 * p + 1).Prime
      · exact not_isSierpinskiNumber_of_prime_witness (n := 1) (by simpa [mul_comm] using hp1) hs
      · by_cases hp2 : (4 * p + 1).Prime
        · exact not_isSierpinskiNumber_of_prime_witness (n := 2) (by simpa [mul_comm] using hp2) hs
        · by_cases hp3 : (8 * p + 1).Prime
          · exact not_isSierpinskiNumber_of_prime_witness (n := 3) (by simpa [mul_comm] using hp3) hs
          · exact h3 p (Or.inr (Or.inr ⟨by omega, hp271⟩)) hp hp1 hp2 hp3 hs

end OMA.R_SierpinskiNumber_prime_sierpinski_problem_R3
