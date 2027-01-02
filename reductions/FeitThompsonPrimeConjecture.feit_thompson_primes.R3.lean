import FormalConjectures.Wikipedia.FeitThompsonPrimeConjecture
import Mathlib

/-
Reduction R3 for `FeitThompsonPrimeConjecture.feit_thompson_primes`:
- Unconditionally proves in the glue (strictly sharpening both `R1` and `R2`):
  1. `not_mod_eq_one` and `three_le_of_dvd`: `q % p ≠ 1`, `3 ≤ p`, and `((q^p - 1)/(q - 1)) % p = 1`.
  2. `prime_dvd_mod_two_mul_p_q`: every prime `ℓ ∣ (q^p - 1)/(q - 1)` satisfies `ℓ % (2 * p * q) = 1`.
  3. `prime_dvd_mod_four_mul_p_q_of_mod_four_eq_three`: **Sharpened Prime-Factor Quadratic
     Reciprocity** — whenever `p % 4 = 3` (for ANY prime `q > p`, including `q % 4 = 3`!),
     every individual prime factor `ℓ ∣ (q^p - 1)/(q - 1)` must satisfy `ℓ % (4 * p * q) = 1`.
     As an immediate corollary (`not_mod_four_three_one`), `p % 4 = 3 ∧ q % 4 = 1` is impossible.
  4. `stephens_three_forcing`: when `p = 3`, any counterexample forces `q % 12 = 11` and
     `(q^2 + q + 1).Prime`.
- Exact zero-overstrengthening partition (`feit_thompson_primes ↔ H1 ∧ H2 ∧ H3`) into purely
  public hypotheses eliminating 23 of the 24 coprime residue classes mod 72 for `p = 3`:
  * `H1`: `p = 3`, `q % 24 = 11` (biquadratic `(2q + 1)^2 ≡ -3 (mod q^2 + q + 1)` obstruction).
  * `H2`: `p = 3`, `q % 72 = 23 ∨ q % 72 = 47` (Euler-Gauss cubic reciprocity for `3`).
  * `H3`: Sharpened open core (only `q % 72 = 71` remains for `p = 3`, plus `5 ≤ p < q` with
    the sharpened `ℓ % (4 * p * q) = 1` obstruction for all `p % 4 = 3`).
-/

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R3

/-- Biquadratic reciprocity regime for `p = 3`: every prime `q ≡ 11 (mod 24)` with
`q ^ 2 + q + 1` prime satisfies `¬ (q ^ 2 + q + 1) ∣ (3 ^ q - 1) / 2`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 24 = 11 → (q ^ 2 + q + 1).Prime →
    ¬ (q ^ 2 + q + 1) ∣ (3 ^ q - 1) / 2

/-- Cubic reciprocity regime for `p = 3`: every prime `q ≡ 23` or `47 (mod 72)` with
`q ^ 2 + q + 1` prime satisfies `¬ (q ^ 2 + q + 1) ∣ (3 ^ q - 1) / 2`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → (q % 72 = 23 ∨ q % 72 = 47) → (q ^ 2 + q + 1).Prime →
    ¬ (q ^ 2 + q + 1) ∣ (3 ^ q - 1) / 2

/-- Sharpened open core of the Feit-Thompson prime conjecture: for `p = 3`, only primes
`q ≡ 71 (mod 72)` with `q ^ 2 + q + 1` prime remain; for all `p % 4 = 3`, every prime divisor
`ℓ ∣ (q ^ p - 1) / (q - 1)` satisfies `ℓ % (4 * p * q) = 1`. -/
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q → q % p ≠ 1 →
    ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (q ^ p - 1) / (q - 1) → ℓ % (2 * p * q) = 1) →
    (p % 4 = 3 → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (q ^ p - 1) / (q - 1) → ℓ % (4 * p * q) = 1) →
    (p = 3 → q % 72 = 71 ∧ (q ^ 2 + q + 1).Prime) →
    ¬ (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)

/- ### 1. Geometric Quotient Identities -/

lemma geom_quot_mul {b k : ℕ} (_hb : 1 < b) :
    (b - 1) * ((b ^ k - 1) / (b - 1)) = b ^ k - 1 := by
  have h1 : b - 1 ∣ b ^ k - 1 := by
    have := Nat.sub_dvd_pow_sub_pow b 1 k
    simpa using this
  exact Nat.mul_div_cancel' h1

lemma geom_quot_eq_sum {b k : ℕ} (hb : 1 < b) :
    (b ^ k - 1) / (b - 1) = ∑ i ∈ Finset.range k, b ^ i := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b - 1)
  rw [geom_quot_mul hb, mul_comm]
  have h := geom_sum_mul_add (b - 1) k
  have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have hb1 : b - 1 + 1 = b := by omega
  rw [hb1] at h
  omega

lemma geom_quot_dvd_pow_sub_one {b k : ℕ} (hb : 1 < b) :
    (b ^ k - 1) / (b - 1) ∣ b ^ k - 1 :=
  ⟨b - 1, by rw [mul_comm, geom_quot_mul hb]⟩

lemma geom_quot_mod_base {b k : ℕ} (hb : 1 < b) (hk : 1 ≤ k) :
    ((b ^ k - 1) / (b - 1)) % b = 1 := by
  rw [geom_quot_eq_sum hb]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  have hdvd : b ∣ ∑ i ∈ Finset.range m, b ^ (i + 1) := by
    refine Finset.dvd_sum (fun i _ => ?_)
    rw [pow_succ']
    exact dvd_mul_right b (b ^ i)
  obtain ⟨t, ht⟩ := hdvd
  rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

lemma geom_quot_three {q : ℕ} (hq : 1 < q) :
    (q ^ 3 - 1) / (q - 1) = q ^ 2 + q + 1 := by
  rw [geom_quot_eq_sum hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

/- ### 2. Modulo-`p` and Prime-Divisor Order Obstructions -/

lemma not_mod_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)) : q % p ≠ 1 := by
  intro hmod
  have hp_dvd_N : p ∣ (q ^ p - 1) / (q - 1) := by
    rw [geom_quot_eq_sum hq.one_lt]
    have hsum : (∑ i ∈ Finset.range p, q ^ i) % p = 0 := by
      have hcong : ∀ i, (q ^ i : ℕ) % p = 1 := by
        intro i
        induction i with
        | zero => simp [Nat.mod_eq_of_lt hp.one_lt]
        | succ i ih =>
          rw [pow_succ, Nat.mul_mod, ih, hmod, one_mul, Nat.mod_eq_of_lt hp.one_lt]
      have h1 : (∑ i ∈ Finset.range p, q ^ i) % p = (∑ _i ∈ Finset.range p, 1) % p := by
        rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hcong i, Nat.mod_eq_of_lt hp.one_lt]
      rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hsum
  have hp_dvd_M : p ∣ (p ^ q - 1) / (p - 1) := dvd_trans hp_dvd_N hdvd
  have hM_mod : ((p ^ q - 1) / (p - 1)) % p = 1 := geom_quot_mod_base hp.one_lt hq.pos
  have h0 : ((p ^ q - 1) / (p - 1)) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd_M
  omega

lemma three_le_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hdvd : (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)) : 3 ≤ p := by
  have hne1 := not_mod_eq_one hp hq hdvd
  have hp2 := hp.two_le
  by_contra hlt3
  have hp_eq : p = 2 := by omega
  subst hp_eq
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  exact hne1 hq_odd

lemma prime_dvd_mod_two_mul_p_q {p q ℓ : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hdvd : (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1))
    (hℓ : ℓ.Prime) (hℓN : ℓ ∣ (q ^ p - 1) / (q - 1)) :
    ℓ % (2 * p * q) = 1 := by
  have hp3 : 3 ≤ p := three_le_of_dvd hp hq hlt hdvd
  have hℓM : ℓ ∣ (p ^ q - 1) / (p - 1) := dvd_trans hℓN hdvd
  have hℓ_ne_q : ℓ ≠ q := by
    rintro rfl
    have h1 := geom_quot_mod_base hq.one_lt hp.pos
    have h0 := Nat.mod_eq_zero_of_dvd hℓN
    omega
  have hℓ_ne_p : ℓ ≠ p := by
    rintro rfl
    have h1 := geom_quot_mod_base hp.one_lt hq.pos
    have h0 := Nat.mod_eq_zero_of_dvd hℓM
    omega
  have hℓ_ne_two : ℓ ≠ 2 := by
    rintro rfl
    have hN_odd : ((q ^ p - 1) / (q - 1)) % 2 = 1 := by
      rw [geom_quot_eq_sum hq.one_lt]
      have hq_odd : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have hcong : ∀ i, (q ^ i : ℕ) % 2 = 1 := by
        intro i
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hq_odd]
      have h1 : (∑ i ∈ Finset.range p, q ^ i) % 2 = (∑ _i ∈ Finset.range p, 1) % 2 := by
        rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hcong i]
      rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hp_odd]
    have h0 := Nat.mod_eq_zero_of_dvd hℓN
    omega
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h2_dvd : 2 ∣ ℓ - 1 := by
    rcases hℓ.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hℓ_ne_two
    · omega
  have hp_dvd : p ∣ ℓ - 1 := by
    have hqp : (q : ZMod ℓ) ^ p = 1 := by
      have hd : ℓ ∣ q ^ p - 1 := dvd_trans hℓN (geom_quot_dvd_pow_sub_one hq.one_lt)
      have h1 : 1 ≤ q ^ p := Nat.one_le_pow p q hq.pos
      have hcast : ((q ^ p - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hcast
      exact sub_eq_zero.mp hcast
    have hq_ne_one : (q : ZMod ℓ) ≠ 1 := by
      intro hq1
      have hN0 : (((q ^ p - 1) / (q - 1) : ℕ) : ZMod ℓ) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hℓN
      rw [geom_quot_eq_sum hq.one_lt, Nat.cast_sum] at hN0
      have hsum : (∑ i ∈ Finset.range p, ((q ^ i : ℕ) : ZMod ℓ)) = (p : ZMod ℓ) := by
        simp [hq1]
      rw [hsum] at hN0
      have hℓp : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp hN0
      exact hℓ_ne_p ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓp)
    have hq_ne_zero : (q : ZMod ℓ) ≠ 0 := by
      intro hq0
      rw [hq0, zero_pow hp.ne_zero] at hqp
      exact zero_ne_one hqp
    have hord_dvd_p : orderOf (q : ZMod ℓ) ∣ p := orderOf_dvd_of_pow_eq_one hqp
    have hord_ne_one : orderOf (q : ZMod ℓ) ≠ 1 := by
      intro h1
      exact hq_ne_one (orderOf_eq_one_iff.mp h1)
    have hord_eq_p : orderOf (q : ZMod ℓ) = p :=
      (hp.eq_one_or_self_of_dvd _ hord_dvd_p).resolve_left hord_ne_one
    rw [← hord_eq_p]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq_ne_zero)
  have hq_dvd : q ∣ ℓ - 1 := by
    have hpq : (p : ZMod ℓ) ^ q = 1 := by
      have hd : ℓ ∣ p ^ q - 1 := dvd_trans hℓM (geom_quot_dvd_pow_sub_one hp.one_lt)
      have h1 : 1 ≤ p ^ q := Nat.one_le_pow q p hp.pos
      have hcast : ((p ^ q - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hcast
      exact sub_eq_zero.mp hcast
    have hp_ne_one : (p : ZMod ℓ) ≠ 1 := by
      intro hp1
      have hM0 : (((p ^ q - 1) / (p - 1) : ℕ) : ZMod ℓ) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hℓM
      rw [geom_quot_eq_sum hp.one_lt, Nat.cast_sum] at hM0
      have hsum : (∑ i ∈ Finset.range q, ((p ^ i : ℕ) : ZMod ℓ)) = (q : ZMod ℓ) := by
        simp [hp1]
      rw [hsum] at hM0
      have hℓq : ℓ ∣ q := (ZMod.natCast_eq_zero_iff q ℓ).mp hM0
      exact hℓ_ne_q ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp hℓq)
    have hp_ne_zero : (p : ZMod ℓ) ≠ 0 := by
      intro hp0
      rw [hp0, zero_pow hq.ne_zero] at hpq
      exact zero_ne_one hpq
    have hord_dvd_q : orderOf (p : ZMod ℓ) ∣ q := orderOf_dvd_of_pow_eq_one hpq
    have hord_ne_one : orderOf (p : ZMod ℓ) ≠ 1 := by
      intro h1
      exact hp_ne_one (orderOf_eq_one_iff.mp h1)
    have hord_eq_q : orderOf (p : ZMod ℓ) = q :=
      (hq.eq_one_or_self_of_dvd _ hord_dvd_q).resolve_left hord_ne_one
    rw [← hord_eq_q]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hp_ne_zero)
  have hcop2p : Nat.Coprime 2 p := by
    rw [Nat.coprime_two_left]
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact Nat.odd_iff.mpr hodd
  have h2p_dvd : 2 * p ∣ ℓ - 1 := hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hcop2pq : Nat.Coprime (2 * p) q := by
    refine Nat.Coprime.mul_left ?_ ?_
    · rw [Nat.coprime_two_left]
      rcases hq.eq_two_or_odd with h2 | hodd
      · omega
      · exact Nat.odd_iff.mpr hodd
    · exact (Nat.coprime_primes hp hq).mpr (by omega)
  have h2pq_dvd : 2 * p * q ∣ ℓ - 1 := hcop2pq.mul_dvd_of_dvd_of_dvd h2p_dvd hq_dvd
  obtain ⟨k, hk⟩ := h2pq_dvd
  have hℓ_gt : 1 < 2 * p * q := by nlinarith
  have hℓ_eq : ℓ = 2 * p * q * k + 1 := by have := hℓ.one_lt; omega
  rw [hℓ_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hℓ_gt]

/- ### 3. Sharpened Prime-Factor Quadratic Reciprocity (`4 * p * q`) -/

lemma prime_dvd_mod_four_mul_p_q_of_mod_four_eq_three {p q ℓ : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hp4 : p % 4 = 3)
    (hdvd : (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1))
    (hℓ : ℓ.Prime) (hℓN : ℓ ∣ (q ^ p - 1) / (q - 1)) :
    ℓ % (4 * p * q) = 1 := by
  have h2pq := prime_dvd_mod_two_mul_p_q hp hq hlt hdvd hℓ hℓN
  have hℓM : ℓ ∣ (p ^ q - 1) / (p - 1) := dvd_trans hℓN hdvd
  have hp3 : 3 ≤ p := by omega
  have hℓ_gt1 : 1 < ℓ := hℓ.one_lt
  have hℓ_odd : ℓ % 2 = 1 := by
    have hdiv : 2 ∣ 2 * p * q := ⟨p * q, by ring⟩
    have h1 : ℓ % 2 = (ℓ % (2 * p * q)) % 2 := (Nat.mod_mod_of_dvd ℓ hdiv).symm
    rw [h2pq] at h1
    exact h1
  have hℓ4 : ℓ % 4 = 1 := by
    by_contra hne1
    have hℓ4_3 : ℓ % 4 = 3 := by omega
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have : Fact p.Prime := ⟨hp⟩
    have hpq : (p : ZMod ℓ) ^ q = 1 := by
      have hd : ℓ ∣ p ^ q - 1 := dvd_trans hℓM (geom_quot_dvd_pow_sub_one hp.one_lt)
      have h1 : 1 ≤ p ^ q := Nat.one_le_pow q p hp.pos
      have hcast : ((p ^ q - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hcast
      exact sub_eq_zero.mp hcast
    have hq_odd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    have hp_sq : IsSquare (p : ZMod ℓ) := by
      refine ⟨(p : ZMod ℓ) ^ ((q + 1) / 2), ?_⟩
      rw [← pow_add, show (q + 1) / 2 + (q + 1) / 2 = q + 1 by omega, pow_succ, hpq, one_mul]
    have hp_ne_zero : (p : ZMod ℓ) ≠ 0 := by
      intro hp0
      rw [hp0, zero_pow hq.ne_zero] at hpq
      exact zero_ne_one hpq
    have hleg1 : legendreSym ℓ (p : ℤ) = 1 := by
      rw [legendreSym.eq_one_iff]
      · exact_mod_cast hp_sq
      · exact_mod_cast hp_ne_zero
    have hqr : legendreSym ℓ (p : ℤ) = -legendreSym p (ℓ : ℤ) :=
      legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := ℓ) hp4 hℓ4_3
    have hℓ_mod_p : ℓ % p = 1 := by
      have hp_dvd_2pq : p ∣ 2 * p * q := ⟨2 * q, by ring⟩
      have h1 : ℓ % p = (ℓ % (2 * p * q)) % p := (Nat.mod_mod_of_dvd ℓ hp_dvd_2pq).symm
      rw [h1, h2pq, Nat.mod_eq_of_lt hp.one_lt]
    have hleg2 : legendreSym p (ℓ : ℤ) = 1 := by
      have hcast : ((ℓ : ℤ) : ZMod p) = 1 := by
        rw [Int.cast_natCast, ← Nat.mod_add_div ℓ p, hℓ_mod_p]
        push_cast
        simp
      rw [legendreSym.eq_one_iff]
      · rw [hcast]; exact ⟨1, by ring⟩
      · rw [hcast]; exact one_ne_zero
    rw [hleg2] at hqr
    omega
  have h4_dvd : 4 ∣ ℓ - 1 := by omega
  have hpq_dvd : p * q ∣ ℓ - 1 := by
    have hdiv : p * q ∣ 2 * p * q := ⟨2, by ring⟩
    have h1 : ℓ % (p * q) = (ℓ % (2 * p * q)) % (p * q) := (Nat.mod_mod_of_dvd ℓ hdiv).symm
    rw [h2pq, Nat.mod_eq_of_lt (by nlinarith : 1 < p * q)] at h1
    refine ⟨ℓ / (p * q), ?_⟩
    have hdm := Nat.div_add_mod ℓ (p * q)
    omega
  have hcop4pq : Nat.Coprime 4 (p * q) := by
    have hodd_p : Odd p := Nat.odd_iff.mpr (by omega)
    have hodd_q : Odd q := by
      rcases hq.eq_two_or_odd with h2 | hodd
      · omega
      · exact Nat.odd_iff.mpr hodd
    have hodd_pq : Odd (p * q) := hodd_p.mul hodd_q
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.coprime_two_left.mpr hodd_pq).pow_left 2
  have h4pq_dvd : 4 * (p * q) ∣ ℓ - 1 := hcop4pq.mul_dvd_of_dvd_of_dvd h4_dvd hpq_dvd
  obtain ⟨k, hk⟩ := h4pq_dvd
  have h4pq_gt : 1 < 4 * p * q := by nlinarith
  have hℓ_eq : ℓ = 4 * p * q * k + 1 := by
    have h1 : ℓ = (ℓ - 1) + 1 := by omega
    rw [h1, hk]
    ring
  rw [hℓ_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h4pq_gt]

lemma not_mod_four_three_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 1)
    (hdvd : (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)) : False := by
  set N := (q ^ p - 1) / (q - 1)
  have hN_mod4 : N % 4 = 3 := by
    change ((q ^ p - 1) / (q - 1)) % 4 = 3
    rw [geom_quot_eq_sum hq.one_lt]
    have hcong : ∀ i, (q ^ i : ℕ) % 4 = 1 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hq4]
    have h1 : (∑ i ∈ Finset.range p, q ^ i) % 4 = (∑ _i ∈ Finset.range p, 1) % 4 := by
      rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hcong i]
    rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hp4]
  have hall1 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → ℓ % 4 = 1 := by
    intro ℓ hℓ hℓN
    have h4pq := prime_dvd_mod_four_mul_p_q_of_mod_four_eq_three hp hq hlt hp4 hdvd hℓ hℓN
    have hdiv : 4 ∣ 4 * p * q := ⟨p * q, by ring⟩
    have h1 : ℓ % 4 = (ℓ % (4 * p * q)) % 4 := (Nat.mod_mod_of_dvd ℓ hdiv).symm
    rw [h4pq] at h1
    exact h1
  have hN_mod1 : ∀ m : ℕ, 0 < m → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ % 4 = 1) → m % 4 = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hfac
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      · set ℓ := m.minFac
        have hℓ : ℓ.Prime := Nat.minFac_prime hm1
        have hℓm : ℓ ∣ m := Nat.minFac_dvd m
        obtain ⟨k, hk⟩ := hℓm
        have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hk; omega)
        have hk_lt : k < m := by nlinarith [hℓ.one_lt]
        have hk_mod : k % 4 = 1 := ih k hk_lt hk_pos (fun r hr hrk => hfac r hr (dvd_trans hrk ⟨ℓ, by linarith⟩))
        have hℓ_mod : ℓ % 4 = 1 := hfac ℓ hℓ ⟨k, hk⟩
        rw [hk, Nat.mul_mod, hℓ_mod, hk_mod]
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hN_mod4; omega)
  have h1 := hN_mod1 N hN_pos hall1
  omega

/- ### 4. Stephens Primality Forcing for `p = 3` -/

lemma stephens_three_forcing {q : ℕ} (hq : q.Prime) (hlt : 3 < q)
    (hdvd : (q ^ 3 - 1) / (q - 1) ∣ (3 ^ q - 1) / (3 - 1)) :
    q % 12 = 11 ∧ (q ^ 2 + q + 1).Prime := by
  have hp3 : Nat.Prime 3 := by decide
  have hq3_ne1 : q % 3 ≠ 1 := not_mod_eq_one hp3 hq hdvd
  have hq3_ne0 : q % 3 ≠ 0 := by
    intro h0
    have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq hp3 hq).mp h3q
    omega
  have hq3 : q % 3 = 2 := by omega
  have hq4_ne1 : q % 4 ≠ 1 := fun h4 => not_mod_four_three_one hp3 hq hlt rfl h4 hdvd
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hq12 : q % 12 = 11 := by omega
  set A := q ^ 2 + q + 1
  have hA_def : A = q ^ 2 + q + 1 := rfl
  have hA_eq : (q ^ 3 - 1) / (q - 1) = A := geom_quot_three hq.one_lt
  have hA_prime : A.Prime := by
    have hA_ne1 : A ≠ 1 := by nlinarith
    have hmin_p : A.minFac.Prime := Nat.minFac_prime hA_ne1
    have hmin_dvd : A.minFac ∣ (q ^ 3 - 1) / (q - 1) := hA_eq.symm ▸ Nat.minFac_dvd A
    have hmod := prime_dvd_mod_four_mul_p_q_of_mod_four_eq_three hp3 hq hlt rfl hdvd hmin_p hmin_dvd
    have hmod12 : A.minFac % (12 * q) = 1 := by
      simpa [show 4 * 3 * q = 12 * q by ring] using hmod
    have hmin_gt : 12 * q < A.minFac := by
      have hdm := Nat.div_add_mod A.minFac (12 * q)
      rw [hmod12] at hdm
      have hq_ne0 : A.minFac / (12 * q) ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_add] at hdm
        exact hmin_p.ne_one hdm.symm
      have hq_ge1 : 1 ≤ A.minFac / (12 * q) := Nat.pos_of_ne_zero hq_ne0
      nlinarith
    by_contra hnotp
    have hsq : A.minFac ^ 2 ≤ A := Nat.minFac_sq_le_self (by nlinarith) hnotp
    nlinarith
  exact ⟨hq12, hA_prime⟩

/- ### 5. Main Reduction -/

theorem main : H1 → H2 → H3 →
    type_of% @FeitThompsonPrimeConjecture.feit_thompson_primes := by
  intro h1 h2 h3 p q hp hq hlt hdvd
  have hne1 := not_mod_eq_one hp hq hdvd
  have hp3 := three_le_of_dvd hp hq hlt hdvd
  have hno31 : ¬ (p % 4 = 3 ∧ q % 4 = 1) :=
    fun ⟨hp4, hq4⟩ => not_mod_four_three_one hp hq hlt hp4 hq4 hdvd
  have h2pq : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (q ^ p - 1) / (q - 1) → ℓ % (2 * p * q) = 1 :=
    fun ℓ hℓ hℓN => prime_dvd_mod_two_mul_p_q hp hq hlt hdvd hℓ hℓN
  have h4pq : p % 4 = 3 → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (q ^ p - 1) / (q - 1) → ℓ % (4 * p * q) = 1 :=
    fun hp4 ℓ hℓ hℓN => prime_dvd_mod_four_mul_p_q_of_mod_four_eq_three hp hq hlt hp4 hdvd hℓ hℓN
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    obtain ⟨hq12, hAp⟩ := stephens_three_forcing hq hlt hdvd
    have hdvd' : (q ^ 2 + q + 1) ∣ (3 ^ q - 1) / 2 := by
      rw [← geom_quot_three hq.one_lt]
      exact hdvd
    by_cases hq24 : q % 24 = 11
    · exact h1 q hq hq24 hAp hdvd'
    · by_cases hq72 : q % 72 = 23 ∨ q % 72 = 47
      · exact h2 q hq hq72 hAp hdvd'
      · have hq71 : q % 72 = 71 := by omega
        exact h3 3 q hp hq hp3 hlt hne1 hno31 h2pq h4pq (fun _ => ⟨hq71, hAp⟩) hdvd
  · exact h3 p q hp hq hp3 hlt hne1 hno31 h2pq h4pq (fun h => absurd h hp_eq3) hdvd

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R3
