import OMAStatements.S_oeis_a331506

-- Credit: @djinyus
-- Source: https://oeis.org/A331506
/-!
Organize Sun's first conjecture by the odd prime divisors of p-1.
When there are none and p>3, reciprocity shows that 3 = F(4) works.
When (p-1)/2 is prime, it suffices to find a Fibonacci nonsquare
strictly between 1 and p-1. Only the remaining primes require a
simultaneous test for odd prime divisors of the group order.
-/
namespace OMA.R_oeis_a331506_R2

theorem criterion {p g : ℕ} [Fact p.Prime] (large : 3 < p) (pos : 0 < g) (lt : g < p)
    (ns : ¬ IsSquare (g : ZMod p))
    (odd : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p-1 → (g : ZMod p)^((p-1)/q) ≠ 1) :
    IsPrimitiveRoot (g : ZMod p) (p-1) := by
  have hp : p.Prime := Fact.out
  have nz : (g : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt pos lt
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one nz)
  intro q hq hdiv
  by_cases e : q = 2
  · subst q
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    rw [show (p-1)/2 = p/2 by omega]
    exact mt (ZMod.euler_criterion p nz).mpr ns
  · exact odd q hq e hdiv

theorem three {p : ℕ} [Fact p.Prime] (large : 3 < p)
    (only : ∀ q : ℕ, q.Prime → q ∣ p-1 → q = 2) :
    IsPrimitiveRoot ((3 : ℕ) : ZMod p) (p-1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have e := only q hq (dvd_trans hdiv (show k ∣ p-1 from ⟨2, by omega⟩))
  subst q
  have four : p % 4 = 1 := by omega
  have nd : ¬ 3 ∣ p := (Nat.prime_def_lt'.mp hp).2 3 (by decide) large
  have nd' : ¬ 3 ∣ p-1 := fun h => (by decide : (3:ℕ) ≠ 2) (only 3 Nat.prime_three h)
  have rem : p % 3 = 2 := by omega
  apply criterion large (by decide) large
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := 3) four (by decide),
        ← ZMod.natCast_mod p 3, rem]
    rintro ⟨a,ha⟩
    fin_cases a <;> revert ha <;> decide
  · exact fun q hq ne hd => False.elim (ne (only q hq hd))

theorem half {p g : ℕ} [Fact p.Prime] (large : 3 < p) (prime : ((p-1)/2).Prime)
    (lo : 1 < g) (hi : g+1 < p) (ns : ¬ IsSquare (g : ZMod p)) :
    IsPrimitiveRoot (g : ZMod p) (p-1) := by
  apply criterion large (by omega) (by omega) ns
  intro q hq ne hd
  have hp : p.Prime := Fact.out
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have eq : p-1 = 2 * ((p-1)/2) := by omega
  have dq : q ∣ 2 * ((p-1)/2) := eq ▸ hd
  have qq : q = (p-1)/2 := by
    rcases hq.dvd_mul.mp dq with d|d
    · exact False.elim (ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))
    · exact (Nat.prime_dvd_prime_iff_eq hq prime).mp d
  have div : (p-1)/q = 2 := by
    have v : p-1 = 2*q := by omega
    rw [v, Nat.mul_div_cancel _ hq.pos]
  rw [div]
  intro e
  rcases sq_eq_one_iff.mp e with a|a
  · have t := congrArg ZMod.val a
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega)] at t
    omega
  · have t : ((g+1 : ℕ) : ZMod p) = 0 := by push_cast; rw [a, neg_add_cancel]
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hi) ((ZMod.natCast_eq_zero_iff _ _).mp t)

-- A single Fibonacci quadratic nonresidue for primes with prime half-order.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ((p-1)/2).Prime →
    ∃ k : ℕ, 1 < Nat.fib k ∧ Nat.fib k + 1 < p ∧ ¬ IsSquare (Nat.fib k : ZMod p)

-- Composite half-order with at least one odd prime divisor.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ¬ ((p-1)/2).Prime →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p-1) →
    ∃ k m : ℕ, let g := Nat.fib k * Nat.fib m
               0 < g ∧ g < p ∧ ¬ IsSquare (g : ZMod p) ∧
               ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p-1 → (g : ZMod p)^((p-1)/q) ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331506.main := by
  intro h1 h2 p hp
  have : Fact p.Prime := ⟨hp⟩
  have := hp.two_le
  by_cases large : 3 < p
  · by_cases odd : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p-1
    · by_cases prime : ((p-1)/2).Prime
      · obtain ⟨k,lo,hi,ns⟩ := h1 p hp large prime
        refine ⟨k,1,?_,?_⟩
        · simpa using (show Nat.fib k < p by omega)
        · simpa using half large prime lo hi ns
      · obtain ⟨k,m,pos,lt,ns,avoid⟩ := h2 p hp large prime odd
        exact ⟨k,m,lt,criterion large pos lt ns avoid⟩
    · have only : ∀ q : ℕ, q.Prime → q ∣ p-1 → q = 2 :=
        fun q hq d => Classical.byContradiction fun ne => odd ⟨q,hq,ne,d⟩
      refine ⟨4,1,?_,?_⟩
      · exact large
      · exact three large only
  · interval_cases p
    · exact ⟨1,1,by decide,by norm_num [IsPrimitiveRoot.one_right_iff]⟩
    · refine ⟨3,1,by decide,?_⟩
      change IsPrimitiveRoot ((2 : ℕ) : ZMod 3) 2
      rw [IsPrimitiveRoot.iff_orderOf]
      exact orderOf_eq_prime (by decide +revert) (by decide +revert)

end OMA.R_oeis_a331506_R2
