import OMAStatements.S_oeis_a241476

-- Credit: @djinyus
-- Source: https://oeis.org/A241476 and https://oeis.org/A239957
-- The order lemmas are reused from https://oeis.org/A331506 (PR #433551).
/-!
Fermat primes above 5 have primitive root 5. For primes p with
(p-1)/2 prime, either 2 or 5 works outside the class 39 modulo 40.
In the remaining class one need only find a nonsquare of the prescribed
shape away from the endpoints. All squares are taken in the integers
before reducing modulo p.
-/
namespace OMA.R_oeis_a241476_R2
open OMA.S_oeis_a241476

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

theorem five_ns {p : ℕ} [Fact p.Prime] (large : 3 < p) (h : p%5 = 2 ∨ p%5 = 3) :
    ¬ IsSquare ((5:ℕ) : ZMod p) := by
  have small : ¬ IsSquare ((2:ℕ) : ZMod 5) ∧ ¬ IsSquare ((3:ℕ) : ZMod 5) := by
    constructor <;> rintro ⟨a,ha⟩ <;> fin_cases a <;> revert ha <;> decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
    (by decide) (by omega), ← ZMod.natCast_mod p 5]
  rcases h with h | h
  · rw [h]; exact small.1
  · rw [h]; exact small.2

theorem fermat {p : ℕ} [Fact p.Prime] (large : 5 < p) (shape : ∃ n : ℕ, p = 2^n+1) :
    IsPrimitiveRootMod 5 p := by
  obtain ⟨n,hn⟩ := shape
  have hp : p.Prime := Fact.out
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn; omega
  obtain ⟨t,ht⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) hn0 (hn ▸ hp)
  have size : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> norm_num at ht <;> subst n <;> norm_num at hn <;> omega
  have dv : 4 ∣ n := by
    rw [ht]
    exact pow_dvd_pow 2 size
  have res : p%5 = 2 := by
    obtain ⟨r,hr⟩ := dv
    have e := (show 2^4 ≡ 1 [MOD 5] by decide).pow r
    rw [one_pow] at e
    rw [hn, hr, pow_mul]
    exact e.add_right 1
  apply IsPrimitiveRoot.iff_orderOf.mp
  apply criterion (by omega) (by decide) large (five_ns (by omega) (.inl res))
  intro q hq ne hd
  rw [hn, Nat.add_sub_cancel] at hd
  exact False.elim (ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)))

-- The outstanding residue class with prime half-order.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ((p-1)/2).Prime → p%40 = 39 →
    ∃ k : ℕ, 1 < k^2+1 ∧ k^2+2 < p ∧ ¬ IsSquare ((k^2+1 : ℕ) : ZMod p)

-- Only composite half-orders outside the Fermat family.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → ¬ (∃ n : ℕ, p = 2^n+1) → ¬ ((p-1)/2).Prime →
    ∃ k : ℕ, let g := k^2+1
             g < p ∧ ¬ IsSquare (g : ZMod p) ∧
             ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p-1 → (g : ZMod p)^((p-1)/q) ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241476.main := by
  intro small other p hp
  have : Fact p.Prime := ⟨hp⟩
  have minp := hp.two_le
  by_cases large : 3 < p
  · obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    by_cases prime : ((p-1)/2).Prime
    · by_cases two : IsSquare (2 : ZMod p)
      · have row := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mp two
        have h7 : p%8 = 7 := by
          have := prime.eq_two_or_odd
          omega
        have big : 5 < p := by omega
        by_cases f : p%5 = 2 ∨ p%5 = 3
        · exact ⟨2,big,IsPrimitiveRoot.iff_orderOf.mp
            (half large prime (by decide : 1 < 5) (by omega) (five_ns large f))⟩
        have nd : ¬ 5 ∣ p := (Nat.prime_def_lt'.mp hp).2 5 (by decide) big
        have no : ¬ 5 ∣ (p-1)/2 := by
          intro d
          have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp d
          omega
        obtain ⟨k,lo,hi,ns⟩ := small p hp prime (by omega)
        exact ⟨k,by omega,IsPrimitiveRoot.iff_orderOf.mp (half large prime lo hi ns)⟩
      · have ns : ¬ IsSquare ((2:ℕ) : ZMod p) := by simpa using two
        exact ⟨1,by norm_num; omega,IsPrimitiveRoot.iff_orderOf.mp
          (half large prime (by decide : 1 < 2) (by omega) ns)⟩
    · have big : 5 < p := by
        by_contra! h
        have e : p = 5 := by omega
        rw [e] at prime
        exact prime (by decide)
      by_cases sh : ∃ n : ℕ, p = 2^n+1
      · exact ⟨2,big,fermat big sh⟩
      · obtain ⟨k,lt,ns,avoid⟩ := other p hp big sh prime
        exact ⟨k,lt,IsPrimitiveRoot.iff_orderOf.mp (criterion large (by omega) lt ns avoid)⟩
  · interval_cases p
    · exact ⟨0,by decide,by norm_num [IsPrimitiveRootMod]⟩
    · refine ⟨1,by decide,?_⟩
      change orderOf ((2 : ℕ) : ZMod 3) = 2
      exact orderOf_eq_prime (by decide +revert) (by decide +revert)

end OMA.R_oeis_a241476_R2
