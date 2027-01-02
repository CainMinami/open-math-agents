import OMAReductions.R_oeis_a365078_R1
import Mathlib

/-!
# A365078. A sieve with one mark per external prime

Source: https://oeis.org/A365078 (Alain Rocchelli).
Credit: @ckpxgfnksd-max. Statement by @bear20252026, even-index
branch by @adavidzh in https://github.com/lefttosolve2/open-math-agents/pull/422919.

Write P for the primorial through p. Keep odd divisors d below 2p for
which P/d + 1 is coprime to d. Any prime factor of P/d + 1 must then
exceed p. Such a prime r can strike out only one of these divisors:
the odd lift of -P modulo r to (0,2r). We use a strike only up to the
square root of the corresponding candidate. H1 proves this rule.
The open count H2 concerns the image of the marks, ignoring repetitions.

We restrict the search for a witness, not the definition of goodDiv.
In particular d = P always gives quotient plus one equal to two.
The gcd filter can discard a prime witness (n = 2, d = 3), but it
keeps d = 1 there. Only a sufficient count is sought.
-/

namespace OMA.R_oeis_a365078_R1_H1_R1
open OMA.S_oeis_a365078 Finset

private lemma small_prime {r n : ℕ} (hn : 1 ≤ n) (hr : r.Prime)
    (le : r ≤ nthPrime n) : r ∣ primorialFun n := by
  let k := Nat.count Nat.Prime r
  have eq : Nat.nth Nat.Prime k = r := Nat.nth_count (p := Nat.Prime) hr
  have bound : k ≤ n-1 := by
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_iff_le.mp
    exact eq.le.trans le
  have mem : k+1 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
  have sub : nthPrime (k+1) = r := eq
  have h : nthPrime (k+1) ∣ primorialFun n := dvd_prod_of_mem nthPrime mem
  rwa [sub] at h

private lemma lift_odd {P d r : ℕ} (hr : r.Prime) (big : 2 < r)
    (odd : d % 2 = 1) (lt : d < 2*r) (div : r ∣ P+d) :
    (if (r - P%r)%2 = 1 then r - P%r else 2*r - P%r) = d := by
  have e := Nat.mod_add_div P r
  have rem := Nat.mod_lt P hr.pos
  have hit := Nat.dvd_sub div (dvd_mul_right r (P/r))
  rw [show P+d-r*(P/r) = P%r+d by omega] at hit
  obtain ⟨k,hk⟩ := hit
  have low : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, mul_zero] at hk
    omega
  have high : k < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left r h
    omega
  have := hr.eq_two_or_odd.resolve_left (by omega)
  interval_cases k <;> norm_num at hk <;> split <;> omega

/-- Every composite candidate surviving the gcd test receives a mark. -/
def H1 : Prop := ∀ n d : ℕ, 1 ≤ n →
  let P := primorialFun n
  let p := nthPrime n
  d < 2*p → d%2 = 1 → d ∣ P → Nat.gcd d (P/d+1) = 1 →
  ¬ (P/d+1).Prime →
  ∃ r : ℕ, r.Prime ∧ p < r ∧ r^2 ≤ P/d+1 ∧
    (if (r - P%r)%2 = 1 then r - P%r else 2*r - P%r) = d

theorem mark : H1 := by
  intro n d hn P p lt odd hd cop comp
  have pp : 2 ≤ p := (Nat.prime_nth_prime (n-1)).two_le
  have pos : 0 < P := prod_pos fun i _ => (Nat.prime_nth_prime (i-1)).pos
  have qp : 0 < P/d := Nat.div_pos (Nat.le_of_dvd pos hd) (by omega)
  let r := (P/d+1).minFac
  have prime : r.Prime := Nat.minFac_prime (by omega)
  have hits : r ∣ P/d+1 := Nat.minFac_dvd _
  have mul := Nat.mul_div_cancel' hd
  have ext : p < r := by
    by_contra! le
    have sub : r ∣ P := small_prime hn prime le
    rw [← mul] at sub
    rcases prime.dvd_mul.mp sub with bad | bad
    · have h := Nat.dvd_gcd bad hits
      rw [cop] at h
      exact prime.ne_one (Nat.eq_one_of_dvd_one h)
    · have h := Nat.dvd_sub hits bad
      rw [Nat.add_sub_cancel_left] at h
      exact prime.ne_one (Nat.eq_one_of_dvd_one h)
  refine ⟨r, prime, ext, Nat.minFac_sq_le_self (by omega) comp,
    lift_odd prime (by omega) odd (by omega) ?_⟩
  rw [show P+d = d*(P/d+1) by rw [mul_add, mul_one, mul]]
  exact dvd_mul_of_dvd_right hits d

/-- There are fewer distinct marks landing in the candidate set than candidates. -/
def H2 : Prop := ∀ n : ℕ, n%2 = 0 → 1 ≤ n →
  let P := primorialFun n
  let p := nthPrime n
  let A := (range (2*p)).filter fun d => d%2 = 1 ∧ d ∣ P ∧ Nat.gcd d (P/d+1) = 1
  let f := fun r => if (r - P%r)%2 = 1 then r - P%r else 2*r - P%r
  let B := (Ioc p (P+1).sqrt).filter fun r => r.Prime ∧ r^2 ≤ P / f r + 1
  (A ∩ B.image f).card < A.card

theorem main : H1 → H2 → OMA.R_oeis_a365078_R1.H1 := by
  classical
  intro strike count n even hn existsGood
  have bound := count n even hn
  dsimp only at bound
  unfold a365078
  rw [dif_pos existsGood]
  by_contra! fail
  apply (not_le_of_gt bound)
  apply card_le_card
  intro d mem
  refine mem_inter.mpr ⟨mem, ?_⟩
  obtain ⟨m, odd, hd, cop⟩ := mem_filter.mp mem
  have lt := mem_range.mp m
  have comp : ¬ (primorialFun n/d+1).Prime :=
    fun h => (not_le_of_gt lt) (fail.trans (Nat.find_min' existsGood ⟨hd,h⟩))
  obtain ⟨r,prime,ext,sq,eq⟩ := strike n d hn lt odd hd cop comp
  refine mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_Ioc.mpr ⟨ext, ?_⟩, prime, ?_⟩, eq⟩
  · apply Nat.le_sqrt.mpr
    rw [← pow_two]
    exact sq.trans (Nat.succ_le_succ (Nat.div_le_self _ _))
  · rw [eq]
    exact sq

end OMA.R_oeis_a365078_R1_H1_R1
