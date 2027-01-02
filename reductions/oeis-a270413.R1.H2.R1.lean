import OMAReductions.R_oeis_a270413_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A270413
-- Source: https://github.com/PythonProgrammer77/open-math-agents/blob/81dcc407079348af8c483934fbdcd5a986ce3d24/proofs/oeis-a270413.R1.H1.lean
-- Reuses my prime-divisor-sum classification from the companion H1 proof.

/-!
# Restrictions on repeated prime divisor sums

In the odd-prime step of A270413, a collision gives prime bases q < r
and odd prime lengths s > t. Put a = (s-1)/2 and write P for the
common prime. We use the equality

  q (q^a)^2 = (q-1) (r + ... + r^(t-1)) + q.

* For t = 3, primality of r forces r = q^a+1, giving P = 31.
* For t = 5, comparing squares modulo r² fixes a root up to sign.
  Strict bounds leave two quotients. One contradicts q not dividing r,
  and the other puts an odd integer strictly between consecutive odds.
* For t = 7, take X = 8 q² q^a. We obtain
  X = (8q²-4q+d)r³ + eY, where e is a sign and
  Y = (3q²-2q-1)r²+4q(q-1)r+8q². Estimates for the square root force
  r < 32q³. For q below 729 a kernel-checked table brackets the value
  strictly between consecutive polynomial values. For larger q,
  the root estimates rule out the middle range. In the remaining
  range d is small. We reduce the identity modulo q² and use the fact
  that r is a sixth root of unity modulo q to contradict the estimates.
* For all t at least five, s-1 = 2(t-1) would force
  (t-1)(r-q²) = q by the two endpoint bounds for a difference of powers.

The outstanding cases have t at least eleven. The two hypotheses
separate them at r = q², equivalently at s-1 = 2(t-1).
-/

namespace OMA.R_oeis_a270413_R1_H2_R1

open ArithmeticFunction Finset

/-- Primality of the divisor sum forces a prime-power input. -/
lemma powerInput (n : ℕ) (h : (sigma 1 n).Prime) :
    ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ n = q ^ k := by
  have high {a : ℕ} (ha : 1 < a) : 1 < sigma 1 a := by
    rw [sigma_one_apply]
    have m : a ∈ a.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
    exact ha.trans_le (single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) m)
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow q k hq hk => exact ⟨q, k, hq, hk, rfl⟩
  | zero => simp at h; exact (Nat.not_prime_zero h).elim
  | one => simp at h; exact (Nat.not_prime_one h).elim
  | coprime a b ha hb cop _ _ =>
    rw [isMultiplicative_sigma.map_mul_of_coprime cop, Nat.prime_mul_iff] at h
    exact (h.elim (fun e => (high hb).ne' e.2) (fun e => (high ha).ne' e.2)).elim

lemma increasing {q : ℕ} (hq : 0 < q) :
    StrictMono (fun s : ℕ => ∑ i ∈ range s, q ^ i) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [sum_range_succ]
  exact Nat.lt_add_of_pos_right (pow_pos hq _)

/-- A prime geometric sum must have prime length. -/
lemma primeLength {q s : ℕ} (hq : 1 < q) (hs : 2 ≤ s)
    (hp : (∑ i ∈ range s, q ^ i).Prime) : s.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨hs, ?_⟩
  intro k hk lt dv
  have div : ∑ i ∈ range k, q ^ i ∣ ∑ i ∈ range s, q ^ i := by
    apply Nat.dvd_of_mul_dvd_mul_right (show 0 < q - 1 by omega)
    rw [geom_sum_mul_of_one_le hq.le, geom_sum_mul_of_one_le hq.le]
    exact Nat.pow_sub_one_dvd_pow_sub_one q dv
  have strict := increasing (show 0 < q by omega)
  have more : 1 < ∑ i ∈ range k, q ^ i := by
    simpa using strict (show 1 < k by omega)
  exact (Nat.dvd_prime hp |>.mp div).elim more.ne' (strict lt).ne

/-- Each representation supplies two divisors of p - 1, the base and
the length. The length is the multiplicative order of the base modulo p. -/
lemma restrictions {q p s : ℕ} (hq : q.Prime) (hp : p.Prime) (hs : s.Prime)
    (eq : p = ∑ i ∈ range s, q ^ i) :
    q < p ∧ q ∣ p - 1 ∧ s ∣ p - 1 := by
  have less : q < p := by
    have t := (increasing hq.pos).monotone hs.two_le
    rw [eq]
    refine lt_of_lt_of_le ?_ t
    simp [sum_range_succ]
  have div : q ∣ p - 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne_zero
    rw [eq, hk, sum_range_succ', pow_zero, Nat.add_sub_cancel]
    apply dvd_sum
    intro i _
    rw [pow_succ]
    exact dvd_mul_left _ _
  have : Fact p.Prime := ⟨hp⟩
  have ne : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq.pos less
  have notOne : (q : ZMod p) ≠ 1 := by
    intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt less] at e
    exact hq.ne_one e
  have unity : (q : ZMod p) ^ s = 1 := by
    have t := geom_sum_mul_of_one_le hq.one_lt.le s
    rw [← eq] at t
    have e : q ^ s = p * (q - 1) + 1 := by
      have : 0 < q ^ s := pow_pos hq.pos _
      omega
    rw [← Nat.cast_pow, e]
    simp
  have ord : orderOf (q : ZMod p) = s :=
    ((Nat.dvd_prime hs).mp (orderOf_dvd_of_pow_eq_one unity)).resolve_left
      (fun h => notOne (orderOf_eq_one_iff.mp h))
  exact ⟨less, div, ord ▸ ZMod.orderOf_dvd_card_sub_one ne⟩

/-- A structural condition for both branches of the reduction. -/
lemma primeSum {n p : ℕ} (hp : p.Prime) (h : ∑ d ∈ n.divisors, d = p) :
    ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ n = q ^ (s - 1) ∧
      p = (∑ i ∈ range s, q ^ i) ∧ q < p ∧ q ∣ p - 1 ∧ s ∣ p - 1 := by
  rw [← sigma_one_apply] at h
  obtain ⟨q, k, hq, hk, rfl⟩ := powerInput n (h.symm ▸ hp)
  rw [sigma_one_apply_prime_pow hq] at h
  have hs := primeLength hq.one_lt (show 2 ≤ k + 1 by omega) (h.symm ▸ hp)
  exact ⟨q, k + 1, hq, hs, rfl, h.symm, restrictions hq hp hs h.symm⟩
lemma baseStrict {q r s : ℕ} (h : q < r) (hs : 2 ≤ s) :
    (∑ i ∈ range s, q ^ i) < ∑ i ∈ range s, r ^ i := by
  refine sum_lt_sum (fun i _ => Nat.pow_le_pow_left h.le i) ⟨1, mem_range.mpr hs, ?_⟩
  simpa using h

/-- A length-two representation would give p = 3, for which every
representation has base two and length two. -/
lemma noTwo {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (e : p = ∑ i ∈ range s, q ^ i) (a : r < p) (diff : q ≠ r) :
    s ≠ 2 := by
  intro h
  subst s
  simp [sum_range_succ] at e
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  have := hq.two_le
  have := hr.two_le
  omega

/-- In a collision the lengths are distinct, since at fixed length the
sum is strictly increasing in the base. Both lengths are odd primes.
In particular twice their product divides p - 1. -/
lemma collision {m n p : ℕ} (hp : p.Prime) (ne : m ≠ n)
    (hm : ∑ d ∈ m.divisors, d = p) (hn : ∑ d ∈ n.divisors, d = p) :
    ∃ q r s t : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ s.Prime ∧ t.Prime ∧
      Odd s ∧ Odd t ∧ s ≠ t ∧ m = q ^ (s - 1) ∧ n = r ^ (t - 1) ∧
      p = (∑ i ∈ range s, q ^ i) ∧ p = (∑ i ∈ range t, r ^ i) ∧
      q * r ∣ p - 1 ∧ 2 * (s * t) ∣ p - 1 := by
  obtain ⟨q, s, hq, hs, a, e, qp, dq, ds⟩ := primeSum hp hm
  obtain ⟨r, t, hr, ht, b, f, rp, dr, dt⟩ := primeSum hp hn
  have qr : q ≠ r := by
    rintro rfl
    have st : s = t := (increasing hq.pos).injective (e.symm.trans f)
    exact ne (a.trans (st.symm ▸ b.symm))
  have st : s ≠ t := by
    rintro rfl
    rcases lt_or_gt_of_ne qr with lt | lt
    · exact (baseStrict lt hs.two_le).ne (e.symm.trans f)
    · exact (baseStrict lt hs.two_le).ne (f.symm.trans e)
  have os := hs.eq_two_or_odd'.resolve_left (noTwo hp hq hr e rp qr)
  have ot := ht.eq_two_or_odd'.resolve_left (noTwo hp hr hq f qp qr.symm)
  have d2 : 2 ∣ p - 1 := by
    have h := hp.eq_two_or_odd
    have := hq.two_le
    omega
  exact ⟨q, r, s, t, hq, hr, qr, hs, ht, os, ot, st, a, b, e, f,
    ((Nat.coprime_primes hq hr).mpr qr).mul_dvd_of_dvd_of_dvd dq dr,
    (os.mul ot).coprime_two_left.mul_dvd_of_dvd_of_dvd d2
      (((Nat.coprime_primes hs ht).mpr st).mul_dvd_of_dvd_of_dvd ds dt)⟩


/- The length-five case. Write q for the smaller base, r for the larger
one, and X for twice q times the middle power of q. A square identity
forces X modulo r² to be one of two roots, ±Y with Y = (q-1)r+2q.
We trap the two possible quotients by comparing squares. -/
section Five

lemma traps {q r X : ℤ} (hq : 2 ≤ q) (lt : q < r) (pos : 0 ≤ X)
    (sq : X^2 = 4*q*(q-1)*(r^4 + r^3 + r^2 + r) + 4*q^2) :
    let Y := (q-1)*r + 2*q
    (2*q-2)*r^2 < X-Y ∧ X-Y < (2*q-1)*r^2 ∧ X+Y < (2*q+1)*r^2 := by
  intro Y
  have rp : 0 < r := by omega
  have qp : 0 < q := by omega
  have r2 : 0 < r^2 := by positivity
  have y : 0 < Y := by
    dsimp [Y]
    have : 0 < q-1 := by omega
    positivity
  constructor
  · apply lt_sub_iff_add_lt.mpr
    apply lt_of_pow_lt_pow_left₀ 2 pos
    have a : 0 < 4*r^2 + 4*r - 5*q + 1 := by nlinarith
    have b := mul_pos (mul_pos (show 0 < q-1 by omega) a) r2
    dsimp [Y]
    linarith only [sq, b]
  constructor
  · apply sub_lt_iff_lt_add.mpr
    have : 0 < 2*q-1 := by omega
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have a : 0 < (r-q+1)^2 + 4*q^2 := by positivity
    have b := mul_pos a r2
    dsimp [Y]
    linarith only [sq, b]
  · apply add_lt_of_lt_sub_right
    have a : 0 < (2*q+1)*r^2 - Y := by
      have b := mul_le_mul_of_nonneg_left (show r ≤ r^2 by nlinarith)
        (show 0 ≤ 2*q+1 by omega)
      dsimp [Y]
      nlinarith
    apply lt_of_pow_lt_pow_left₀ 2 a.le
    have t : 0 ≤ r-q-1 := by omega
    have b : 0 < (8*q+1)*(r-q-1)^2 + (8*q^2+24*q+4)*(r-q-1) +
        4*q^2 + 16*q + 4 := by positivity
    have k := mul_pos b r2
    dsimp [Y]
    linarith only [sq, k]

/-- The only intermediate quotient left by the strict bounds would
require an odd integer strictly between two successive odd integers. -/
lemma noMiddle {q r : ℤ} (hq : 2 ≤ q) (lt : q < r) (odd : Odd r)
    (eq : r^2 - 2*(q-1)*(4*q-1)*r - (11*q^2-6*q-1) = 0) : False := by
  let A := 2*(q-1)*(4*q-1)
  let D := 11*q^2-6*q-1
  have rp : 0 < r := by omega
  have e : r * (r-A) = D := by dsimp [A, D]; linarith only [eq]
  have low : A + 1 < D := by
    dsimp [A, D]
    nlinarith
  have high : D < 3*A := by
    dsimp [A, D]
    nlinarith [mul_nonneg (show 0 ≤ q-2 by omega) (show 0 ≤ 13*q+2 by omega)]
  have ar : A < r := by
    by_contra! no
    have h := mul_nonpos_of_nonneg_of_nonpos rp.le (sub_nonpos.mpr no)
    omega
  have more : A+1 < r := by
    by_contra! no
    have h : r-A = 1 := by omega
    rw [h, mul_one] at e
    omega
  have less : r < A+3 := by
    by_contra! no
    have h := mul_le_mul_of_nonneg_left (show 3 ≤ r-A by omega) rp.le
    omega
  obtain ⟨j, hj⟩ := odd
  have a : A = 2*((q-1)*(4*q-1)) := by dsimp [A]; ring
  omega

lemma excludeFive {q r X : ℤ} (hq : 2 ≤ q) (lt : q < r) (prime : Prime r)
    (odd : Odd r) (rq : ¬ q ∣ r) (pos : 0 ≤ X) (dx : q ∣ X)
    (sq : X^2 = 4*q*(q-1)*(r^4 + r^3 + r^2 + r) + 4*q^2) : False := by
  let Y := (q-1)*r + 2*q
  have rp : 0 < r := by omega
  have r2 : 0 < r^2 := by positivity
  have split : r^2 ∣ (X-Y)*(X+Y) := by
    refine ⟨4*q*(q-1)*(r^2+r+1) - (q-1)^2, ?_⟩
    dsimp [Y]
    linarith only [sq]
  have two : ¬ r ∣ 2 := fun h => by
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h
    omega
  have cop : ¬ r ∣ Y := by
    intro dv
    have m : r ∣ 2*q := (dvd_add_right (dvd_mul_left r (q-1))).mp dv
    have le := Int.le_of_dvd (show 0 < q by omega) ((prime.dvd_or_dvd m).resolve_left two)
    omega
  obtain ⟨lower, upper, upper'⟩ := traps hq lt pos sq
  by_cases g : r ∣ X-Y
  · have h : ¬ r ∣ X+Y := by
      intro h
      have dv : r ∣ 2*Y := by
        rw [show 2*Y = (X+Y)-(X-Y) by ring]
        exact dvd_sub h g
      exact cop ((prime.dvd_or_dvd dv).resolve_left two)
    obtain ⟨k, e⟩ := prime.pow_dvd_of_dvd_mul_right 2 h split
    have a : 2*q-2 < k := by
      apply lt_of_mul_lt_mul_right _ r2.le
      linarith only [e, lower]
    have b : k < 2*q-1 := by
      apply lt_of_mul_lt_mul_right _ r2.le
      linarith only [e, upper]
    omega
  obtain ⟨k, e⟩ := prime.pow_dvd_of_dvd_mul_left 2 g split
  have a : 2*q-2 < k := by
    have y : 0 < Y := by
      have : 0 < q-1 := by omega
      have : 0 < q := by omega
      dsimp [Y]
      positivity
    apply lt_of_mul_lt_mul_right _ r2.le
    dsimp [Y] at y e
    linarith only [e, lower, y]
  have b : k < 2*q+1 := by
    apply lt_of_mul_lt_mul_right _ r2.le
    linarith only [e, upper']
  have kn : k ≠ 2*q := by
    intro kk
    obtain ⟨w, hw⟩ := dx
    apply rq
    refine ⟨w+r+2-2*r^2, ?_⟩
    rw [kk] at e
    dsimp [Y] at e
    linarith only [e, hw]
  have kk : k = 2*q-1 := by omega
  rw [kk] at e
  dsimp [Y] at e
  have val : X = (2*q-1)*r^2 - ((q-1)*r + 2*q) := by linarith only [e]
  rw [val] at sq
  apply noMiddle hq lt odd
  apply mul_left_cancel₀ r2.ne'
  linarith only [sq]

end Five

/-- In length three, r divides z-1 or z+1, where z is the middle
power of the smaller base. The size comparison forces r = z+1. -/
lemma threeCase {q r z : ℕ} (hq : 2 ≤ q) (hr : r.Prime)
    (lt : q < r) (big : q^2 ≤ z)
    (e : (q-1)*(r^2+r) + q = q*z^2) : r = 5 := by
  have qz : q < z := by nlinarith
  have pos : 0 < z := by omega
  have zr : z < r := by
    by_contra! le
    have m := Nat.mul_le_mul_left (q-1) (Nat.add_le_add (Nat.pow_le_pow_left le 2) le)
    have b : 0 < (z-q)*(z+1) := Nat.mul_pos (by omega) (by omega)
    have q' : q-1+1 = q := by omega
    have z' : z-q+q = z := by omega
    nlinarith only [m, e, b, congrArg (fun a => a*(z^2+z)) q',
      congrArg (fun a => a*(z+1)) z']
  have dvd : r ∣ q*((z-1)*(z+1)) := by
    have eq : q*((z-1)*(z+1)) = (q-1)*(r^2+r) := by
      have a : (z-1)*(z+1)+1 = z^2 := by
        nlinarith only [congrArg (fun a => a*(z+1)) (show z-1+1=z by omega)]
      nlinarith only [e, congrArg (fun x => q*x) a]
    rw [eq, show r^2+r=r*(r+1) by ring]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have d := (hr.dvd_mul.mp dvd).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) lt)
  have dd := (hr.dvd_mul.mp d).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have re : r = z+1 := by
    have := Nat.le_of_dvd (by omega) dd
    omega
  rw [re] at e
  have val : (q-1)*(z+2)+q = q*z := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < z+1 by omega)
    nlinarith only [e, congrArg (fun a => a*(z+1)) (show q-1+1=q by omega)]
  have eq : z+2 = 3*q := by
    nlinarith only [val, congrArg (fun a => a*(z+2)) (show q-1+1=q by omega)]
  have q2 : q = 2 := by nlinarith
  omega

/-- Passing from equality of repunits to a square of a prime power. -/
lemma squareForm {q r s t a : ℕ} (hq : 2 ≤ q) (sa : s = 2*a+1)
    (e : (∑ i ∈ range s, q ^ i) = ∑ i ∈ range t, r ^ i) :
    (q-1)*((∑ i ∈ range t, r ^ i)-1) + q = q*(q^a)^2 := by
  have prod := geom_sum_mul_of_one_le (show 1 ≤ q by omega) s
  have hp : 0 < q^s := pow_pos (by omega) _
  have hs : 1 ≤ ∑ i ∈ range s, q^i := by
    have m : 0 ∈ range s := mem_range.mpr (by omega)
    simpa using single_le_sum (f := fun i => q^i) (fun _ _ => Nat.zero_le _) m
  rw [← e]
  have plus : (∑ i ∈ range s, q^i) * (q-1) + 1 = q*(q^a)^2 := by
    rw [prod, Nat.sub_add_cancel (show 1 ≤ q^s from hp), sa, pow_succ', mul_comm 2 a, pow_mul]
  have m := congrArg (fun y => (q-1)*y) (Nat.sub_add_cancel hs)
  nlinarith only [plus, m, show q-1+1=q by omega]

lemma notFive {q r a : ℕ} (hq : q.Prime) (hr : r.Prime) (lt : q < r)
    (e : (q-1)*((∑ i ∈ range 5, r ^ i)-1) + q = q*(q^a)^2) : False := by
  have ht := hq.two_le
  have rodd := hr.eq_two_or_odd'.resolve_left (by omega)
  have odds : Odd (r : ℤ) := by exact_mod_cast rodd
  have div : ¬ (q : ℤ) ∣ (r : ℤ) := by
    rw [Int.ofNat_dvd, Nat.dvd_prime hr]
    omega
  have ep : (q-1)*(r^4+r^3+r^2+r)+q = q*(q^a)^2 := by
    rw [show ((∑ i ∈ range 5, r ^ i)-1) = r^4+r^3+r^2+r by
      simp only [sum_range_succ, sum_range_zero, pow_one, pow_zero]; omega] at e
    exact e
  have ei : (q:ℤ)*((r:ℤ)^4+(r:ℤ)^3+(r:ℤ)^2+(r:ℤ))+(q:ℤ) = (q:ℤ)*((q:ℤ)^a)^2+((r:ℤ)^4+(r:ℤ)^3+(r:ℤ)^2+(r:ℤ)) := by
    exact_mod_cast (show q*(r^4+r^3+r^2+r)+q = q*(q^a)^2+(r^4+r^3+r^2+r) by
      nlinarith only [ep, congrArg (fun y => y*(r^4+r^3+r^2+r)) (show q-1+1=q by omega)])
  refine excludeFive (X := 2*(q:ℤ)*(q:ℤ)^a) (by omega) (by omega)
    (Nat.prime_iff_prime_int.mp hr) odds div (by positivity)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) ?_
  linarith only [congrArg (fun x => 4*(q:ℤ)*x) ei]

section Double

/-- Integral versions of the two endpoint bounds for a difference of powers. -/
lemma endpoint {x y : ℤ} (hx : 0 < x) (xy : x ≤ y) (n : ℕ) :
    n * (y-x) * x^n ≤ x * (y^n - x^n) ∧
    y * (y^n - x^n) ≤ n * (y-x) * y^n := by
  have hy := hx.trans_le xy
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_left ih.1 hx.le
    have b := mul_le_mul_of_nonneg_left ih.2 hy.le
    have c := mul_nonneg (sub_nonneg.mpr xy)
      (sub_nonneg.mpr (pow_le_pow_left₀ hx.le xy n))
    rw [pow_succ, pow_succ]
    push_cast
    constructor
    · linarith only [a, mul_nonneg hx.le c]
    · linarith only [b, mul_nonneg hy.le c]

/-- If the longer sum has twice as many nonconstant terms, the
difference between the larger base and the square of the smaller
base must be q / n, an impossibility when q is prime and n is even. -/
lemma ratioSqueeze {q r V : ℤ} {n : ℕ} (hq : 2 ≤ q) (lt : q < r)
    (hn : 2 ≤ n) (pos : 0 < V) (size : r^n ≤ V)
    (a : q*((q^2)^n - 1) = (q-1)*V) (b : r*(r^n - 1) = (r-1)*V) :
    (n:ℤ)*(r-q^2) = q := by
  have qp : 0 < q := by omega
  have rp : 0 < r := by omega
  have diff : q*r*(r^n-(q^2)^n) = (r-q)*V := by
    linarith only [congrArg (fun u => r*u) a, congrArg (fun u => q*u) b]
  have qr : q^2 < r := by
    by_contra! h
    have neg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q*r by positivity)
      (sub_nonpos.mpr (pow_le_pow_left₀ rp.le h n))
    linarith only [neg, diff, mul_pos (sub_pos.mpr lt) pos]
  obtain ⟨lo, hi⟩ := endpoint (show 0 < q^2 by positivity) qr.le n
  let h := r-q^2
  let D := (n:ℤ)*h
  have hpos : 0 < h := sub_pos.mpr qr
  have q1 : 0 < q-1 := by omega
  have up : D * (r*(q-1)) < q^2*(r-q) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (q^2)^n by positivity)
    have z := mul_le_mul_of_nonneg_left lo (show 0 ≤ r*(q-1) by positivity)
    have y := congrArg (fun u => (q-1)*q*u) diff
    have k := congrArg (fun u => q*(r-q)*u) a
    dsimp only [D, h]
    linarith only [z, y, k, mul_pos (sq_pos_of_pos qp) (sub_pos.mpr lt)]
  have low : r-q ≤ D*q := by
    apply le_of_mul_le_mul_right _ (show 0 < r^n by positivity)
    have z := mul_le_mul_of_nonneg_left hi qp.le
    have k := mul_le_mul_of_nonneg_left size (sub_pos.mpr lt).le
    dsimp only [D, h]
    linarith only [diff, z, k]
  have loD : q ≤ D := by
    by_contra! no
    have le : D ≤ q-1 := by omega
    linarith only [low, qr, mul_le_mul_of_nonneg_right le qp.le]
  have small : h < q := by
    have bound : 2*h ≤ D := mul_le_mul_of_nonneg_right (by omega : (2:ℤ) ≤ n) hpos.le
    by_contra! no
    have m : q^2 ≤ D*(q-1) := by
      have tt : 2*q ≤ D := by omega
      nlinarith [mul_le_mul_of_nonneg_right tt q1.le, mul_nonneg qp.le (show 0 ≤ q-2 by omega)]
    linarith only [up, mul_le_mul_of_nonneg_right m rp.le, show 0 < q^3 by positivity]
  have hiD : D ≤ q := by
    by_contra! no
    have m := mul_le_mul_of_nonneg_right (show q+1 ≤ D by omega)
      (show 0 ≤ r*(q-1) by positivity)
    have v : q*h < r*(q-1) := by
      have s := mul_lt_mul_of_pos_left small qp
      nlinarith only [s, qr, mul_le_mul_of_nonneg_left (show 1 ≤ q-1 by omega) rp.le]
    dsimp only [h] at v
    linarith only [up, m, v]
  exact le_antisymm hiD loD

end Double

/-- Compare both geometric sums through the common value with its constant
term removed. -/
lemma doubleExcluded {q r n : ℕ} (hq : q.Prime) (lt : q < r)
    (hn : 4 ≤ n) (even : Even n)
    (e : (∑ i ∈ range (2*n+1), q^i) = ∑ i ∈ range (n+1), r^i) : False := by
  let V := ∑ i ∈ range n, r^(i+1)
  have ht := hq.two_le
  have size : r^n ≤ V := by
    have m : n-1 ∈ range n := mem_range.mpr (by omega)
    have h := single_le_sum (f := fun i => r^(i+1)) (fun _ _ => Nat.zero_le _) m
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
    exact h
  have er : (∑ i ∈ range (n+1), r^i) = V+1 := by rw [sum_range_succ', pow_zero]
  have eq := e.trans er
  have formula (b m : ℕ) (hb : 2 ≤ b) (h : (∑ i ∈ range (m+1), b^i) = V+1) :
      (b:ℤ)*((b:ℤ)^m-1) = ((b:ℤ)-1)*(V:ℤ) := by
    have g := geom_sum_mul_of_one_le (show 1 ≤ b by omega) (m+1)
    rw [h, pow_succ'] at g
    have g' : (V+1)*(b-1)+1 = b*b^m := g ▸ (Nat.sub_add_cancel (by
      have hpos : 0 < b*b^m := Nat.mul_pos (by omega) (pow_pos (by omega) _)
      omega))
    have p : (V+1)*b = b*b^m + V := by
      nlinarith only [g', congrArg (fun y => (V+1)*y) (show b-1+1=b by omega)]
    have pi : ((V:ℤ)+1)*(b:ℤ) = (b:ℤ)*(b:ℤ)^m+(V:ℤ) := by exact_mod_cast p
    linarith only [pi]
  have a := formula q (2*n) ht eq
  rw [pow_mul] at a
  have b := formula r n (by omega) er
  have vp : 0 < V := lt_of_lt_of_le (pow_pos (by omega) _) size
  have k := ratioSqueeze (q := q) (r := r) (n := n) (V := V)
    (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast size) a b
  have div : n ∣ q := by
    rw [← Int.ofNat_dvd]
    exact ⟨(r:ℤ)-(q:ℤ)^2, k.symm⟩
  have equal := ((Nat.dvd_prime hq).mp div).resolve_left (by omega)
  subst q
  obtain ⟨j, hj⟩ := even
  have := hq.eq_two_or_odd
  omega

section Seven

/- For length seven we work modulo r³. In the notation below the
square root X lies just below C r³ + 4q² r². Keeping the correction
of order r³/q separates the possible quotients when r is large. -/

lemma rootSeven {q r X : ℤ} (hq : 2 ≤ q) (hr : 2 ≤ r) (pos : 0 < X)
    (sq : X^2 = 64*q^3*(q-1)*(r^6+r^5+r^4+r^3+r^2+r) + 64*q^4) :
    let C := 8*q^2-4*q-1
    let B := 2*r^3+r^2
    (4*q*C-3)*B < 8*q*X ∧ 4*q*X < (2*q*C-1)*(B+4*r) := by
  intro C B
  let A := 64*q^3*(q-1)
  have qp : 0 < q := by omega
  have rp : 0 < r := by omega
  have q1 : 0 < q-1 := by omega
  have ap : 0 < A := by dsimp [A]; positivity
  have bp : 0 < B := by dsimp [B]; positivity
  have cp : 1 ≤ C := by dsimp [C]; nlinarith
  have lo : (4*q*C-3)^2 < 16*q^2*A := by
    have ok := mul_nonneg (show 0 ≤ q-2 by omega)
      (show 0 ≤ 64*q^2+16*q+8 by positivity)
    dsimp [C, A]
    linarith only [ok]
  have up : 4*q^2*A < (2*q*C-1)^2 := by
    dsimp [C, A]
    linarith only [show 0 < 20*q^2+4*q+1 by positivity]
  have l : A*B^2 < 4*X^2 := by
    have e : 0 < A*(3*r^4+4*r^3+4*r^2+4*r)+256*q^4 := by positivity
    dsimp [A, B]
    dsimp [A] at e
    linarith only [sq, e]
  have u : 4*X^2 < A*(B+4*r)^2 := by
    have e : 4*q < (q-1)*(13*r^4+4*r^3+12*r^2-4*r) := by
      have d : 8 < 13*r^4+4*r^3+12*r^2-4*r := by
        nlinarith [show 0 < r^4 by positivity, show 0 < r^3 by positivity]
      linarith only [hq, mul_lt_mul_of_pos_left d q1]
    have g := mul_lt_mul_of_pos_left e (show 0 < 64*q^3 by positivity)
    dsimp [A, B]
    linarith only [sq, g]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [mul_lt_mul_of_pos_right lo (show 0 < B^2 by positivity),
      mul_lt_mul_of_pos_left l (show 0 < 16*q^2 by positivity)]
  · have t : 0 < 2*q*C-1 := by nlinarith
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [mul_lt_mul_of_pos_right up (show 0 < (B+4*r)^2 by positivity),
      mul_lt_mul_of_pos_left u (show 0 < 4*q^2 by positivity)]

lemma quotientSeven {q r X : ℤ} (hq : 2 ≤ q) (hr : 16*q ≤ r)
    (pr : Prime r) (pos : 0 < X)
    (sq : X^2 = 64*q^3*(q-1)*(r^6+r^5+r^4+r^3+r^2+r) + 64*q^4) :
    let Y := (3*q^2-2*q-1)*r^2+4*q*(q-1)*r+8*q^2
    ∃ d e : ℤ, (e = 1 ∨ e = -1) ∧ X = (8*q^2-4*q+d)*r^3+e*Y ∧
      -3*r-24*q^2 < 4*q*((d+1)*r-(4-3*e)*q^2) ∧
      2*q*((d+1)*r-(4-3*e)*q^2) < -r+8*q^2 := by
  intro Y
  have qp : 0 < q := by omega
  have rp : 0 < r := by omega
  have rp2 : 0 < r^2 := by positivity
  have two : ¬ r ∣ 2 := fun h => by
    have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h
    omega
  have no : ¬ r ∣ Y := by
    intro h
    have a : r ∣ 8*q^2 := by
      have e : Y - r*((3*q^2-2*q-1)*r+4*q*(q-1)) = 8*q^2 := by dsimp [Y]; ring
      rw [← e]
      exact dvd_sub h (dvd_mul_right _ _)
    have b := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd a).resolve_left
      (fun h' => two (pr.dvd_of_dvd_pow (show r ∣ (2:ℤ)^3 by norm_num; exact h'))))
    have := Int.le_of_dvd qp b
    omega
  have split : r^3 ∣ (X-Y)*(X+Y) := by
    refine ⟨64*q^3*(q-1)*(r^3+r^2+r+1) -
      (3*q^2-2*q-1)*((3*q^2-2*q-1)*r+8*q*(q-1)), ?_⟩
    dsimp [Y]
    linarith only [sq]
  obtain ⟨e, k, sign, value⟩ : ∃ e k : ℤ, (e = 1 ∨ e = -1) ∧ X = k*r^3+e*Y := by
    by_cases a : r ∣ X-Y
    · have b : ¬ r ∣ X+Y := by
        intro b
        have h : r ∣ 2*Y := by
          rw [show 2*Y = (X+Y)-(X-Y) by ring]
          exact dvd_sub b a
        exact no ((pr.dvd_or_dvd h).resolve_left two)
      obtain ⟨k, hk⟩ := pr.pow_dvd_of_dvd_mul_right 3 b split
      exact ⟨1, k, .inl rfl, by linarith only [hk]⟩
    obtain ⟨k, hk⟩ := pr.pow_dvd_of_dvd_mul_left 3 a split
    exact ⟨-1, k, .inr rfl, by linarith only [hk]⟩
  let C := 8*q^2-4*q-1
  obtain ⟨lo, hi⟩ := rootSeven hq (show 2 ≤ r by omega) pos sq
  have lx : -3*r^3-12*q^2*r^2 < 4*q*(X-C*r^3-4*q^2*r^2) := by
    have a : 0 < 8*q^2-4*q-3 := by nlinarith
    dsimp [C]
    linarith only [lo, mul_pos a rp2]
  have ux : 2*q*(X-C*r^3-4*q^2*r^2) < -r^3+2*q^2*r^2 := by
    have a := mul_le_mul_of_nonneg_right hr (show 0 ≤ 4*q^2*r by positivity)
    dsimp [C]
    linarith only [hi, a, show 0 < 8*q^2*r^2+2*q*r^2+r^2+32*q^2*r+8*q*r+4*r by positivity]
  have ly : -(3*q*r^2) < Y-3*q^2*r^2 := by
    have p : 0 < q-1 := by omega
    dsimp [Y]
    linarith only [show 0 < (q-1)*r^2 + 4*q*(q-1)*r + 8*q^2 by positivity]
  have uy : Y-3*q^2*r^2 < 3*q*r^2 := by
    have a := mul_le_mul_of_nonneg_right hr (show 0 ≤ q*r by positivity)
    have b := mul_le_mul_of_nonneg_right (show 2 ≤ r by omega) (sq_nonneg q)
    dsimp [Y]
    linarith only [a, b, show 0 < 4*q*r^2+r^2+8*q^2*r+4*q*r by positivity]
  refine ⟨k-8*q^2+4*q, e, sign, by linarith only [value], ?_, ?_⟩
  · apply lt_of_mul_lt_mul_right _ rp2.le
    dsimp only [C] at lx
    rcases sign with rfl | rfl <;>
      linarith only [lx, mul_lt_mul_of_pos_left ly qp, mul_lt_mul_of_pos_left uy qp,
        congrArg (fun z => q*z) value]
  · apply lt_of_mul_lt_mul_right _ rp2.le
    dsimp only [C] at ux
    rcases sign with rfl | rfl <;>
      linarith only [ux, mul_lt_mul_of_pos_left ly qp, mul_lt_mul_of_pos_left uy qp,
        congrArg (fun z => q*z) value]

/-- The estimate forces r below 32 q³ for every q. -/
lemma sevenLimit {q r d e : ℤ} (hq : 2 ≤ q) (sign : e = 1 ∨ e = -1)
    (lo : -3*r-24*q^2 < 4*q*((d+1)*r-(4-3*e)*q^2))
    (hi : 2*q*((d+1)*r-(4-3*e)*q^2) < -r+8*q^2) : r < 32*q^3 := by
  by_contra! no
  have qp : 0 < q := by omega
  have big := mul_le_mul_of_nonneg_right hq (sq_nonneg q)
  have gp : 0 < q^2 := by positivity
  have rp : 0 < r := by nlinarith
  have le : d+1 ≤ -1 := by
    by_contra! h
    have p := mul_nonneg (show 0 ≤ d+1 by omega) (show 0 ≤ q*r by positivity)
    rcases sign with rfl | rfl <;> linarith only [gp, big, hq, no, hi, p]
  have b := mul_le_mul_of_nonneg_right le (show 0 ≤ q*r by positivity)
  have c := mul_le_mul_of_nonneg_right hq rp.le
  rcases sign with rfl | rfl <;> linarith only [lo, b, c, gp, big, no]

/-- At large q, neither the eighth nor the ninth middle power fits.
The gap left here is between r = 8 q² and r = (9/8) q³. -/
lemma sevenMiddle {q r d e : ℤ} (hq : 729 ≤ q) (sign : e = 1 ∨ e = -1)
    (lo : -3*r-24*q^2 < 4*q*((d+1)*r-(4-3*e)*q^2))
    (hi : 2*q*((d+1)*r-(4-3*e)*q^2) < -r+8*q^2)
    (small : 8*q^2 ≤ r) (large : 8*r ≤ 9*q^3) : False := by
  have qp : 0 < q := by omega
  have gp : 0 < q^2 := by positivity
  have rp : 0 < r := by linarith
  have big := mul_le_mul_of_nonneg_right hq gp.le
  by_cases n : d+1 ≤ 0
  · have p := mul_nonpos_of_nonpos_of_nonneg n (show 0 ≤ q*r by positivity)
    rcases sign with rfl | rfl <;> linarith only [lo, p, large, gp, big]
  have p := mul_le_mul_of_nonneg_right (show 1 ≤ d+1 by omega) (show 0 ≤ q*r by positivity)
  have u := mul_le_mul_of_nonneg_right small qp.le
  rcases sign with rfl | rfl <;> linarith only [hi, p, u, gp, big, small]

/-- Reduction of the cubic congruence one digit further, now at q.
The quotient of dr-e by q is determined modulo q. -/
lemma sevenResidue {q r d e X : ℤ} (hq : Prime q) (nr : ¬q ∣ r)
    (dx : q^2 ∣ X)
    (eq : X = (8*q^2-4*q+d)*r^3+e*((3*q^2-2*q-1)*r^2+4*q*(q-1)*r+8*q^2)) :
    ∃ l : ℤ, d*r-e = q*l ∧ q ∣ l - (4*r+2*e+4*d) := by
  obtain ⟨w, hw⟩ := dx
  let J := w-8*r^3-e*(3*r^2+4*r+8)
  have a : (d*r-e)*r^2 = q*((4*r+2*e)*r^2+4*e*r + q*J) := by
    dsimp [J]
    linarith only [eq, hw]
  have p : q ∣ d*r-e := (hq.dvd_or_dvd (show q ∣ (d*r-e)*r^2 from ⟨_, a⟩)).resolve_right
    (fun h => nr (hq.dvd_of_dvd_pow h))
  obtain ⟨l, hl⟩ := p
  have ll : l*r^2 = (4*r+2*e)*r^2+4*e*r + q*J := by
    apply mul_left_cancel₀ hq.ne_zero
    linarith only [a, congrArg (fun z => z*r^2) hl]
  have dv : q ∣ (l-(4*r+2*e+4*d))*r^2 := by
    refine ⟨J-4*l*r, ?_⟩
    linarith only [ll, congrArg (fun z => z*r) hl]
  exact ⟨l, hl, (hq.dvd_or_dvd dv).resolve_right (fun h => nr (hq.dvd_of_dvd_pow h))⟩

/-- As r is a sixth root of unity modulo q, either r is ±1 or
r plus its inverse is ±1. Hence r has a representative of size ≤ d+1. -/
lemma shortResidue {q r d e l : ℤ} (hq : Prime q) (nr : ¬q ∣ r)
    (root : q ∣ r^6-1) (sign : e = 1 ∨ e = -1)
    (dp : 0 ≤ d) (de : d*r-e = q*l) :
    ∃ h : ℤ, q ∣ r-h ∧ -d-1 ≤ h ∧ h ≤ d+1 := by
  have poly : q ∣ ((r-1)*(r+1))*((r^2+r+1)*(r^2-r+1)) := by
    convert root using 1
    ring
  have square (u : ℤ) (su : u = 1 ∨ u = -1) (dv : q ∣ r^2+u*r+1) :
      ∃ h : ℤ, q ∣ r-h ∧ -d-1 ≤ h ∧ h ≤ d+1 := by
    refine ⟨-u-e*d, ?_, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := dv
      have m : q ∣ r*(r-(-u-e*d)) := by
        refine ⟨v+e*l, ?_⟩
        rcases sign with rfl | rfl <;> linarith only [de, hv]
      exact (hq.dvd_or_dvd m).resolve_left nr
    · rcases sign with rfl | rfl <;> rcases su with rfl | rfl <;> linarith
    · rcases sign with rfl | rfl <;> rcases su with rfl | rfl <;> linarith
  rcases hq.dvd_or_dvd poly with m | m
  · rcases hq.dvd_or_dvd m with a | a
    · exact ⟨1, a, by omega, by omega⟩
    · exact ⟨-1, by simpa using a, by omega, by omega⟩
  · rcases hq.dvd_or_dvd m with a | a
    · exact square 1 (.inl rfl) (by simpa using a)
    · exact square (-1) (.inr rfl) (by simpa [sub_eq_add_neg] using a)

/-- In the range for the fifth middle power, the integer given by the
second congruence lies strictly between two consecutive multiples of q. -/
lemma sevenShort {q r d e X : ℤ} (hq : 729 ≤ q) (pr : Prime q) (nr : ¬q ∣ r)
    (small : 81*q ≤ r) (large : 6*r ≤ q^2) (root : q ∣ r^6-1) (dx : q^2 ∣ X)
    (sign : e = 1 ∨ e = -1)
    (eq : X = (8*q^2-4*q+d)*r^3+e*((3*q^2-2*q-1)*r^2+4*q*(q-1)*r+8*q^2))
    (lo : -3*r-24*q^2 < 4*q*((d+1)*r-(4-3*e)*q^2))
    (hi : 2*q*((d+1)*r-(4-3*e)*q^2) < -r+8*q^2) : False := by
  have qp : 0 < q := by omega
  have gp : 0 < q^2 := by positivity
  have rp : 0 < r := by omega
  have big := mul_le_mul_of_nonneg_right hq gp.le
  have dp : 0 ≤ d := by
    by_contra! no
    have p := mul_nonpos_of_nonpos_of_nonneg (show d+1 ≤ 0 by omega) (show 0 ≤ q*r by positivity)
    rcases sign with rfl | rfl <;> linarith only [lo, p, large, gp, big]
  have up : 81*d < 7*q := by
    apply lt_of_mul_lt_mul_right _ gp.le
    have low := mul_le_mul_of_nonneg_right small (show 0 ≤ q*(d+1) by positivity)
    rcases sign with rfl | rfl <;> linarith only [hi, low, rp, gp, big]
  obtain ⟨l, de, div⟩ := sevenResidue pr nr dx eq
  obtain ⟨h, rem, lb, ub⟩ := shortResidue pr nr root sign dp de
  let j := l-(4-3*e)*q
  have lj : -q < 4*j := by
    apply lt_of_mul_lt_mul_right _ gp.le
    have high := mul_le_mul_of_nonneg_left large qp.le
    have m := mul_le_mul_of_nonneg_right hq qp.le
    dsimp [j]
    rcases sign with rfl | rfl <;> linarith only
      [lo, high, large, big, m, gp, qp, congrArg (fun t => q*t) de]
  have uj : j < -6 := by
    apply lt_of_mul_lt_mul_right _ gp.le
    have low := mul_le_mul_of_nonneg_left small qp.le
    dsimp [j]
    rcases sign with rfl | rfl <;> linarith only
      [hi, low, small, rp, gp, qp, congrArg (fun t => q*t) de]
  have dv : q ∣ (4*h+2*e+4*d)-j := by
    obtain ⟨a, ha⟩ := div
    obtain ⟨b, hb⟩ := rem
    refine ⟨4-3*e-a-4*b, ?_⟩
    dsimp [j]
    linarith only [ha, hb]
  have := Int.le_of_dvd (show 0 < (4*h+2*e+4*d)-j by omega) dv
  omega

lemma sizeSeven {q r a : ℕ} (hq : 2 ≤ q) (lt : q < r)
    (eq : (q-1)*(r^6+r^5+r^4+r^3+r^2+r)+q = q^(2*a+1)) :
    q^(2*a) < r^6 ∧ r^6 < 2*q^(2*a) := by
  let V := r^6+r^5+r^4+r^3+r^2+r
  have qp : 0 < q := by omega
  have rp : 0 < r := by omega
  have vp : 0 < V := by dsimp [V]; positivity
  have e : (q-1)*V+q = q*q^(2*a) := by rw [← pow_succ']; exact eq
  have g : r*V+r = V+r*r^6 := by dsimp [V]; ring
  have h : q*V+q = q*q^(2*a)+V := by
    linarith only [e, congrArg (fun z => z*V) (show q-1+1=q by omega)]
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := q*r)
    linarith only [congrArg (fun z => q*z) g, congrArg (fun z => r*z) h,
      Nat.mul_lt_mul_of_pos_right lt vp]
  · apply Nat.lt_of_mul_lt_mul_left (a := q)
    have v : r^6 ≤ V := by dsimp [V]; omega
    linarith only [h, Nat.mul_le_mul_right V hq, Nat.mul_le_mul_left q v, qp]

lemma rangeSeven {q r a : ℕ} (large : 729 ≤ q) (ha : 5 ≤ a) (bound : r < 32*q^3)
    (lo : q^(2*a) < r^6) (hi : r^6 < 2*q^(2*a)) :
    (81*q ≤ r ∧ 6*r ≤ q^2) ∨ (8*q^2 ≤ r ∧ 8*r ≤ 9*q^3) ∨ a = 6 ∨ a = 7 ∨ a = 10 := by
  have p : 0 < q := by omega
  have small : a < 11 := by
    by_contra! big
    have i := Nat.pow_le_pow_right p (show 22 ≤ 2*a by omega)
    have k : (32:ℕ)^6 ≤ q^4 := by
      exact le_trans (by decide : (32:ℕ)^6 ≤ 729^4) (Nat.pow_le_pow_left large _)
    have j : (32*q^3)^6 ≤ q^22 := by
      rw [mul_pow, ← pow_mul]
      exact (Nat.mul_le_mul_right (q^18) k).trans (by rw [← pow_add])
    exact (Nat.pow_lt_pow_left bound (by decide : 6 ≠ 0)).not_ge
      (j.trans (i.trans lo.le))
  by_cases five : a = 5
  · subst a
    left
    constructor
    · apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
      have z : (81:ℕ)^6 ≤ q^4 :=
        le_trans (by decide : (81:ℕ)^6 ≤ 729^4) (Nat.pow_le_pow_left large _)
      rw [mul_pow]
      exact (Nat.mul_le_mul_right (q^6) z).trans (by rw [← pow_add]; exact lo.le)
    · apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
      have z : (6:ℕ)^6*2 ≤ q^2 :=
        le_trans (by decide : (6:ℕ)^6*2 ≤ 729^2) (Nat.pow_le_pow_left large _)
      rw [mul_pow, ← pow_mul]
      exact (Nat.mul_le_mul_left _ hi.le).trans
        (by rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ z).trans (by rw [← pow_add]))
  right
  by_cases m : a = 8 ∨ a = 9
  · left
    constructor
    · apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
      have z : (8:ℕ)^6 ≤ q^4 :=
        le_trans (by decide : (8:ℕ)^6 ≤ 729^4) (Nat.pow_le_pow_left large _)
      rw [mul_pow, ← pow_mul]
      exact (Nat.mul_le_mul_right _ z).trans
        (by rw [← pow_add]; exact (Nat.pow_le_pow_right p (by omega)).trans lo.le)
    · apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
      have i := Nat.pow_le_pow_right p (show 2*a ≤ 18 by omega)
      rw [mul_pow, mul_pow, ← pow_mul]
      exact (Nat.mul_le_mul_left _ hi.le).trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul (by decide) i)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- In the bounded range each row is either a proper divisor of q or
a list of bracketing integers for middle exponents starting at 5.
The kernel checks both endpoints against the original polynomial. -/
lemma smallSeven {q r a : ℕ} (hq : q.Prime) (qs : q < 729) (ha : 5 ≤ a)
    (lim : r < 32*q^3) (low : q^(2*a) < r^6)
    (eq : (q-1)*(r^6+r^5+r^4+r^3+r^2+r)+q = q^(2*a+1)) : False := by
  let P := fun x : ℕ => x^6+x^5+x^4+x^3+x^2+x
  let good := fun w : (ℕ × List ℕ) × ℕ =>
    let b := w.2
    let d := w.1.1
    let L := w.1.2
    decide (1 < d ∧ d < b ∧ b % d = 0) ||
    (decide ((32*b^3)^6 ≤ b^(2*(5+L.length))) && (L.zipIdx 5).all (fun z =>
      let t := b^(2*z.2+1)
      decide ((b-1)*P z.1 + b < t ∧ t < (b-1)*P (z.1+1) + b)))
  have block (beg : ℕ) (rows : List (ℕ × List ℕ)) (lt : beg ≤ q)
      (hi' : q < beg + rows.length) (cert : (rows.zipIdx beg).all good = true) : False := by
    have hi := List.forall_mem_zipIdx.mp (List.all_eq_true.mp cert) (q-beg) (by omega)
    rw [show beg+(q-beg)=q by omega] at hi
    generalize rows[q-beg] = w at hi
    simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases hi with h | ⟨len, all⟩
    · exact Nat.prime_def_lt'.mp hq |>.2 _ h.1 h.2.1 (Nat.dvd_of_mod_eq_zero h.2.2)
    have au : a < 5+w.2.length := by
      by_contra! tooLarge
      have le := Nat.pow_le_pow_right hq.pos (Nat.mul_le_mul_left 2 tooLarge)
      exact (Nat.pow_lt_pow_left lim (by decide : 6 ≠ 0)).not_ge (len.trans (le.trans low.le))
    have t := List.forall_mem_zipIdx.mp (List.all_eq_true.mp all) (a-5) (by omega)
    rw [show 5+(a-5)=a by omega] at t
    simp only [decide_eq_true_eq] at t
    let k := w.2[a-5]'(by omega)
    change (q-1)*P k+q < q^(2*a+1) ∧ q^(2*a+1) < (q-1)*P (k+1)+q at t
    rw [← eq] at t
    have mono : Monotone (fun z => (q-1)*P z+q) := by
      intro i j h
      dsimp [P]
      gcongr
    rcases le_or_gt r k with h | h
    · exact t.1.not_ge (mono h)
    · exact t.2.not_ge (mono h)
  have init := hq.two_le
  by_cases q2 : q < 92
  · let rows : List (ℕ × List ℕ) :=
      [ (0, [3, 4, 5, 6, 8, 11, 14, 17, 22, 28, 35, 45, 56, 71, 90, 113, 143, 180, 227]),
        (0, [6, 9, 13, 19, 28, 41, 59, 86, 124, 180, 259, 374, 540, 779]),
        (2, []),
        (0, [15, 25, 44, 75, 129, 221, 379, 648, 1109, 1896, 3243]),
        (2, []),
        (0, [26, 50, 96, 183, 351, 673, 1287, 2463, 4712, 9014]),
        (2, []),
        (3, []),
        (2, []),
        (0, [55, 122, 273, 607, 1352, 3007, 6688, 14875, 33082]),
        (2, []),
        (0, [72, 171, 402, 946, 2226, 5235, 12309, 28944, 68058]),
        (2, []),
        (3, []),
        (2, []),
        (0, [113, 291, 750, 1929, 4962, 12760, 32811, 84369]),
        (2, []),
        (0, [136, 364, 971, 2593, 6920, 18468, 49280, 131500]),
        (2, []),
        (3, []),
        (2, []),
        (0, [187, 532, 1515, 4309, 12257, 34858, 99133, 281921]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [275, 845, 2598, 7984, 24531, 75370, 231561, 711429]),
        (2, []),
        (0, [307, 966, 3035, 9535, 29954, 94097, 295596, 928581]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [412, 1375, 4582, 15270, 50884, 169559, 565009]),
        (2, []),
        (3, []),
        (2, []),
        (0, [489, 1687, 5820, 20069, 69205, 238634, 822863]),
        (2, []),
        (0, [529, 1856, 6503, 22783, 79819, 279639, 979687]),
        (2, []),
        (3, []),
        (2, []),
        (0, [614, 2216, 8000, 28872, 104195, 376024, 1357007]),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [750, 2817, 10584, 39759, 149350, 561002, 2107286]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [896, 3490, 13590, 52906, 205964, 801820, 3121485]),
        (2, []),
        (0, [947, 3731, 14687, 57819, 227607, 895974, 3527002]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [1107, 4500, 18277, 74236, 301517, 1224628, 4973888]),
        (2, []),
        (3, []),
        (2, []),
        (0, [1220, 5052, 20923, 86639, 358757, 1485551, 6151400]),
        (2, []),
        (0, [1277, 5341, 22322, 93295, 389912, 1629575, 6810550]),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (0, [1457, 6254, 26835, 115149, 494086, 2120047, 9096788]),
        (2, []),
        (3, []),
        (2, []),
        (0, [1582, 6902, 30110, 131346, 572943, 2499219, 10901770]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [1777, 7935, 35431, 158194, 706297, 3153439, 14079305]),
        (2, []),
        (7, []) ]
    have n : rows.length = 90 := by decide +kernel
    exact block 2 rows (by omega) (by omega) (by decide +kernel)
  by_cases q92 : q < 182
  · let rows : List (ℕ × List ℕ) :=
      [ (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [2051, 9425, 43306, 198979, 914250, 4200708, 19300998]),
        (2, []),
        (3, []),
        (2, []),
        (0, [2193, 10217, 47584, 221603, 1032010, 4806085, 22381984]),
        (2, []),
        (0, [2266, 10626, 49810, 233491, 1094505, 5130545, 24049681]),
        (2, []),
        (3, []),
        (2, []),
        (0, [2415, 11466, 54438, 258445, 1226961, 5824950, 27653716]),
        (2, []),
        (0, [2490, 11899, 56840, 271521, 1297019, 6195677, 29595858]),
        (2, []),
        (3, []),
        (2, []),
        (0, [2644, 12787, 61824, 298895, 1445036, 6986154, 33775181]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (11, []),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [3212, 16150, 81179, 408051, 2051083, 10309824, 51822596]),
        (2, []),
        (3, []),
        (2, []),
        (0, [3383, 17182, 87267, 443211, 2250963, 11432090, 58060763]),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [3645, 18791, 96874, 499403, 2574494, 13271871, 68418311]),
        (2, []),
        (0, [3734, 19344, 100205, 519073, 2688852, 13928529, 72151198]),
        (2, []),
        (3, []),
        (2, []),
        (11, []),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [4192, 22225, 117829, 624670, 3311663, 17556649, 93075863]),
        (2, []),
        (0, [4286, 22826, 121551, 647270, 3446765, 18354283, 97737918]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [4573, 24675, 133115, 718116, 3874016, 20899120, 112744292]),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (0, [4868, 26596, 145283, 793619, 4335190, 23681222, 129359992]),
        (2, []),
        (3, []),
        (2, []),
        (0, [5069, 27916, 153734, 846600, 4662127, 25673769, 141382326]),
        (2, []),
        (13, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [5376, 29957, 166927, 930127, 5182721, 28878410, 160912081]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [5690, 32070, 180743, 1018623, 5740696, 32353078, 182333562]),
        (2, []),
        (0, [5796, 32791, 185488, 1049245, 5935218, 33573472, 189913477]) ]
    have n : rows.length = 90 := by decide +kernel
    exact block 92 rows (by omega) (by omega) (by decide +kernel)
  by_cases q182 : q < 272
  · let rows : List (ℕ × List ℕ) :=
      [ (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (11, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [6340, 36512, 210276, 1210976, 6973969, 40162849]),
        (2, []),
        (0, [6450, 37281, 215448, 1245074, 7195283, 41581521]),
        (2, []),
        (3, []),
        (2, []),
        (0, [6675, 38841, 226007, 1315057, 7651860, 44523480]),
        (2, []),
        (0, [6788, 39634, 231395, 1350950, 7887218, 46047730]),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (11, []),
        (2, []),
        (0, [7484, 44556, 265258, 1579175, 9401371, 55969579]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (13, []),
        (2, []),
        (0, [8206, 49766, 301788, 1830086, 11097876, 67298934]),
        (2, []),
        (3, []),
        (2, []),
        (0, [8453, 51566, 314566, 1918912, 11705693, 71406721]),
        (2, []),
        (0, [8577, 52479, 321069, 1964316, 12017751, 73525002]),
        (2, []),
        (3, []),
        (2, []),
        (0, [8828, 54327, 334304, 2057123, 12658407, 77892873]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [9210, 57160, 354730, 2201394, 13661462, 84780601]),
        (2, []),
        (0, [9339, 58121, 361693, 2250849, 14007224, 87168139]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (13, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [9993, 63042, 397674, 2508527, 15823775, 99816274]),
        (2, []),
        (11, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [10395, 66091, 420203, 2671594, 16985626, 107992253]),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [10802, 69212, 443444, 2841129, 18203000, 116625871]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [11216, 72405, 467402, 3017233, 19477195, 125731427]),
        (2, []),
        (0, [11355, 73486, 475549, 3077412, 19914777, 128873974]) ]
    have n : rows.length = 90 := by decide +kernel
    exact block 182 rows (by omega) (by omega) (by decide +kernel)
  by_cases q272 : q < 362
  · let rows : List (ℕ × List ℕ) :=
      [ (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [11777, 76775, 500473, 3262429, 21266748, 138631209]),
        (2, []),
        (3, []),
        (2, []),
        (0, [12062, 79007, 517494, 3389546, 22201228, 145416084]),
        (2, []),
        (0, [12205, 80136, 526127, 3454246, 22678562, 148894162]),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (17, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [12932, 85897, 570521, 3789318, 25168093, 167162758]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (13, []),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [13978, 94300, 636149, 4291460, 28950180, 195297826]),
        (2, []),
        (3, []),
        (2, []),
        (0, [14283, 96772, 655652, 4442159, 30096381, 203908069]),
        (2, []),
        (0, [14436, 98021, 665531, 4518731, 30680655, 208311261]),
        (2, []),
        (3, []),
        (2, []),
        (0, [14745, 100541, 685541, 4674337, 31871791, 217316600]),
        (2, []),
        (11, []),
        (2, []),
        (3, []),
        (2, []),
        (17, []),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (0, [15846, 109616, 758258, 5245178, 36282983, 250983779]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [16327, 113625, 790711, 5502518, 38291713, 266469867]),
        (2, []),
        (3, []),
        (2, []),
        (11, []),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [17143, 120466, 846533, 5948682, 41802024, 293747251]),
        (2, []),
        (0, [17307, 121859, 857959, 6040536, 42528883, 299428030]),
        (2, []),
        (3, []),
        (2, []),
        (0, [17639, 124667, 881075, 6226890, 44007779, 311019551]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [18142, 128940, 916407, 6513090, 46289793, 328990531]),
        (2, []),
        (19, []) ]
    have n : rows.length = 90 := by decide +kernel
    exact block 272 rows (by omega) (by omega) (by decide +kernel)
  by_cases q362 : q < 452
  · let rows : List (ℕ × List ℕ) :=
      [ (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [18820, 134750, 964757, 6907278, 49453346, 354066124]),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (0, [19336, 139191, 1001954, 7212478, 51918341, 373729248]),
        (2, []),
        (3, []),
        (2, []),
        (13, []),
        (2, []),
        (0, [19857, 143704, 1039958, 7525969, 54463915, 394144316]),
        (2, []),
        (3, []),
        (2, []),
        (0, [20207, 146752, 1065744, 7739613, 56206372, 408180087]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [20737, 151385, 1105101, 8067121, 58889126, 429884365]),
        (2, []),
        (17, []),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [21453, 157675, 1158849, 8517076, 62597079, 460063284]),
        (2, []),
        (3, []),
        (2, []),
        (0, [21814, 160867, 1186271, 8747804, 64508040, 475695057]),
        (2, []),
        (13, []),
        (2, []),
        (3, []),
        (2, []),
        (11, []),
        (2, []),
        (0, [22544, 167349, 1242219, 9220886, 68445848, 508067658]),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [23470, 175630, 1314232, 9834305, 73589359, 550663596]),
        (2, []),
        (0, [23657, 177311, 1328914, 9959962, 74648042, 559472984]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [24601, 185832, 1403723, 10603295, 80093992, 605005100]),
        (2, []),
        (0, [24791, 187561, 1418967, 10734992, 81214027, 614412929]),
        (2, []),
        (3, []),
        (2, []),
        (19, []),
        (2, []),
        (0, [25367, 192794, 1465262, 11136202, 84636681, 643250504]),
        (2, []),
        (3, []),
        (2, []),
        (0, [25753, 196322, 1496599, 11408805, 86971058, 662993590]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [26337, 201675, 1544315, 11825466, 90552492, 693397903]),
        (2, []),
        (11, []) ]
    have n : rows.length = 90 := by decide +kernel
    exact block 362 rows (by omega) (by omega) (by decide +kernel)
  by_cases q452 : q < 542
  · let rows : List (ℕ × List ℕ) :=
      [ (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [27123, 208925, 1609272, 12395624, 95478845, 735437706]),
        (2, []),
        (3, []),
        (2, []),
        (0, [27520, 212597, 1642325, 12687020, 98007645, 757112239]),
        (2, []),
        (0, [27719, 214446, 1658996, 12834308, 99288620, 768115400]),
        (2, []),
        (3, []),
        (2, []),
        (0, [28119, 218166, 1692626, 13132079, 101883956, 790456719]),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (11, []),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [29334, 229520, 1795839, 14051174, 109940525, 860207016]),
        (2, []),
        (13, []),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [30155, 237250, 1866593, 14685633, 115540878, 909030913]),
        (2, []),
        (3, []),
        (2, []),
        (0, [30568, 241162, 1902557, 15009453, 118410998, 934155572]),
        (2, []),
        (17, []),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (0, [31403, 249084, 1975664, 15670396, 124293047, 985856458]),
        (2, []),
        (3, []),
        (2, []),
        (0, [31824, 253092, 2012809, 16007567, 127305743, 1012443185]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [32459, 259165, 2069269, 16521764, 131915458, 1053258451]),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (11, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [33744, 271527, 2184877, 17580841, 141466051, 1138321156]),
        (2, []),
        (0, [33960, 273616, 2204494, 17761366, 143101305, 1152950938]),
        (2, []),
        (3, []),
        (2, []),
        (17, []),
        (2, []),
        (23, []),
        (2, []),
        (3, []),
        (2, []),
        (13, []),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (0, [35930, 292771, 2385581, 19438374, 158389253, 1290599426]) ]
    have n : rows.length = 90 := by decide +kernel
    exact block 452 rows (by omega) (by omega) (by decide +kernel)
  by_cases q542 : q < 632
  · let rows : List (ℕ × List ℕ) :=
      [ (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [36596, 299300, 2447763, 20018520, 163717244, 1338926904]),
        (2, []),
        (3, []),
        (2, []),
        (19, []),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [37718, 310341, 2553439, 21009251, 172860455, 1422265638]),
        (2, []),
        (13, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [38397, 317062, 2618071, 21618110, 178506429, 1473974587]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [39082, 323855, 2683629, 22237878, 184274024, 1526985370]),
        (2, []),
        (0, [39311, 326136, 2705688, 22446906, 186223806, 1544948129]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [40002, 333025, 2772484, 23081341, 192155577, 1599723527]),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (11, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [41164, 344666, 2885884, 24163416, 202319488, 1694014350]),
        (2, []),
        (19, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [41867, 351747, 2955174, 24827596, 208586522, 1752418417]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [42575, 358900, 3025404, 25503070, 214981657, 1812217615]),
        (2, []),
        (0, [42813, 361301, 3049024, 25730750, 217142059, 1832463967]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [43527, 368550, 3120514, 26421401, 223710010, 1894152673]),
        (2, []),
        (3, []),
        (2, []),
        (13, []),
        (2, []),
        (0, [44247, 375871, 3192953, 27123523, 230409084, 1957280595]),
        (2, []),
        (3, []),
        (2, []),
        (0, [44729, 380791, 3241774, 27598014, 234948621, 2000174818]),
        (2, []),
        (0, [44971, 383264, 3266343, 27837191, 237240579, 2021866728]),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (17, []),
        (2, []),
        (0, [46433, 398266, 3415990, 29299469, 251306012, 2155489934]) ]
    have n : rows.length = 90 := by decide +kernel
    exact block 542 rows (by omega) (by omega) (by decide +kernel)
  by_cases q632 : q < 722
  · let rows : List (ℕ × List ℕ) :=
      [ (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [47665, 410987, 3543630, 30553977, 263443263, 2271467048]),
        (2, []),
        (0, [47914, 413556, 3569479, 30808833, 265916677, 2295175506]),
        (2, []),
        (3, []),
        (2, []),
        (0, [48411, 418716, 3621500, 31322520, 270909853, 2343111178]),
        (2, []),
        (11, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [49162, 426517, 3700340, 32103034, 278516208, 2416322336]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [49917, 434390, 3780151, 32895590, 286263623, 2491119925]),
        (2, []),
        (0, [50169, 437031, 3806971, 33162465, 288877665, 2516408357]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (23, []),
        (2, []),
        (3, []),
        (2, []),
        (11, []),
        (2, []),
        (0, [51696, 453041, 3970172, 34792139, 304896770, 2671926532]),
        (2, []),
        (3, []),
        (2, []),
        (0, [52209, 458441, 4025444, 35346258, 310365186, 2725226213]),
        (2, []),
        (7, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [52983, 466602, 4109172, 36187723, 318689801, 2806564755]),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (13, []),
        (2, []),
        (0, [54021, 477596, 4222343, 37328993, 330019018, 2917639638]),
        (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (17, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [55330, 491517, 4366284, 38786867, 344554069, 3060765490]),
        (2, []),
        (19, []),
        (2, []),
        (3, []),
        (2, []),
        (7, []),
        (2, []),
        (0, [56386, 502799, 4483426, 39978404, 356484678, 3178749319]),
        (2, []),
        (3, []),
        (2, []),
        (23, []),
        (2, []),
        (5, []),
        (2, []),
        (3, []),
        (2, []),
        (0, [57718, 517080, 4632351, 41499651, 371781188, 3330660569]),
        (2, []),
        (7, []) ]
    have n : rows.length = 90 := by decide +kernel
    exact block 632 rows (by omega) (by omega) (by decide +kernel)
  by_cases q722 : q < 729
  · let rows : List (ℕ × List ℕ) :=
      [ (2, []),
        (3, []),
        (2, []),
        (5, []),
        (2, []),
        (0, [58792, 528650, 4753497, 42742316, 384328741, 3455792580]),
        (2, []) ]
    have n : rows.length = 7 := by decide +kernel
    exact block 722 rows (by omega) (by omega) (by decide +kernel)
  omega


/-- Exclude a length-seven sum in the larger prime base. The case a=6
has already been excluded by the double-length argument. -/
lemma notSeven {q r a : ℕ} (hq : q.Prime) (hr : r.Prime) (lt : q < r)
    (sa : (2*a+1).Prime) (ha : 5 ≤ a) (a6 : a ≠ 6)
    (e : (q-1)*((∑ i ∈ range 7, r^i)-1) + q = q*(q^a)^2) : False := by
  have ht := hq.two_le
  let V := r^6+r^5+r^4+r^3+r^2+r
  have eq : (q-1)*V + q = q^(2*a+1) := by
    rw [pow_succ', mul_comm 2 a, pow_mul]
    rw [show ((∑ i ∈ range 7, r^i)-1) = V by
      simp only [V, sum_range_succ, sum_range_zero, pow_one, pow_zero]; omega] at e
    exact e
  obtain ⟨lo, hi⟩ := sizeSeven ht lt eq
  by_cases near : r < 16*q
  · have lim : r < 32*q^3 := by
      have m : q ≤ q^3 := Nat.le_pow (by decide)
      omega
    by_cases small : q < 729
    · exact smallSeven hq small ha lim lo eq
    have h := rangeSeven (by omega) ha lim lo hi
    rcases h with h | h | h | h | h
    · omega
    · nlinarith [h.1]
    · omega
    · subst a; exact (by decide : ¬ Nat.Prime (2*7+1)) sa
    · subst a; exact (by decide : ¬ Nat.Prime (2*10+1)) sa
  let X : ℤ := 8*(q:ℤ)^2*(q:ℤ)^a
  have p : 0 < (q:ℤ) := by omega
  have xp : 0 < X := by dsimp [X]; positivity
  have iv : (q:ℤ)*(V:ℤ)+(q:ℤ) = (q:ℤ)*((q:ℤ)^a)^2+(V:ℤ) := by
    have h : q*V+q = q*(q^a)^2+V := by
      rw [pow_succ', mul_comm 2 a, pow_mul] at eq
      linarith only [eq, congrArg (fun z => z*V) (show q-1+1=q by omega)]
    exact_mod_cast h
  have square : X^2 = 64*(q:ℤ)^3*((q:ℤ)-1)*
      ((r:ℤ)^6+(r:ℤ)^5+(r:ℤ)^4+(r:ℤ)^3+(r:ℤ)^2+(r:ℤ))+64*(q:ℤ)^4 := by
    have h := congrArg (fun u => 64*(q:ℤ)^3*u) iv
    dsimp [V] at h
    dsimp [X]
    linarith only [h]
  obtain ⟨d, u, sg, val, lower, upper⟩ := quotientSeven (by omega) (by omega)
    (Nat.prime_iff_prime_int.mp hr) xp square
  have lim : r < 32*q^3 := by exact_mod_cast sevenLimit (by omega) sg lower upper
  by_cases small : q < 729
  · exact smallSeven hq small ha lim lo eq
  have large : 729 ≤ q := by omega
  rcases rangeSeven large ha lim lo hi with h | h | h | h | h
  · have pr := Nat.prime_iff_prime_int.mp hq
    have nr : ¬ (q:ℤ) ∣ (r:ℤ) := by rw [Int.ofNat_dvd, Nat.dvd_prime hr]; omega
    have divV : (q:ℤ) ∣ (V:ℤ) := by
      refine ⟨(V:ℤ)+1-((q:ℤ)^a)^2, ?_⟩
      linarith only [iv]
    have root : (q:ℤ) ∣ (r:ℤ)^6-1 := by
      have dv : (q:ℤ) ∣ (r:ℤ)*((r:ℤ)^6-1) := by
        have t : (r:ℤ)*((r:ℤ)^6-1) = ((r:ℤ)-1)*(V:ℤ) := by
          dsimp [V]; ring
        rw [t]
        exact dvd_mul_of_dvd_right divV _
      exact (pr.dvd_or_dvd dv).resolve_left nr
    exact sevenShort (by omega) pr nr (by exact_mod_cast h.1) (by exact_mod_cast h.2) root
      (show (q:ℤ)^2 ∣ X from ⟨8*(q:ℤ)^a, by dsimp [X]; ring⟩) sg val lower upper
  · exact sevenMiddle (by omega) sg lower upper (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  · exact a6 h
  · subst a; exact (by decide : ¬ Nat.Prime (2*7+1)) sa
  · subst a; exact (by decide : ¬ Nat.Prime (2*10+1)) sa

end Seven

/-- The two ranges of lengths correspond exactly to the two ranges of
bases on either side of the square of the smaller base. -/
lemma comparePowers {q r m n p : ℕ} (hq : 2 ≤ q) (lt : q < r)
    (rp : r < p)
    (a : p = ∑ i ∈ range (m+1), q ^ i) (b : p = ∑ i ∈ range (n+1), r ^ i) :
    q^m < r^n ∧ r^n < 2*q^m := by
  have qp : 0 < q := by omega
  have pp : 0 < p := by omega
  have bridge (x i : ℕ) (hx : 2 ≤ x) (h : p = ∑ j ∈ range (i+1), x^j) :
      x*x^i + p = x*p + 1 := by
    have z := geom_sum_mul_of_one_le (show 1 ≤ x by omega) (i+1)
    rw [← h, pow_succ'] at z
    have pos : 0 < x*x^i := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have zz : p*(x-1)+1 = x*x^i := by omega
    linarith only [zz, congrArg (fun k => p*k) (show x-1+1=x by omega)]
  have ca := bridge q m hq a
  have cb := bridge r n (by omega) b
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := q*r)
    have h := Nat.mul_lt_mul_of_pos_right lt (show 0 < p-1 by omega)
    linarith only [congrArg (fun k => r*k) ca, congrArg (fun k => q*k) cb, h,
      congrArg (fun k => q*k) (show p-1+1=p by omega),
      congrArg (fun k => r*k) (show p-1+1=p by omega)]
  · have le : r^n < p := by
      apply Nat.lt_of_mul_lt_mul_left (a := r)
      linarith only [cb, lt, hq, rp]
    have top : p ≤ 2*q^m := by
      apply Nat.le_of_mul_le_mul_left _ qp
      linarith only [ca, Nat.mul_le_mul_right p hq]
    exact le.trans_le top

lemma crossDivisors {q r m p : ℕ} (hq : q.Prime) (hr : r.Prime) (ne : q ≠ r)
    (h : p = ∑ i ∈ range (m+1), q ^ i) (dr : r ∣ p-1) : r ∣ q^m-1 := by
  have g := geom_sum_mul_of_one_le hq.one_lt.le (m+1)
  rw [← h, pow_succ'] at g
  have mp : 1 ≤ q^m := Nat.one_le_pow _ _ hq.pos
  have qp := hq.two_le
  have pp : 1 ≤ p := by
    rw [h]
    simpa using single_le_sum (s := range (m+1)) (f := fun i => q^i)
      (fun _ _ => Nat.zero_le _) (show 0 ∈ range (m+1) by simp)
  have z : p*(q-1)+1 = q*q^m := by
    have : 0 < q*q^m := by positivity
    omega
  have t : q*(q^m-1) = (q-1)*(p-1) := by
    linarith only [z, congrArg (fun k => q*k) (Nat.sub_add_cancel mp),
      congrArg (fun k => (q-1)*k) (Nat.sub_add_cancel pp), show q-1+1=q by omega]
  have mdiv : r ∣ q*(q^m-1) := by
    rw [t]
    exact dvd_mul_of_dvd_right dr _
  exact (hr.dvd_mul.mp mdiv).resolve_left fun d =>
    ((Nat.dvd_prime hq).mp d).elim hr.ne_one ne.symm

/-- Near bases. The shorter prime length is at least eleven. -/
def H1 : Prop :=
  ∀ q r s t p : ℕ, q.Prime → r.Prime → s.Prime → t.Prime → p.Prime →
    q < r → r < q^2 → 11 ≤ t → t < s → s-1 < 2*(t-1) →
    q * r ∣ p-1 → 2 * (s*t) ∣ p-1 → r ∣ q^(s-1)-1 → q ∣ r^(t-1)-1 →
    p = (∑ i ∈ range s, q^i) → p = (∑ i ∈ range t, r^i) → False

/-- Far bases. Equality at the separating length has been eliminated. -/
def H2 : Prop :=
  ∀ q r s t p : ℕ, q.Prime → r.Prime → s.Prime → t.Prime → p.Prime →
    q < r → q^2 < r → 11 ≤ t → t < s → 2*(t-1) < s-1 →
    q * r ∣ p-1 → 2 * (s*t) ∣ p-1 → r ∣ q^(s-1)-1 → q ∣ r^(t-1)-1 →
    p = (∑ i ∈ range s, q^i) → p = (∑ i ∈ range t, r^i) → False

lemma ordered (near : H1) (far : H2) {q r s t p : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (lt : q < r)
    (hs : s.Prime) (ht : t.Prime) (os : Odd s) (ot : Odd t)
    (qr : q*r ∣ p-1) (st : 2*(s*t) ∣ p-1)
    (e : p = ∑ i ∈ range s, q^i) (f : p = ∑ i ∈ range t, r^i) : p = 31 := by
  have longer : t < s := by
    by_contra! h
    have l := baseStrict lt hs.two_le
    have k := (increasing hr.pos).monotone h
    exact (l.trans_le k).ne (e.symm.trans f)
  have t2 := ht.two_le
  obtain ⟨a, ha⟩ := os
  obtain ⟨b, hb⟩ := ot
  have trans := squareForm hq.two_le ha (e.symm.trans f)
  by_cases t3 : t = 3
  · rw [t3] at trans f
    have big := Nat.pow_le_pow_right hq.pos (show 2 ≤ a by omega)
    have g : (q-1)*(r^2+r)+q = q*(q^a)^2 := by
      rw [show (∑ i ∈ range 3, r^i)-1 = r^2+r by
        simp only [sum_range_succ, sum_range_zero, pow_one, pow_zero]; omega] at trans
      exact trans
    have h := threeCase hq.two_le hr lt big g
    rw [f, h]
    decide
  have four : 4 ≤ t-1 := by omega
  have noDouble : s-1 ≠ 2*(t-1) := by
    intro eq
    apply doubleExcluded (n := t-1) hq lt four (show Even (t-1) from ⟨b, by omega⟩)
    rw [show 2*(t-1)+1 = s by omega, show t-1+1=t by omega]
    exact e.symm.trans f
  have long : 11 ≤ t := by
    by_contra! no
    have cases : t = 5 ∨ t = 7 ∨ t = 9 := by omega
    rcases cases with rfl | rfl | rfl
    · exact notFive hq hr lt trans
    · have h : 5 ≤ a := by
        by_contra! small
        have nine : s = 9 := by omega
        exact (by decide : ¬ Nat.Prime 9) (nine ▸ hs)
      exact notSeven hq hr lt (ha ▸ hs) h (by omega) trans
    · exact (by decide : ¬ Nat.Prime 9) ht
  have qp := hq.two_le
  have rp := (restrictions hr hp ht f).1
  have e' : p = ∑ i ∈ range (s-1+1), q^i := by rwa [Nat.sub_add_cancel hs.one_lt.le]
  have f' : p = ∑ i ∈ range (t-1+1), r^i := by rwa [Nat.sub_add_cancel ht.one_lt.le]
  have dr := crossDivisors hq hr lt.ne e' ((dvd_mul_left r q).trans qr)
  have dq := crossDivisors hr hq lt.ne' f' ((dvd_mul_right q r).trans qr)
  obtain ⟨low, high⟩ := comparePowers qp lt rp e' f'
  rcases lt_or_gt_of_ne noDouble with small | big
  · have rsmall : r < q^2 := by
      have u := Nat.mul_le_mul_right (q^(s-1)) qp
      rw [← pow_succ'] at u
      have le := Nat.pow_le_pow_right hq.pos (show s-1+1 ≤ 2*(t-1) by omega)
      rw [pow_mul] at le
      exact (Nat.pow_lt_pow_iff_left (by omega : t-1 ≠ 0)).mp (high.trans_le (u.trans le))
    exact (near q r s t p hq hr hs ht hp lt rsmall long longer small qr st dr dq e f).elim
  · have rbig : q^2 < r := by
      have le := Nat.pow_le_pow_right hq.pos big.le
      rw [pow_mul] at le
      exact (Nat.pow_lt_pow_iff_left (by omega : t-1 ≠ 0)).mp (le.trans_lt low)
    exact (far q r s t p hq hr hs ht hp lt rbig long longer big qr st dr dq e f).elim

theorem main : H1 → H2 → OMA.R_oeis_a270413_R1.H2 := by
  intro near far p x y _ hp hx hy xy h k
  obtain ⟨q, r, s, t, hq, hr, ne, hs, ht, os, ot, _, _, _, e, f, qr, st⟩ :=
    collision hp (show x-1 ≠ y-1 by omega) h k
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ordered near far hp hq hr lt hs ht os ot qr st e f
  · rw [mul_comm q r] at qr
    rw [mul_comm s t] at st
    exact ordered near far hp hr hq lt ht hs ot os qr st f e

end OMA.R_oeis_a270413_R1_H2_R1
