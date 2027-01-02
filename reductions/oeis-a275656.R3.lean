import OMAStatements.S_oeis_a275656
import Mathlib

-- Reduction oeis-a275656.R3 of A275656: Number of ordered ways to write n as 4^k*(1+x^2+y^2)+z^2, where k,x,y,z are nonnegative integers with x <= y <= z.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A275656 via a sieve for two squares

For Zhi-Wei Sun's Conjecture 4.9(ii), https://arxiv.org/abs/1604.06723,
remove powers of four and write N for the remaining input minus four
when the three-square test at k = 0 fails. We reuse the reduction of
@jmillertasirio and include the proof of Legendre's theorem, with sources
at the individual lemmas.

The new argument takes odd z with z² < N ≤ 5z². Put m = (N-z²)/4 and
require its odd part to be 1 mod 4. A sum of two squares for m now works
at k = 1 with both coordinates at most z. We prove the needed finite
cases for N < 230400 directly with packed base-512 witnesses.

For the remaining squarefree N, write U and S for candidates passing
the prime valuation tests through N^(1/5) and N^(2/5), respectively.
* H1 is an interval sieve problem independent of N. Each sieving prime
  excludes at most two residues along our progression of step 16.
  A block of length floor(sqrt(N)/32) gives a member of U.
* H2 bounds the loss from extending the sieve. It only tests valuations
  at primes at most N^(2/5).
* H3 bounds the incidence of two large prime divisors with a small
  cofactor. A failure in S forces two distinct such primes because
  removing one obstruction from the odd part leaves 3 mod 4.
  Their cofactor r satisfies (5r)^5 < N.

Thus 0 < |U| ≤ 3|S|, while at most |U|/4 members of S can fail.
All three estimates are hypotheses.
-/

namespace OMA.R_oeis_a275656_R3

/-- A one-dimensional covering bound with two excluded residues at each
    prime congruent to 3 mod 4. The interval need not come from a sphere. -/
def H1 : Prop :=
  ∀ L : ℕ, 15 ≤ L → ∀ a b : ℕ → ℕ, ∃ i : ℕ, i < L ∧
    ∀ p : ℕ, p.Prime → p%4 = 3 → p^5 < (32*(L+1))^2 →
      i%p ≠ a p ∧ i%p ≠ b p

/-- Extending the cutoff from N^(1/5) to N^(2/5) retains at least one third. -/
def H2 : Prop :=
  ∀ N : ℕ, N % 4 = 1 → (∃ s t : ℕ, N + 3 = 4 ^ s * (8 * t + 7)) →
    Squarefree N → N % 3 ≠ 2 → 230400 ≤ N →
    let m := fun z : ℕ => (N - z^2) / 4
    let A := (Finset.range (N.sqrt+1)).filter fun z =>
      z%2=1 ∧ z^2<N ∧ N≤5*z^2 ∧ ordCompl[2] (m z) % 4 = 1
    let U := A.filter fun z =>
      ∀ p ∈ (m z).primeFactors, p%4=3 → ¬Even (padicValNat p (m z)) → N < p^5
    let S := A.filter fun z =>
      ∀ p ∈ (m z).primeFactors, p%4=3 → ¬Even (padicValNat p (m z)) → N^2 < p^5
    U.card ≤ 3*S.card

/-- Large prime pairs with a short cofactor occur at most one quarter as
    often as candidates passing the fifth-root test. -/
def H3 : Prop :=
  ∀ N : ℕ, N % 4 = 1 → (∃ s t : ℕ, N + 3 = 4 ^ s * (8 * t + 7)) →
    Squarefree N → N % 3 ≠ 2 → 230400 ≤ N →
    let m := fun z : ℕ => (N - z^2) / 4
    let A := (Finset.range (N.sqrt+1)).filter fun z =>
      z%2=1 ∧ z^2<N ∧ N≤5*z^2 ∧ ordCompl[2] (m z) % 4 = 1
    let U := A.filter fun z =>
      ∀ p ∈ (m z).primeFactors, p%4=3 → ¬Even (padicValNat p (m z)) → N < p^5
    let B := A.filter fun z =>
      ∃ p ∈ (m z).primeFactors, ∃ q ∈ (m z).primeFactors,
        p%4=3 ∧ q%4=3 ∧ p≠q ∧ N^2 < p^5 ∧ N^2 < q^5 ∧
        (5 * (m z / (p*q)))^5 < N
    4*B.card ≤ U.card

-- Legendre's theorem, adapted from A275656 R2.H1 via @Daikine-yurp's R2.H2.R1.
namespace ThreeSquares

open scoped NumberTheorySymbols
open ZMod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L31-L34 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/reductions/oeis-a275656.R2.H2.R1.lean#L652-L655 (via LTS Wiki)
lemma round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, 4 * (f + k * a) ^ 2 ≤ a ^ 2 :=
  ⟨-((2 * f + a) / (2 * a)), by
    nlinarith [Int.ediv_mul_le (2 * f + a) (by omega : 2 * a ≠ 0),
      Int.lt_ediv_add_one_mul_self (2 * f + a) (by omega : 0 < 2 * a)]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L38-L61 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/reductions/oeis-a275656.R2.H2.R1.lean#L658-L681 (via LTS Wiki)
set_option maxHeartbeats 1600000 in
lemma red (a b c d e f : ℤ) (ha : 0 < a) (hA : 0 < a * b - f ^ 2)
    (hdet : a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1) (x y z : ℤ) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y := by
  by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
  · obtain ⟨k, hk⟩ := round_ex f a ha
    have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by nlinarith
    have hlt : b + 2 * k * f + k ^ 2 * a + (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 <
        a + a * b - f ^ 2 := by nlinarith
    obtain ⟨u, v, w, h⟩ := red _ a c e (d + k * e) (f + k * a) hb' (by linarith)
      (by linear_combination hdet) y (x - k * y) z
    exact ⟨u, v, w, by rw [h]; ring⟩
  · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
    · obtain ⟨k, hk⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
      have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by nlinarith
      have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
        nlinarith
      obtain ⟨u, v, w, h⟩ := red a _ b (d + k * b) f (e + k * f) ha hpos
        (by linear_combination hdet) x z (y - k * z)
      exact ⟨u, v, w, by rw [h]; ring⟩
    · obtain rfl : a = 1 := by nlinarith
      obtain rfl : b = 1 + f ^ 2 := by nlinarith
      exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by linear_combination -(z ^ 2) * hdet⟩
termination_by (a + a * b - f ^ 2).toNat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L64-L67 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/reductions/oeis-a275656.R2.H2.R1.lean#L684-L687 (via LTS Wiki)
lemma of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  simpa using red s (δ * m - 1) m 0 1 t (by nlinarith) (by linarith)
    (by linear_combination -m * h) 0 0 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L70-L76 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/reductions/oeis-a275656.R2.H2.R1.lean#L690-L696 (via LTS Wiki)
lemma dir (m r : ℕ) (hm : 0 < m) (h : r % 2 = 1) (hrm : IsCoprime (r : ℤ) m) :
    ∃ p j : ℕ, p.Prime ∧ (p : ℤ) = 4 * (m * j) + r := by
  have := (Nat.odd_iff.2 h).coprime_two_right
  obtain ⟨p, hpr, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq r (by omega : 4 * m ≠ 0)
    ((this.mul_right this).mul_right (Nat.isCoprime_iff_coprime.1 hrm))
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hpr.le).1 hmod.symm
  exact ⟨p, j, hp, by zify [hpr.le] at hj; linarith⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L83-L98 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/reductions/oeis-a275656.R2.H2.R1.lean#L702-L717 (via LTS Wiki)
set_option maxHeartbeats 1600000 in
lemma jac (δ p : ℕ) (e : ℤ) (hp : p.Prime) (hd : (δ : ℤ) ∣ 1 - e * p)
    (h : e = -1 ∧ δ % 4 = 1 ∨ e = -2 ∧ (δ % 8 = 1 ∨ δ % 8 = 3))
    (h4 : p % 4 = 1 ∨ δ % 4 = 3 ∧ p % 4 = 3) : ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + δ := by
  have e1 := jacobiSym.mod_left' (Int.modEq_iff_dvd.2 hd).eq
  have hδ : Odd δ := Nat.odd_iff.2 (by omega)
  rw [jacobiSym.mul_left, jacobiSym.one_left] at e1
  have hJ : J(-δ | p) = 1 := by
    rw [jacobiSym.neg _ (Nat.odd_iff.2 (by omega : p % 2 = 1)),
      ← jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp only [jacobiSym.at_neg_one hδ, jacobiSym.at_neg_two hδ, χ₄_nat_eq_if_mod_four,
        χ₈'_nat_eq_if_mod_eight] at e1 ⊢ <;> split_ifs at e1 ⊢ <;> omega
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨t, rfl⟩ := intCast_surjective r
  exact ⟨t, (intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast at hr ⊢; rw [sq, ← hr]; ring)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L101-L106 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/reductions/oeis-a275656.R2.H2.R1.lean#L720-L725 (via LTS Wiki)
lemma caseE (m r : ℕ) (h : m = r + 1) (hr : r % 4 = 1) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  obtain ⟨p, j, hp, hj⟩ := dir m r (by omega) (by omega) ⟨-1, 1, by omega⟩
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by push_cast; linarith
  obtain ⟨t, s, hts⟩ := jac (4 * j + 1) p (-1) hp ⟨m, by linarith⟩ (by omega) (by omega)
  exact of_sqrt m (4 * j + 1 : ℕ) t s (by omega) (by linarith [hp.pos]) (by rw [hz]; exact hts)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L110-L119 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/reductions/oeis-a275656.R2.H2.R1.lean#L728-L737 (via LTS Wiki)
lemma caseO (m c r : ℕ) (hm : 0 < m) (hcm : c * m = 2 * r + 1)
    (h : c = 1 ∧ r % 4 = 1 ∨ c = 3 ∧ r % 2 = 1) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  obtain ⟨p, j, hp, hj⟩ := dir m r hm (by omega) ⟨-2, c, by linarith⟩
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by push_cast; linarith
  obtain ⟨t, s, hts⟩ := jac (8 * j + c) p (-2) hp ⟨m, by linarith⟩ (by omega) (by omega)
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' s
  · exact of_sqrt m (8 * j + c : ℕ) t k (by omega) (by linarith [hp.pos])
      (by linear_combination hts - k * hz)
  · exact of_sqrt m (8 * j + c : ℕ) (t + p) (k + t + p / 2 + 1) (by omega) (by linarith [hp.pos])
      (by linear_combination hts + ↑p * (by omega : (p : ℤ) = 2 * (p / 2) + 1) - (k + t + p / 2 + 1) * hz)

end ThreeSquares

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L123-L138 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/reductions/oeis-a275656.R2.H2.R1.lean#L742-L757 (via LTS Wiki)
private lemma legendre :
    ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  refine fun m => Nat.strong_induction_on m fun m ih hm => ?_
  obtain rfl | h0 := Nat.eq_zero_or_pos m
  · exact ⟨0, 0, 0, rfl⟩
  by_cases h4 : m % 4 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
    obtain ⟨u, v, w, h⟩ := ih k (by omega) fun ⟨s, t, hst⟩ => hm ⟨s + 1, t, by rw [hst]; ring⟩
    exact ⟨2 * u, 2 * v, 2 * w, by rw [← h]; ring⟩
  · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
    obtain ⟨u, v, w, h⟩ : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
      by_cases he : m % 4 = 2
      · exact ThreeSquares.caseE m (m - 1) (by omega) (by omega)
      · by_cases h3 : m % 8 = 3
        · exact ThreeSquares.caseO m 1 ((m - 1) / 2) h0 (by omega) (by omega)
        · exact ThreeSquares.caseO m 3 ((3 * m - 1) / 2) h0 (by omega) (by omega)
    exact ⟨u.natAbs, v.natAbs, w.natAbs, by zify; simpa using h⟩

-- The three-square reduction below is adapted from reductions/oeis-a275656.R2.lean
-- by @jmillertasirio, with the reflection and averaging ideas of @wzwzwz9394.
-- Here the proved Legendre lemma above replaces the earlier hypothesis.

lemma mod4sq (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [Nat.pow_mod]
  have : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 4 <;> norm_num <;> omega

lemma mod3sq (a : ℤ) : a ^ 2 % 3 = if a % 3 = 0 then 0 else 1 := by
  rw [sq, Int.mul_emod]
  have h : a % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  have l : 0 ≤ a % 3 := Int.emod_nonneg _ (by decide)
  interval_cases e : a % 3 <;> norm_num

lemma threeParity (m : ℕ) (hm : m % 4 = 1) :
    ∃ a b c : ℤ, a % 2 = 0 ∧ b % 2 = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = m := by
  have ok : ¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7) := by
    rintro ⟨_|s, t, e⟩
    · simp only [pow_zero, one_mul] at e
      omega
    · rw [pow_succ', mul_assoc] at e
      omega
  obtain ⟨a,b,c,eq⟩ := legendre m ok
  have pat : (a % 2 = 0 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ c % 2 = 0) ∨
      (b % 2 = 0 ∧ c % 2 = 0) := by
    have := mod4sq a
    have := mod4sq b
    have := mod4sq c
    omega
  have eq' : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = m := by exact_mod_cast eq
  rcases pat with h|h|h
  · exact ⟨a,b,c,by omega,by omega,eq'⟩
  · exact ⟨a,c,b,by omega,by omega,by linarith⟩
  · exact ⟨b,c,a,by omega,by omega,by linarith⟩

lemma fromCone {m : ℕ} {a b c : ℤ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (e : a^2 + b^2 + c^2 = m) (h : (m : ℤ) ≤ 5*c^2) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = m + 4 := by
  obtain ⟨x,rfl⟩ : (2:ℤ) ∣ a := by omega
  obtain ⟨y,rfl⟩ : (2:ℤ) ∣ b := by omega
  have hx : x.natAbs ≤ c.natAbs := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)]
    zify
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg y]
  have hy : y.natAbs ≤ c.natAbs := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)]
    zify
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg x]
  rcases le_total x.natAbs y.natAbs with hxy|hyx
  · refine ⟨1,_,_,_,hxy,hy,?_⟩
    zify
    rw [sq_abs, sq_abs, sq_abs]
    linarith
  · refine ⟨1,_,_,_,hyx,hx,?_⟩
    zify
    rw [sq_abs, sq_abs, sq_abs]
    linarith

/-- The matrix with rows (2,-1,-2), (-1,2,-2), (2,2,1), divided by 3.
It preserves the length and the parity pattern. -/
lemma reflect {m a b c : ℤ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (e : a^2 + b^2 + c^2 = m) (d : (a+b-c) % 3 = 0) :
    ∃ x y z : ℤ, x % 2 = 0 ∧ y % 2 = 0 ∧ x^2 + y^2 + z^2 = m ∧
      3*z = 2*a + 2*b + c := by
  let t := (a+b+2*c)/3
  have ht : 3*t = a+b+2*c := by unfold t; omega
  refine ⟨a-t,b-t,2*t-c,by omega,by omega,?_,by omega⟩
  linarith only [e, congrArg (fun u : ℤ => 2*t*u) ht]

lemma mod3sign (a b : ℤ) (ha : a%3 ≠ 0) (hb : b%3 ≠ 0) :
    (a+b)%3 = 0 ∨ (a-b)%3 = 0 := by
  rcases (show a%3 = 1 ∨ a%3 = 2 by omega) with u|u <;>
    rcases (show b%3 = 1 ∨ b%3 = 2 by omega) with v|v <;> omega

lemma divisible {m : ℤ} (hm : m % 3 = 2)
    (bad : ∀ x y z : ℤ, x % 2 = 0 → y % 2 = 0 → x^2+y^2+z^2 = m → 5*z^2 < m)
    {a b c : ℤ} (ha : a % 2 = 0) (hb : b % 2 = 0) (e : a^2+b^2+c^2 = m) :
    c % 3 = 0 := by
  by_contra hc
  have ea : |a| % 2 = 0 := by rcases abs_choice a with h|h <;> omega
  have eb : |b| % 2 = 0 := by rcases abs_choice b with h|h <;> omega
  have em : |a|^2+|b|^2+c^2 = m := by simpa only [sq_abs] using e
  have hd : (|a| + |b|) % 3 ≠ 0 := by
    have s := mod3sq |a|
    have t := mod3sq |b|
    have u := mod3sq c
    split_ifs at s t u <;> omega
  obtain ⟨v, hv, dv⟩ : ∃ v : ℤ, v^2 = c^2 ∧ (|a| + |b| - v) % 3 = 0 := by
    by_cases h : (|a| + |b| - c) % 3 = 0
    · exact ⟨c,rfl,h⟩
    · exact ⟨-c,by ring,by have := mod3sign _ _ hd hc; omega⟩
  obtain ⟨x,y,z,hx,hy,ez,hz⟩ := reflect ea eb (m := m) (c := v) (by rw [hv,em]) dv
  have p := bad a b c ha hb e
  have q := bad x y z hx hy ez
  have uv : m ≤ (|a|+|b|)^2+v^2 := by
    nlinarith only [em,hv,mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  have cmp := sq_nonneg (z+v)
  have hsq := congrArg (fun u : ℤ => u^2) (show 3*z-v = 2*(|a|+|b|) by omega)
  linarith only [p,q,hv,uv,cmp,hsq]

lemma reflectCone {m : ℤ} (hm : m % 3 = 2) {a b c : ℤ}
    (ha : a % 2 = 0) (hb : b % 2 = 0) (e : a^2+b^2+c^2 = m) (hodd : m % 4 = 1) :
    ∃ x y z : ℤ, x % 2 = 0 ∧ y % 2 = 0 ∧ x^2+y^2+z^2 = m ∧ m ≤ 5*z^2 := by
  by_contra! bad
  have step (k : ℕ) : ∀ x y z : ℤ, x % 2 = 0 → y % 2 = 0 → x^2+y^2+z^2 = m →
      (3:ℤ)^k ∣ z := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x y z hx hy eq
      have hz := divisible hm bad hx hy eq
      have s := mod3sq x
      have t := mod3sq y
      have u := mod3sq z
      obtain ⟨w, hw, ew, dw⟩ : ∃ w : ℤ, w % 2 = 0 ∧ w^2 = x^2 ∧ (w+y)%3 = 0 := by
        by_cases h : (x+y)%3 = 0
        · exact ⟨x,hx,rfl,h⟩
        · refine ⟨-x,by omega,by ring,?_⟩
          have hxy : x % 3 ≠ 0 ∧ y % 3 ≠ 0 := by split_ifs at s t u <;> omega
          have := mod3sign _ _ hxy.1 hxy.2
          omega
      obtain ⟨r,s₁,t₁,hr,hs,et,dt⟩ :=
        reflect hw hy (m := m) (c := z) (by rw [ew,eq]) (by omega)
      obtain ⟨r',s₂,t₂,hr',hs',et',dt'⟩ :=
        reflect hw hy (m := m) (c := -z) (by rw [ew,neg_sq,eq]) (by omega)
      have dv := dvd_sub (ih r s₁ t₁ hr hs et) (ih r' s₂ t₂ hr' hs' et')
      have dd : (3:ℤ)^(k+1) ∣ 2*z := by
        rw [pow_succ', show 2*z = 3*(t₁-t₂) by omega]
        exact mul_dvd_mul_left _ dv
      exact (show IsCoprime ((3:ℤ)^(k+1)) 2 from
        (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩).pow_left).dvd_of_dvd_mul_left dd
  have ne : c ≠ 0 := by
    rintro rfl
    obtain ⟨u,hu⟩ : (2:ℤ) ∣ a := by omega
    obtain ⟨v,hv⟩ : (2:ℤ) ∣ b := by omega
    have : m = 4 * (u^2 + v^2) := by rw [← e,hu,hv]; ring
    omega
  have h := Int.natAbs_dvd_natAbs.mpr (step c.natAbs a b c ha hb e)
  rw [Int.natAbs_pow] at h
  exact (Nat.not_le.mpr (Nat.lt_pow_self (by decide : 1 < (3:ℤ).natAbs)))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) h)

/-- For a rotation of odd scale p find a quaternion of norm p whose two
pairs of coordinates each contribute at least one sixth of p. -/
lemma balance (p : ℕ) (hp : 3 ≤ p) (ho : p % 2 = 1) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p ∧ 2*(a^2+b^2-c^2-d^2)^2 ≤ (p:ℤ)^2 := by
  by_cases small : p < 24
  · interval_cases p <;> try norm_num at ho
    · exact ⟨1,0,1,1,by decide⟩
    · exact ⟨1,0,2,0,by decide⟩
    · exact ⟨1,1,2,1,by decide⟩
    · exact ⟨2,1,2,0,by decide⟩
    · exact ⟨1,1,3,0,by decide⟩
    · exact ⟨2,0,3,0,by decide⟩
    · exact ⟨2,1,3,1,by decide⟩
    · exact ⟨2,2,3,0,by decide⟩
    · exact ⟨3,1,3,0,by decide⟩
    · exact ⟨2,2,3,2,by decide⟩
    · exact ⟨2,3,3,1,by decide⟩
  let s := Nat.sqrt (p/6)
  have ls : s*s ≤ p/6 := Nat.sqrt_le _
  have us : p/6 < (s+1)*(s+1) := Nat.lt_succ_sqrt _
  have hs : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  obtain ⟨a,ha,hb,pa⟩ : ∃ a : ℕ, s+1 ≤ a ∧ a ≤ s+2 ∧
      (p % 4 = 1 ∧ a % 2 = 0 ∨ p % 4 = 3 ∧ a % 2 = 1) := by
    by_cases he : s % 2 = 0
    · by_cases h : p % 4 = 1
      · exact ⟨s+2,by omega,by omega,by omega⟩
      · exact ⟨s+1,by omega,by omega,by omega⟩
    · by_cases h : p % 4 = 1
      · exact ⟨s+1,by omega,by omega,by omega⟩
      · exact ⟨s+2,by omega,by omega,by omega⟩
  have lo : p ≤ 6*a^2 := by
    have h := Nat.mul_le_mul ha ha
    rw [sq]
    omega
  have hi : 3*a^2 ≤ 2*p := by
    have h := Nat.mul_le_mul (show a ≤ 2*s by omega) (show a ≤ 2*s by omega)
    nlinarith [show 6*(s*s) ≤ p by omega]
  have ok : ¬∃ i j : ℕ, p-a^2 = 4^i*(8*j+7) := by
    have := mod4sq a
    rintro ⟨_|i,j,e⟩
    · simp only [pow_zero,one_mul] at e
      omega
    · rw [pow_succ' 4, mul_assoc] at e
      omega
  obtain ⟨u,v,w,uvw⟩ := legendre _ ok
  obtain ⟨b,c,d,e,hb,hc⟩ : ∃ b c d : ℕ, a^2+b^2+c^2+d^2 = p ∧ b ≤ c ∧ b ≤ d := by
    rcases le_total u v with h|h
    · rcases le_total u w with g|g
      · exact ⟨u,v,w,by omega,h,g⟩
      · exact ⟨w,u,v,by omega,g,by omega⟩
    · rcases le_total v w with g|g
      · exact ⟨v,u,w,by omega,h,g⟩
      · exact ⟨w,u,v,by omega,by omega,g⟩
  have hn : 6*(a^2+b^2) ≤ 5*p := by nlinarith
  have ee : (a:ℤ)^2+b^2+c^2+d^2 = p := by exact_mod_cast e
  refine ⟨a,b,c,d,ee,?_⟩
  zify at hn lo
  let r : ℤ := (a:ℤ)^2+b^2-c^2-d^2
  have hr : 0 ≤ (2*(p:ℤ)-3*r)*(2*(p:ℤ)+3*r) := by
    apply mul_nonneg <;> dsimp [r] <;> nlinarith only [hn,lo,ee,sq_nonneg (b:ℤ)]
  dsimp [r] at hr
  linarith only [hr, sq_nonneg ((a:ℤ)^2+b^2-c^2-d^2)]

/-- Apply the integral quaternion matrix (scalar part a, vector part c,d,b).
The first two output coordinates are even. -/
lemma rotate (a b c d x y z : ℤ) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    let w := 2*(c*b-a*d)*x + 2*(d*b+a*c)*y + (a^2+b^2-c^2-d^2)*z
    ∃ u v : ℤ, u % 2 = 0 ∧ v % 2 = 0 ∧
      u^2+v^2+w^2 = (a^2+b^2+c^2+d^2)^2*(x^2+y^2+z^2) := by
  dsimp only
  refine ⟨(a^2+c^2-d^2-b^2)*x + 2*(c*d-a*b)*y + 2*(c*b+a*d)*z,
          2*(c*d+a*b)*x + (a^2-c^2+d^2-b^2)*y + 2*(d*b-a*c)*z,?_,?_,?_⟩
  · rw [← Int.dvd_iff_emod_eq_zero]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega : (2:ℤ) ∣ x) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · rw [← Int.dvd_iff_emod_eq_zero]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (by omega : (2:ℤ) ∣ y) _)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · ring

/-- Average over the four quarter-turns of the first two coordinates.
If z starts too small, one of the four new last coordinates suffices. -/
lemma average {p m u v r x y z : ℤ} (row : u^2+v^2+r^2=p^2)
    (bal : 2*r^2 ≤ p^2) (eq : x^2+y^2+z^2=m) (lo : 5*z^2 < m)
    (h₁ : 5*(u*x+v*y+r*z)^2 < p^2*m) (h₂ : 5*(u*(-x)+v*(-y)+r*z)^2 < p^2*m)
    (h₃ : 5*(u*y+v*(-x)+r*z)^2 < p^2*m) (h₄ : 5*(u*(-y)+v*x+r*z)^2 < p^2*m) :
    False := by
  have w : 0 ≤ (2*(u^2+v^2)-p^2)*(x^2+y^2) :=
    mul_nonneg (by linarith only [row,bal]) (by positivity)
  have g := mul_nonneg (sq_nonneg p) (sub_nonneg.mpr lo.le)
  have e := congrArg (fun a : ℤ => p^2*a) eq
  linarith only [w,g,e,h₁,h₂,h₃,h₄,sq_nonneg (r*z)]

lemma spinCone (p : ℕ) (hp : 3 ≤ p) (ho : p % 2 = 1)
    {m x y z : ℤ} (hx : x%2 = 0) (hy : y%2 = 0) (eq : x^2+y^2+z^2=m) :
    ∃ X Y Z : ℤ, X % 2 = 0 ∧ Y % 2 = 0 ∧ X^2+Y^2+Z^2 = (p:ℤ)^2*m ∧
      (p:ℤ)^2*m ≤ 5*Z^2 := by
  by_cases ok : m ≤ 5*z^2
  · refine ⟨p*x,p*y,p*z,?_,?_,?_,?_⟩
    · rw [Int.mul_emod, hx]; simp
    · rw [Int.mul_emod, hy]; simp
    · rw [← eq]; ring
    · linarith only [mul_le_mul_of_nonneg_left ok (sq_nonneg (p:ℤ))]
  obtain ⟨a,b,c,d,ep,bal⟩ := balance p hp ho
  by_contra! bad
  have fail (i j : ℤ) (hi : i%2 = 0) (hj : j%2 = 0) (ij : i^2+j^2+z^2=m) :
      5*(2*(c*b-a*d)*i + 2*(d*b+a*c)*j + (a^2+b^2-c^2-d^2)*z)^2 < (p:ℤ)^2*m := by
    obtain ⟨u,v,hu,hv,h⟩ := rotate a b c d i j z hi hj
    rw [ep,ij] at h
    exact bad u v _ hu hv h
  exact average (by rw [← ep]; ring) bal eq (lt_of_not_ge ok)
    (fail x y hx hy eq) (fail (-x) (-y) (by omega) (by omega) (by simpa using eq))
    (fail y (-x) hy (by omega) (by rw [neg_sq,add_comm (y^2),eq]))
    (fail (-y) x (by omega) hx (by rw [neg_sq,add_comm (y^2),eq]))

lemma nonsquarefree {N : ℕ} (hn : N % 4 = 1) (hs : ¬Squarefree N) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = N + 4 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,q,rfl⟩ := hs
  have po : p % 2 = 1 := by
    by_contra h
    have pp := mod4sq p
    rw [sq] at pp
    rw [Nat.mul_mod, pp] at hn
    have : p%2 = 0 := by omega
    simp [this] at hn
  have qo : q % 4 = 1 := by
    have pp := mod4sq p
    rw [sq] at pp
    rw [Nat.mul_mod, pp, po, one_mul, Nat.mod_mod] at hn
    exact hn
  obtain ⟨x,y,z,hx,hy,hz⟩ := threeParity q qo
  obtain ⟨X,Y,Z,hX,hY,hZ,hb⟩ := spinCone p (by have := hp.two_le; omega) po hx hy hz
  apply fromCone hX hY (c := Z)
  · push_cast
    rwa [← sq]
  · push_cast
    rwa [← sq]

lemma orderThree (a b c : ℕ) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ x^2+y^2+z^2 = a^2+b^2+c^2 := by
  rcases le_total a b with ab|ab
  · rcases le_total b c with bc|bc
    · exact ⟨a,b,c,ab,bc,rfl⟩
    rcases le_total a c with ac|ac
    · exact ⟨a,c,b,ac,bc,by ring⟩
    · exact ⟨c,a,b,ac,ab,by ring⟩
  · rcases le_total a c with ac|ac
    · exact ⟨b,a,c,ab,ac,by ring⟩
    rcases le_total b c with bc|bc
    · exact ⟨b,c,a,bc,ac,by ring⟩
    · exact ⟨c,b,a,bc,ab,by ring⟩

lemma reduceOrdered (rem :
    ∀ N : ℕ, N % 4 = 1 → (∃ s t : ℕ, N + 3 = 4 ^ s * (8 * t + 7)) →
    Squarefree N → N % 3 ≠ 2 →
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = N + 4) :
    ∀ n : ℕ, 0 < n →
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hd : 4 ∣ n
    · obtain ⟨q,rfl⟩ := hd
      obtain ⟨k,x,y,z,hx,hy,hz⟩ := ih q (by omega) (by omega)
      exact ⟨k+1,x,y,2*z,hx,by omega,by rw [pow_succ,← hz]; ring⟩
    by_cases h : ∃ s t : ℕ, n-1 = 4^s*(8*t+7)
    · have low : 5 ≤ n ∧ n%4 = 1 := by
        obtain ⟨_|s,t,e⟩ := h
        · simp only [pow_zero,one_mul] at e
          omega
        · rw [pow_succ',mul_assoc] at e
          have : 0 < 4^s*(8*t+7) := by positivity
          omega
      let N := n-4
      have eq : n = N+4 := by unfold N; omega
      have hn4 : N%4 = 1 := by omega
      rw [eq]
      by_cases hs : Squarefree N
      · by_cases ht : N%3 = 2
        · obtain ⟨a,b,c,ha,hb,he⟩ := threeParity N hn4
          obtain ⟨u,v,w,hu,hv,hw,hw'⟩ := reflectCone (by omega) ha hb he (by omega)
          exact fromCone hu hv hw hw'
        · exact rem N hn4 (by rwa [show N+3 = n-1 by omega]) hs ht
      · exact nonsquarefree hn4 hs
    · obtain ⟨a,b,c,e⟩ := legendre (n-1) h
      obtain ⟨x,y,z,hx,hy,hz⟩ := orderThree a b c
      exact ⟨0,x,y,z,hx,hy,by rw [pow_zero,one_mul]; omega⟩

/-- A block of base-512 triples, packed low digit first, for
    N+3 = a*(8*t+7). The exceptional input 113 uses k = 2. -/
lemma certBlock (a off count packed : ℕ)
    (test : (List.range count).all (fun i =>
      let v := packed / 134217728^i
      let x := v % 512
      let y := v / 512 % 512
      let z := v / 262144 % 512
      let n := a * (8*(off+i)+7)+1
      decide (n = 113 ∨ x ≤ y ∧ y ≤ z ∧ 4*(1+x^2+y^2)+z^2 = n)) = true)
    (t : ℕ) (lo : off ≤ t) (hi : t < off + count) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = a * (8*t+7)+1 := by
  have h := List.all_eq_true.mp test (t-off) (List.mem_range.mpr (by omega))
  dsimp only at h
  have e := of_decide_eq_true h
  rw [Nat.add_sub_of_le lo] at e
  rcases e with e|⟨e,g,f⟩
  · rw [e]
    exact ⟨2,0,1,9,by decide⟩
  · exact ⟨1,_,_,_,e,g,by rw [pow_one]; exact f⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma row1 (t : ℕ) (ht : 4 * (8*t+7) < 230403) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 4 * (8*t+7)+1 := by
  by_cases h0 : t < 128
  · exact certBlock 4 0 128 10303188917362165513173319764087979193807008934480065498978131356038650702439863970223878789755264945153721829847488857952174834186916345714295616499431448753658738363097548945831693003225031352617706439958979654758748139292736083846878335056356340354621412449313899419473115487361647816662227342758630315282148517865041280895504246112412027451453703762196920492597578823308726778941113249552254674240736404112610754880424674224579876739922575858466195402916073119462473639608644166934304447868078247467214744789436303836739712630945993227637131089307730683356607202166911304263237520172059429821559045706664220960090293636582997032016411223637298202135082887188339774092260943471300777138818288538042659997815148299455299134684839108082913593215460404274860189480269682962383519562233267054385503693433902636260893979620721810115104524142335798547548166110805234006970962273293761545910612639923449786695720573358907947664733998249804748992911192325978853908873517869639967524787475334552758663726791097492137815255274933982232050387387392 (by decide +kernel) t (by omega) (by omega)
  by_cases h128 : t < 256
  · exact certBlock 4 128 128 17467112649806264808445763304572315101442088800221276873941474444528425875551285029023333875595509337687258510854038787803708491837661836735617796242742700797892636673889748813608346822827453466826754063194552329942254905432543891075713249383626619352573478635132709054986559437085673367564742700582732145031793321309175560053058905006870742595463787741204593515120460242805989632450771592072615124402800917155849627474069957974466407309534606115846199662599657790275029374202377793917055095142576576436409317844467133129915129505246885471717813387014268606421587551065928991627105434171602815317164915473332231714624450813508162915877291566169919570111309512157754903119438499946912251455681739853436425796829573256927750323070766021358477602301148225890106370636547285971430009971389134235205278995250033000080949353717075824472789415911617038735377108316823790522164556502940446004537226930895656887175010667910840075898000676951314421217509737037247761634474079925776803510422159505854741638033265309269534624757919696440907982225815558 (by decide +kernel) t (by omega) (by omega)
  by_cases h256 : t < 384
  · exact certBlock 4 256 128 22840054586371573444871195581628951169784896965344986190040398848342082296398474432688611417752018029480847178437663262064116752688184894661107220564567492373834387003924762799515846388417780815900853867879377025325161059914130606014012380049886215659802770719104230297006050590650472598152348652781551190480305280516297637358231920498609664980071483872881945187809057527755430006526838771818158799844925855594421979407211147028366083009841578415524536238601673479098390873636003386282829886415180899811424849296704747455269120665057098342581753128835784495626222675449229527342606374296661044300958163730272212725424735817528314994779828088121101808726001963046875834838419691016946980400183578588559796451216375181025378541305819648841131547801775457482513589379094617238123308874736238513073733313237040680571535866927491906140892853057634588261634806318649386091867911298254646684910786436506967639603132703830635728700954433454631628304532461733155872831960500392057734485159862252206967580498910807025538777182143532505925365871690766 (by decide +kernel) t (by omega) (by omega)
  by_cases h384 : t < 512
  · exact certBlock 4 384 128 24636275746039632314121419206595569434930467490304050908821409319376961457251944221326947032960494136964029836159748194297425083318499087865660748325546969857863085082008311268819689194086369536670040422745502330244606748098144802468040814594776684720941965269614661966403230116894072338517999100247150095045092356187972410081791308048165490313975981662162438995231327852148630223111482802983781741167943815270707220075967601408931557381217274410425263874871957933039555842922493783014456320435346844916307624651323274755774632155026783108596643917508061835429141584661999282519792317358487524497672148963976687113472161484979208034277778215934178920383812922510987522728981228324900193813037075118068804278494785722359793195075953305861062871777964309683120579457075728414141470058912516781849637473510638667418208353559104983323997780964426495718044864551328627924344840819907642383624159221582626430298141323736617018208418018752049478888430358140490398531275996905710782364727205733934474939370771048112367713831320147527549321469510171 (by decide +kernel) t (by omega) (by omega)
  by_cases h512 : t < 640
  · exact certBlock 4 512 128 33580699142328523680631033247712795913256702358758596954463722444448635953162210996345560485638682468877315367462480113392691983673522872679887020338486233422769749959053598498937346445347843337773163631454788691195318033728357967721483208570553613575137098991466026452694889036467803892968716034707614169825271999368157098866622298556082766613985971690994810593854813736433189612655148414589764170330881300798432954927469705916022949389135102895578381940187283420629356153818670194782768727134432253894433866533820628694408802332019542013427958386926258804761349075322657679451740274836533296584977710850968996201474188137597904138815997569484109607751816812792395210941114190467608914550654797401335384689568399461291503126253582778298337265519052361533286366453083212595854096810563939282108175731533578348602463635177473756173920292818047139077536084461209679534953662983997874674248850568618074781011444914879192650057469442783825572171657426345004245235879151086222297739326709744535245338112519890312111444312646451325490699408008222 (by decide +kernel) t (by omega) (by omega)
  by_cases h640 : t < 768
  · exact certBlock 4 640 128 31803668472641789329241197865372545513472237109880670446734394898142173455834541738468203680202044750537323299655205881953114183264472633719551006784940893985469523183581498153050956508472420958040638335309962906255264269158438443767882770831273706145161851203904743010994943211834740758751447679993187255722847203847985634653430408071079271131463179912905992147114873727388962913786752311518675565402252200059871318190595522703417922863491995415072589243368569914850090128659545238538945493096290697271272555657314677747314988338566701205024115376424887614090801577554454450036831682708848860232272879469095286316647491128134035882178799332098877958789178136010182420270931869861132385989287297758468456460840564234621876273914185031119932892869191126227879083728691374083326782701215659666684923409066203190979816375065480340595936138248730813631355643383780580048736328680875375693747274054798230163132925503339532839805444351263609086867497573229209240461244626975351454231443830771943112758124460093881372038438903294851048523601571357 (by decide +kernel) t (by omega) (by omega)
  by_cases h768 : t < 896
  · exact certBlock 4 768 128 31800226833364837756163712724044025445745914716032640881684908638605388136546917206219280059908296148194645113722288881783545576043652922205238253580471545948468574215107770436432153090701025422513623778551118632289489038821055767671542260348926048608684381032519137793571661815176018755776491908076338346717706260827200931917454505579288489190275765175065499451762047769181367394027019968009579379646127814023010477972713396012266263147600144789705167286832216988226814518751829986066813346266920181502390298145418654371168086284763906103045633129449845597650693759091549046737769762689502292734288911752235150953207001153036493595513054976107967832495554057827534049031600404207985135382297464113572698042422400775610559333722599219655832513629241087350175865655122062908152482916622579835349889780259545338395454752992143233939335670117138732192755686187289660597096819834179881271956855674688630296031668056078648807029663561290573964785259139438318162740621844207804638780467418967652019965683873314558110580501270558781971830062476336 (by decide +kernel) t (by omega) (by omega)
  by_cases h896 : t < 1024
  · exact certBlock 4 896 128 33594698022947446248953659939404269856344391504075091699878346768186601918458482895596983117178622775300617504602917953900192118236728710937426361281110615730830326295530978931773735846297890473251283637112391263225658458153225484514678235118223871720365388871909456739313966762680353934018067679746776632278703242892007444275235321084108830254743390156201652085530956696189049007846470319263970896746630004669135679517560361848930947386131317153256937383152263051647337720367857581275720552775879356107428333876011366254341687969274811028768909186965655427703610123597470768714742673491790017541181414162457858826896093739414283310927672135028281171531142899350392378885679475557803177474379616818178800362206918280068890190896151587932047326496097644555167890746446284066950947323452644704161984786535313520244384234869447114468420893081795381759288579864839431964162469077787717102802759193419534749745537151505554926757813833269594690715908381867971232179739154386404801249545387144022791514752399729933052268213166348170700530113081398 (by decide +kernel) t (by omega) (by omega)
  by_cases h1024 : t < 1152
  · exact certBlock 4 1024 128 37166206790930193622646433356808607196799847470979390246413262439719860334905839814012822428423716308837327046010200458644814276913340164034247154149314221993349741145527612831635013324860248755646219889179657816452233184331590364312677071751421181887231967677942379332630229022498626898221170040266856138083026593244346784267668307448645037662100516877450622555336612508654660376038317801891724422782376869440488092487969987174313303494147445608030416192239933971249645012821213571349675365332890075128223050608203814742993897794056202906114067254867506687617881796795313013748175254342349633871017175200891652871599369040693524808806105190166365761234940763505476970999115805734153205137681133242373578955790405690128803765850806076484736836272763977439555153655074951467409898794219372466787574098458375277213801935441897608156440255928957511394008362473492803153477730267024545653810542141908715764516312087184346597983146951271104490856853662076607075272311025061202825346699754918372646273165714448756632308199829056289840189225081361 (by decide +kernel) t (by omega) (by omega)
  by_cases h1152 : t < 1280
  · exact certBlock 4 1152 128 31802017642514804698037762319908974736496211954542374403016136126645033444663697833521395625435361274422340536656179142267458940877762450974640392739062667700029893313405412806030483583855769353233283445033145096127670654549982242453422272928119314353140407080745966699554827535910008011177016003714120506030747342450685610349550077791420362398151320287089983615198441707730311387038463758465204287494419971969761959818535260907686256627318604809063197809339901521547622244385428449039746810065888404760940108523648404054886153221197448961329194596612594478745653273542305071631587997353534082664469626880947971394514613494797663215918079138996099057009307262432236870185160198622073259766050022030403738392547362180097505707300899528751186586359802268808293619809577724382340816511461356070524121390284994222455661785190077992595519455354762707525324307080934305967362700080156056479170312674210233525775729969499037848878341406264990618293578813353469771172666961625880752801453766829699114571284748066559698408477438886298643173823253558 (by decide +kernel) t (by omega) (by omega)
  by_cases h1280 : t < 1408
  · exact certBlock 4 1280 128 37171463229898299759668008814983308435840854218979670598148767668495366459282537355820567085118370353691591528547227535307855259620834945144946813740869828892758104035743975823134400438150248979305414210622671590888463580696826530484446570583416034060381642871268584254663501334886316093840312948274035877165219743410501072359454912883068632855006787886277977218367410800063722690602747705789049471807172041691234079920667311026819448451454752685785222498201130956797262679768820550236961981467968412749719130855229114283046171007155840051449392067433525968368415150273874619240577971710752542964317594420861065689365174400982346641980543940058561026328713616178495796337316111834556025880351604354883708023509865989095998984370030785042940313924132637412294005802876402155483882523582835697915192498777312034169779367018757539043625460315563200354835811843533405614214556579368141231972473197539632067488551020669633121346391609433395805612063051978060277332871178216538655344902975481688965775983475274452574416754215686544965826256865857 (by decide +kernel) t (by omega) (by omega)
  by_cases h1408 : t < 1536
  · exact certBlock 4 1408 128 40763867941182477849897345798880151409925737145839073977848901689612108699333120213614232487329871985915242536726463184724969931623909730289098258437081129275364063542283932782087669357625580861574711548603587382700495360062820771136594584230248314844724583250346737404121772966096512578570275201402515634277681424378996873137805399258694512084388537705546510711894888945326013886250098372698044575517799432357968049895505955339300159214528589311558095459556909775339463616969288845937021251712091712086848602785572808772613324369114433196894885137300945368426101260533261197040080648058625765101121999417745669303836622132567351527657167103587297384872269710082334554439719816083566572796739273710698762545264878491599698224147921402672892937528624002996570172117394146937283097790898127229489257831665706439057765316065803117118354090974775758897898082297505474801515362396917917682225370369544786315172133370210731522046050707294515939973349069510091410436007575032133783167465455454127126317895710983130177421825987794395630722844242469 (by decide +kernel) t (by omega) (by omega)
  by_cases h1536 : t < 1664
  · exact certBlock 4 1536 128 40760402344688082821121159250954472192648423931392424070280082403430407346661867658105726555678498279409197621900240579418243119126953089328700265383423646024357671826940130306879718252063759087140162097844256073663437275197605315361613579133202220110127787977039544409296431075516153516118803080672651420747114685519294877859121329888017087940044946957894535479607694991361474023323830942705412471716612160903240006974924187001424733902771903682959795087109325072202663793187586108278840528706779420847357002749821303346557326508354858266774474336025993269252316926210736688643317594514812488141504404980761010730201112037882287556471978618876744902151477566094301486639014993732750732336889833139748097282983280238230975061367623875257749073002326488804692517273363827065317379026503876557796637610540949060167294914740170091909033006604815007001435289958304439039788800588347840533871033169597573940655967768350645684934553844725186901546142401104429969826305815768938095338202803428616838587034498153128785668976136903548147704492496962 (by decide +kernel) t (by omega) (by omega)
  by_cases h1664 : t < 1792
  · exact certBlock 4 1664 128 54179188957601738540958258128619943169618900324451656748004253649062822703722372752231959769347526735767694288400364120779535746921022649126879688709385777773754244312899329792548219016245712531238998846151682628959136339935012356988793481916130827608318963406476267333788123940462180832704423994572913313446078678519424019335328529476569082405312628146448669091391106540608831866122179475412998185815197307102454524588117822952464000683598030112347013567961977264939288971823170225793425706271014443612104589913082212703955034138915147009483171778276205221231007142140280109344958125797034922786217275985916435701005811732251946775523540060549946148914917651162454182538084566792935674373559362430564945268674489978277757378029599871855359374966444769404549673733648837373718901731026233161653272351131524138189545829514178640445729786888643170300362800006680091004622734005318793115924006019065102577390935291718991092408149724905118781023995290452277129284572066103484209388454762504353992212593049075064574569263120616624662632170043440 (by decide +kernel) t (by omega) (by omega)
  by_cases h1792 : t < 1920
  · exact certBlock 4 1792 128 38971197753747137842795019477875996390129608567547843680866423487634303506042794436612042554501211513233961981099171067342513397025591025538881149268877240469101881943737294995318052321236797102552548922321856634547825592780183726971798996863312680222241370865799321437492486359931642738592188282649786868548928442093035698170612315180834921770895743840872803891181582725640087133631749622221886417455166802738566540462826692995111126191832082494336956471365894739917516948291288640318782717204662708910288517296085315588045752496975094028678522333907520291136026522869088051295179479149163382867491470745642355519449995301099580208552872356191777585342121358235111544575790386029583977655990631678246318632911231690343514674698332713207892383925357832186761337457993075370975401798750663042971930348360154052234202395181186408114455885122342284947220824251909632126781385044157587294483830380826130826383409016892354049275384942229861548525934116495316193770239146109342610999414526655760635196235499119662847747591323724247620525545010737 (by decide +kernel) t (by omega) (by omega)
  by_cases h1920 : t < 2048
  · exact certBlock 4 1920 128 47036236431081098163616773686450897799385761200826587334902177698592589075378065330533730008074126533944360965612727947235200397733337733474841496205679286943464250343469444830880511438749416456420448499180326649257729556862593286316750963398088020155270753083877328127392142758196361498774655573743542772550440764775077797759946400904361118404562552165901974809460187707454142982780429105169801857446786450946029212721037047685103983225794383720256417941972757351795303825651475447911005171904122563612619643908873510780605010992395664710082534564436107371067675774429791371666652231449084120825645390496659650393185148861418728531756697469807345686165814323415870064534495981793188749184283535032010483071002699158270729620997393752401511373409018291576418207491489134200944893474721173889619925459338482771854643469947662243503758715504064096310964988489048098164286325864327144732028429598410038806715114049382031338936788726870146600902336441970795890737746129953583288953464080062205864779091270170203448485350083012242292210404737084 (by decide +kernel) t (by omega) (by omega)
  by_cases h2048 : t < 2176
  · exact certBlock 4 2048 128 47027545028439127932064524841775573565212889710996317971625429211908506376206619766388327882007678300858445383467496830149043352647281584491674366509498994197491910939695213926247706685239272773869094507021647267740206093035277507384216034427005126672687288242980968523775903808382593856176445406311636003128615183873393254255998882062340987072216375282097045471346014762972616097183588763982659695198471171204371867938013173956241449890862401599229651181242047263769978525038798416888192198621898773117911478086045419652249742168504680450086674637841495239075043218262605150729243420702915387963046478072673468896745651762473444122248133757398421962496461543081797227613924706896720873469100024308632189803185749847730938583802836944796672855978093222139926904594703471848173702064007007228256844356942376940759564671872952298040780348527457503411954940635179537411432101369921848050968968114207574963150370331848218659410853849787130937342295525403756765399560760750240619171940853392717927337990562116779813763765461496830418381506918474 (by decide +kernel) t (by omega) (by omega)
  by_cases h2176 : t < 2304
  · exact certBlock 4 2176 128 53307681878372602788639931257157567595630792546882941519745089650982308635111113508122480303475043973810618215451853290094098150597795112993416165026752001442330374230207694387201058084250747674997633564191056074113533218736029689525837003320502793300053625159693705026110484258136624762606795127154194473375707089590931499277807622898630353131070424089385925521844191100355512670709211944784675071847288186043247143798776608844881500384797927560483655000292115023539853612066064217534218094202548851771511255760963770108158957114417578331252040368640208057989624718658299845664453361406490022048202569158333738642162576750030471779788169304326208464099848649134466266311466971245492316201956879659268470149539372920386340217134707734662199459982426280944408113638591415540017982750107257267930209116012047759463619130133249865904157077131266108960190765961749151897685367434866987104029040949749270960167845530385434752047323103891805334484103172267337973837354100781793346469450476937309482423401403051051117296608017887241181440333101136 (by decide +kernel) t (by omega) (by omega)
  by_cases h2304 : t < 2432
  · exact certBlock 4 2304 128 47929585893764376609364707806787229157692298481101479383779924519591872955417838680337352332051769999454495586715830047880176225521921491032903968367767159150615602157111520973125688807649207914608520204903204410544373404308757486922043292661291911559919732575286535683197021631620202115073462163801543623026724947171087143512641838561865375927307660534797988470484674463706097074863757642158415233627796186204247409815359040985204457914367514313055157671629453953930227949915360351506781433331146671674760875757373977616705802342993812417003567624231960078602232732746642800956821683305972404153846567653513030000110095891418670331965850564619483621743036375266165050950632805612745441638429291546409792222750932316583513416497786138853307064850818879148062278482275849803374642243352362908883092511247957533871187752342146995289424864578397566765789546067848972534063797191890733183236576521656240742149799126571112399758065968800175519813442633565237810344581580479092145590315541366576454951077815721566189442598589248858916609565449270 (by decide +kernel) t (by omega) (by omega)
  by_cases h2432 : t < 2560
  · exact certBlock 4 2432 128 47031061796881077993830645973364102531166124206528629708004363147164839551929509817060845093093647603780312259736927871242956997052431028031691186801130633344764753591371531944442807214625443236521802113847985694657496527664645336200389465678464615553821956863550871904676863664607729347109612519554334226589075765776032057689493084742817462372673763680485880627304799366905783159317388119929048315839111264454248091083000829678233753412315397320037887358141270954624419887807515559412750527571863991861069024329351114136608064011702444207275708641101966778556395704205166371948140067936291478472536101500031199083796526967360389298755522273423402348662812640389609134286460693897965999354240543906267037892001484477968713426325578574609265016394800579177915392510435381425819312688784788754707431742961248828070837125549514169878666874292597468393625052481756891476041893390550156209851143712289708754950075763582940876389381123020194816243940444319701215033167374224848568050631529393213669590078981813429288548655408895517863339838725691 (by decide +kernel) t (by omega) (by omega)
  by_cases h2560 : t < 2688
  · exact certBlock 4 2560 128 46138634823859704378878941880462801879684325985301236346841899785200175664449423069811135049295905771328301393987444141122907415175353669305758492447779948488969128809702102727294945706592244423695341343824871805944560571128437228117142150190553785604117110078926468284074344846208940488724385324855214677444845702944699818423975416044927741568495668551499669175693617201035461848984464709989637281964683743054487791707009848943527778576772865030009891083000058296082934271542854515234791918160860849124015423339511718859451079018192019700413908928911614690453499334524093550435758585137479873955101804462348284780965968772147794102508249826923690490450545741822506377493952647361890582654546220247406310148216550542312126657024108557264097575271396827954466245267427758633555940280994316489052958331475091865401421415477555618461654623386376639706575593925068845229959172298513400948705843747240744302884335732329926567963439131455699528683498917447204679892442482846116592604768574702086741037003774178059033314220058378854497477296180821 (by decide +kernel) t (by omega) (by omega)
  by_cases h2688 : t < 2816
  · exact certBlock 4 2688 128 54203673487933816739136730307355248537851374723974915948514002382453107885600047481329891398170020544119158726249934852746868134458494004418122144465483677293602383729156266310805611774881922406576132594717631945884129376940837890647246197014130911159909777408607220145712069758903218195741248402110444665676631773894405870130942999427903244156316777792802135946713026786183360184332843156367778945418736750973097549457129892969463272495287858563149844779287530057015317125800688506545985173962528135058660390190268037710634152450019897923788523707622582937778336868487276009868427131595671581828686086930305980971532567589155573048589248762321913921392980897308325732379482876024962898611932643775145731867822853086240009607932902930401516109171861624668769132289961916589088701670634641613271164126721130743879533715649051575232226577126372854844983149643645259293385295248974141664715385916447742174269024647155685731707482067933936559266235962717851937124686600597688095578408021670192822176607956657183584578009674312237791534723686472 (by decide +kernel) t (by omega) (by omega)
  by_cases h2816 : t < 2944
  · exact certBlock 4 2816 128 52404007124493187705752747162219044545454117346277298922771905350246545644715920740410736655297057732095571691138091459493329218035784228927310535838876586658931021859225374322358704687796240273371354544035226675895362965307597349345587097096713801727405403080728539301340378896313512384339355103066569785570163160962367285193456786087168868980813254315188651118837092801488419953456689511001208295362561051821934901713620684974015332309568197395364298232574069633257843043873474402858320335765998376359020435942236501706595316142013108470687420177818437326386432457451736048220315112276575796295920402508455149909700088311311835705543164930913243139721499555074252815303895502787110213384292270248661322972073145068339410379576602344056196901941237871588787908948709515357939872362063132741029267759344960481916179177203240455736330890634209022529682031334291868501601258222354220353940642637125336839842112381873456171150577348689570339486501620293970885359248946839213987825471027527577142915584891869588314130424955690804736927940796494 (by decide +kernel) t (by omega) (by omega)
  by_cases h2944 : t < 3072
  · exact certBlock 4 2944 128 51509837163396330250772453978288058962507180152101023542294610126376588208684727378395071914071804382279764834347212709463085995854273008513349491887187103984793772228420837200024135285199580989116526638324406322406770294588867368745647116820549151124508858918481353868098241715203592947217835126242692606808360063781558955509384478635133120658687078393504110261026853412007688175955623231269732710064190936084170520882371362397162256812508427781926798952766858963359353031618255220689847470489579663373745395073483803571305523258740864822708972280796410310580868243449262652604113252496033897132790431427592324546000379808278709284256719221976362837509776361892867062232727954313791590684907368375390107913497747188132730729326298169993266144819525405287415714743072233701705965222209578378692199572898780780080393165025295446037571152638298882239222765907623757633721791344881187981139840548213083036061372882549737645196538887111390225820027046380898942965332218545786527591005970791972491385577108499603337732836931860104099625548172897 (by decide +kernel) t (by omega) (by omega)
  by_cases h3072 : t < 3200
  · exact certBlock 4 3072 128 53297332863205394539193563896262237916056146857143349210167678902104937015913182743969242758210614662774772526987226319153551945573192597488158170252716212951594061942348914903270498605662024330958040196347037416648134444928529239983408036199444429676243648176978180542558058938034340378659777405852796045551448439530565132089971989939566842609651235985332727986944564138175487114711401078840419863909511132793247930756367421898147242174981873914190015921706675819306285926799014683693835992671682415390885117405295397345784847791562900156796800259339296522324821938251417737651966995937516258278989748947519469291744686669793509251444435649233764565522139977780160584235380050892704336927134303684203366790540388989058044843246509367581241366052563304993697011524225816425738301001159376363577974663972180690081970940039160188941686411172926481284601108681968507380137638491769297475021841263352812580722568471764946967102823832155613730481440112955766601487290567865201645554128325580141196609258842936420484725012106606564647412962226256 (by decide +kernel) t (by omega) (by omega)
  by_cases h3200 : t < 3328
  · exact certBlock 4 3200 128 63149860311784837591779378647468115241729884630103578849157836291749993176541308891771950156691787552568529446324442486787505790139687137364900911120777407402858789389011750787283503662064305978075433886338936669907116422733661432714886265780189141414307445449118251653564603019005355782428062658699370268788420272503576171432359122559542768862237421450976985876463387347093255717483187457045909740745740414367841519304417360359724566295096786721360301654359238104257862132364743226239492035855526679183004801568263992515930249504394370570334805790430037894308178835313421347248203953896628900129591956408184029478109244640912265032315115743503266835295362363837134647368654007175247898580164656224922014761734991058894045130748394862159895848584898407984451535138249086023493426298452790770360444038027444129820066045561677477243325572538501591825792141709224961027588319643884919392414043902779927726210162032489755342219918517349921185296924332517878071561712941739249815548942141091239383897761351054536435351260269700791465053977893984 (by decide +kernel) t (by omega) (by omega)
  by_cases h3328 : t < 3456
  · exact certBlock 4 3328 128 60471687515529766362413904925335348435219759648917396484827894523936954352239510620369494020230673755503832856214415323292543418693015058589266454848045446992692817555601138338027074107508231627377420951866444987194577597707116338511248669567762149228171168233403648374141036010863696153488846252233127835260908208837279966767937441528368497198505644189442850455863154410196858497434997787516769370792614554257487971028435805061206684423079314679946579008992202861246975299133798091044174666494467821977462545716884169393112844967420585321922430651984894315917437246026022686530641140518405242033864945301499216932011542894496233555359697521951222883471338858398663544871841866669855454911531354677806404369880829685839496054824126088645940668678368816672413847311955599865408296448345933597367015472031543596668259595125879962276772312961148695201775962785551220755937373745286220781575197992458552622176720132948348867019717927527431791192288030701632165299453501893872319267093673366756262912598245772425485969903301975099802187049788005 (by decide +kernel) t (by omega) (by omega)
  by_cases h3456 : t < 3584
  · exact certBlock 4 3456 128 62253961013517450435383430892163202519471922951795305588213391369025332311065585742702817383570197012431436789357235078941749642173479312429461790464178782024226862935928298791691480007339081217643370434785682327952099726760621636909014884670890952838677901916998769091579283989791078085450733566054786584863358813071088772348065443309674554993981984813350886769707637571345377212824799074950148982589482590404968766225432055643924157650359877962082411805922200816389709810594543227101615845038334531755135722102864130772685972317948274001565144408973793244872936891616363876048580766094464169328736337699286064267361183798026790221371826550711758326568564575681615454747742555936089027087567483458804192843510171190124687143283895501940741391449490650285343570402567368441500685354225750284511164811444425925518288028775111172528203560886478028745994222580915652925009592214715337239405850363805112441209908768483425149393442238431023300323066090223885293102672533650423459195591167532747065570838516574333119483419261135330640721209517162 (by decide +kernel) t (by omega) (by omega)
  by_cases h3584 : t < 3712
  · exact certBlock 4 3584 128 60459513541023869792753556335751099927517608397421555362944085979532478900835773374875409100462226408964333287014536038313374439672819171525659582737049796993681832783770386026460622880315204765698790735848995711519046581102305337062002508070854122644275083769982730257481207769513176714672435827866638562267966272231400204825741866290588779404289024826714090501349607850854803934318035151883509219180420087373993611625129537314596946607255181304703095250435419873786801211458140823144569401117596388788299081265163705882058911915056871688983999665380893943972249399423895707690097470734784115418767079978603701082837238561394875924967568380636303803935108586927938739236985161143801900440995173632805971746565603436597608768182194531839388718861898462932319995122779722062629764024965997028086226994618119990606640340303731375458597467165441946988009981819565802801619524303891780254358658173433367299212496846336072712940685559729685459268611803351348312982695955657593937379954237487585300296701235621854208090479741784621575339289406059 (by decide +kernel) t (by omega) (by omega)
  by_cases h3712 : t < 3840
  · exact certBlock 4 3712 128 62260946736196586358882465127371171765217001294492741458143935599177995617053233377128418854280666785415310866831526799715404935061702510584326936504195897276679694885886517047345059042692702254546415937384352913823324609477130120355753251564133300983865541959321330218745016617907303033584277009611438114721865960646549559644867063731198049471838430286993839240748091613246109659994011045115144396171410893899361471143851305204159709377304171649408272918035200616146937883657561878478753935418983060239687296710690237925344390857241853340017945029505943399562711260505736575291376403955088109590223072661279067431532945675039658969456826842950372954865507262069067359416124021657829912344117332026126626548078408244283669176238171484298827107936430481055983515616643491717154864441130802885967523929429472065127494240099210929292338362420878138110139530759948193296196638792236261888505876993218501597294464953722958320145965654958447028078967669133410673764088106953131062513155235221296053462820477293450982854812326217385832385664577133 (by decide +kernel) t (by omega) (by omega)
  by_cases h3840 : t < 3968
  · exact certBlock 4 3840 128 61371131004117295028057695031420903698784705847744418254820403554090884460192542157346281173054667161368654367540446590948652217354788470833272158472295292773051309678295906763880446619199377719516382603273343858535180879230000087198727200059308376921984896217038286085254587671324942445886376730802476375533216594366089537221060098816962124233551893380067812435797944891511361641511855261617093720284187592042974917956318078104376754051162823829555199806990007178327600740376531373425416998687572873867190008714561433864592493934635713571313545453286787453652461741127035260429406284416877703499033465140088792511986506799362412015200579095298738403470813585326018769197097399763395746476207405001214212617972642694094650924381592058058411124974313002120065378593594624229975496144794403849402696900230421479968629051157776290754220018967808217524574923883872763566306629128794231001157140369189708539562095932089160306283444680680187851434887517949491598076789182254804919712457797580950715550452560368832408794941512373737509230796927088 (by decide +kernel) t (by omega) (by omega)
  by_cases h3968 : t < 4096
  · exact certBlock 4 3968 128 68507149099916067995640069545522134937861789784100546528321098399729797142547674763023181724622173597716353484641356803384779369328409030062784334931793835669870402671302775611033064983314472881081616051955606185612135109503738796192215589772982708009640410991771320087419607747834524020339662793168753034727572244718013395691904570660331628680258679288100045837858558626349146000165959714683079045491266443621531992326939173627364104508156128526360178550667789718002590304750437576088222698492420109113716188552889350329076285315285515431312502017672657764186001718109582737390565083413538193100675688111436606811417221049450586600572289344590664256822755734059342600833045212215246152346805930342790555337806587251318378593344048938558073670349323109227516010214127294640759340200791179749691091085092037253109651213004992501433772917429118327474479026692119530100850355032116848373641945737989639253965627082135403091532809602782526283826411928779675410319160849823209003633245624795429175236869104362488420821780841508237619575277808754 (by decide +kernel) t (by omega) (by omega)
  by_cases h4096 : t < 4224
  · exact certBlock 4 4096 128 66731868280130105672269715267168542287986892258170277578263114674441696461854405433843132304277901953807546371433337719983460120755240546656920761599505610147967100462285584266396489990953196394439634860210099620279035583790783446209571300929031634291560150976167312270124395654409695819723731626226399316379022202686857957829416434327008928433143896583545450120774715420537416483653678439563790574856857659505737743836576556037857445733638006013495374625866740661650859502189228238571983476719560364258260964062002061662572064367514005073341863931865810430701764622976645431311466066965633873865765791797347731579667193359162113563977715804191271793542339334554212104434170194884561586379824706457525190982391813149453569926240544207112974141652694097006863119216246166262534557472702361545608005774923068234225680742563231457464503557256854026428741043444572742292628062447091778647514185742789288059709694695573558309668110554378090888670016386434511880299509186805516266462925054234719172618171020642354358838845445545711886923660591214 (by decide +kernel) t (by omega) (by omega)
  by_cases h4224 : t < 4352
  · exact certBlock 4 4224 128 60464780266259235325276829645758220407354174503028934781394477680298377199721427676977230884387234342123335650885551824472245277163799543751336607232345522552146636223830339522207447915391063232408970460062245978006260223761941783910279406309548031982235761201406083009449276907113958937872844442455927889095090831961319168385989861411510123672428826678508841719104377229732485515821154204263494534956110284914902275346453566031274722777037827590761381131972948727036079636801499677996326881886414003576749478176348930318908369073896101062508271059704242850905043976903205549663501088082754327053838518127594349851060532915820543842458073735652364171148089994229436316296866249459368446258393189238182035128972838680549061326307994157281259802775638301315807974107720794382352052559876557132360760466487209850450113863513821949769727013467392647782074399477506868704417050921218346420718147569468408065619011571622416985054632335551066700342263021235859418035861663047091330997198003924896759174175284181281311142428998933834816713474243183 (by decide +kernel) t (by omega) (by omega)
  by_cases h4352 : t < 4480
  · exact certBlock 4 4352 128 60470016172477511274763792765111142882404534372731431968604131417519111473805326616464312904094356630157916281944520192543339705589684142036251544722680646416014113614963093118590344446074810603468147346906939948539642987183095541243759574518625435203984925583564208695213065377213623582116883083398775029705001913258406480068497070320868931165204808202973950840479760335452899369612146908058969346999084541966477991463062004822511253283666421865400745065164617803158664464296660779658956137582285576639571350171339711014601303277087960767398513261079757681131378505771792660702684281171212793755608099931277524742533515754980235510609184233568332308605216364932557835473905874151194183877201705283901821060810518811958103609701867195086697170851066733694911061975954580670025642812760353620639284582257107323315984262450623369061510080257672704304618845076557315523499552873601416146978756476793890025189907481596363308447093702095177575591119997563584807368557285334520489991689495498855668335074626080986476071408943564908697189330254457 (by decide +kernel) t (by omega) (by omega)
  by_cases h4480 : t < 4608
  · exact certBlock 4 4480 128 73887066559539577326450910129498663806272712569360522769989167736205502601306206699759998455021612731204973858470622795372537510839025520173250699054835832520882123542304652176635015948901937553016039790777757206331472447982386953217002276201368475371653522893579951839983507078180428840639816093944637211973978484597630033691717633870623761802099713779716192976148715691517546370975564370885440419151138567540721731277617080567474679652067472290647296591780383981313830795246060809193715955531306094317550926368170434271316180241272679849710691767811025411103584757497546801663885390959737579867611297245155396007472509027054479004657823389993065044757229903670989282460572959644860975235219174437267586244196545660901409877460553526117446975002569370034501889211879134471320324918043816379133789139637528296035611223822427684654916206710210465975514083317140280120038958718340840181011464919150004764947975818095308411408334387132031000771972459616943893567680436438970239851887130671041146888939086175736492576635572832226356435136348276 (by decide +kernel) t (by omega) (by omega)
  by_cases h4608 : t < 4736
  · exact certBlock 4 4608 128 69416179205839304045707097682822821166518162538135113136812168604332966576589864706773619718455196254186748065096554628212459283665707477883572277837430771018694522853455826446479150678355787831712621486233111400464488015002164418580794574055643080647860859586717891930298111364866101890913602197595046736227323480887489977155504579730498239490785529687327420284058321306965749489404638212914334514060413864600144122838582687153197192226572512265678298511702932353163486219695919444911501154816943263758462821830474348142133600376378665061579630195187723982889806799711332520581921145377891722503665495023716504994508589870719257647099654757874592248557648746761857787290685530673499777609614319144597955181116009904876910075587541139035592693578223839284620906797258612569385915114653490410014052226188898000947303438708332074688839342623923867117920960129453135987668451511742192778084020074615996769484317587062823374819196198236871886589884318799012672907383230209819788271175430663380513063055216735885809746399921589760809935792051314 (by decide +kernel) t (by omega) (by omega)
  by_cases h4736 : t < 4864
  · exact certBlock 4 4736 128 60475265762646062168964919074620709471555040109247997396257259620725905018949714020884493280261482532458906193251931170853650236270101848805083981402080591380996752460431008385793649482320568035560854986994849967502944225138355193694922027846003135758943916540372868545584315574644746488346572463856116772605004878946350520171955162827311034694916349262351392487214584949252130264268553597352222013127008112816364982252951926200195797060498685055744842320807172267297200062541522146373882811580512636771353968234923187366333245432235945653186712795243007320996871188373713805930830131058900228973590264669546150889378734025160299214283680264054315256152570692828404477415790872769008473143311698183512258557163548244307290399026709721427113878057062078186486497054353695487034731544344153561889107159108376673812500806665540015187294490583708081519167190394697138583924631434105585801900238430334115323799738176811461720512270502968272577712065643576589953336597464828930169462106979115512199785613480217365083300445585589088078493287528534 (by decide +kernel) t (by omega) (by omega)
  by_cases h4864 : t < 4992
  · exact certBlock 4 4864 128 60473529550125391323879341018181875003021126549716299984852306004323477702675414037690621353024216362711920008158317101205870472595230254080488913451702780879876226154441343651532982133672380884376594810750617549998562231815813313289297831361933407203718194441923830029819209965341233162438542451798489514218955066932464082897979876731076576897168315573891711088865247831639917306484490268009437162441132776270863309099926536825114586473899494944460728841491233387831984313275631179712694023391489014220093389419390485004764294616458979904271311537624577064617210013173568572539874780271554424287187908794262589945837040593388979278275481758379370046671390186985336822252460085882754050335117144957090326688842337437894781854336582924189310610624018023005721151270132429625705183150556616911785380879269831325276683337408020679558111599316773494513937591364045913789934443255745576255057876328884105807604523075006560063698013910885878678936833056907962168741390307422583256910076516189616767378995911226403458990562557916446465227277278833 (by decide +kernel) t (by omega) (by omega)
  by_cases h4992 : t < 5120
  · exact certBlock 4 4992 128 69433623243466358149911762017091020399726206894404404992494889208467403359828473271243126340716535680880302777275616641867432673121584401027107703521333019625742578062072904269394016565107982056847573130781041253403190307073531912248854728670528164614913986228180922942489686557817561101202082636397719067696887560311791258795548492728326237649667325463966826504164992910912388890390905587726807458197438526459997436808987146998473378975317483026590993477905879537375029903543094660552130116091831255590389925516379315796779723032526590380222012913120705626485195433823332768698883873160338439826785201222850806344457128083589696176009548897814085491147435030232449393071675452662409830639049241176067488686302107184595366727940635375254160673031757982394101686058510598128604213766257462932706172227771189545357462139459135281312089305603176388075295197527814170454396302451143018883391104082024506927387993642486897959188182560768881318425913017927358968040209975637332836368867208864770742558688707441551223760358294588195293939164319363 (by decide +kernel) t (by omega) (by omega)
  by_cases h5120 : t < 5248
  · exact certBlock 4 5120 128 74787381538674859679134389501752098711000115094235644759947650331219143588031735196475784682094236385542547031753327589142917522345606697115905194677814349104428445060116551386307970712870134130541145756676858707526268391572516422672518873830217208408362250097546753807408842108558895118673304638991474578402579833333526830211768990867058350261872549038959268078807690053270724816280413254887461156835535475420807557380218963855615762927119923644367013478281077102106297686573957247601366453186493161790655970456511119883159637923460073518575728074338004973274148992426874021474367530663787556274162399673813522218946162848485017366506977125828632609106724309309308504417512598139500691248918415848830316364678741516126020089727793946883965753169254560165095736117404791048145247856566876469502096365984853673396205388318917464780907550744607156687599110033932580437174532549669570779799687183894236814557058509857604790008506236483689327127299291439923401706263260134048352770530618217583404638557268865361653910795743339772520308933462146 (by decide +kernel) t (by omega) (by omega)
  by_cases h5248 : t < 5376
  · exact certBlock 4 5248 128 68531619799192463101673799083210580101112491628897015185093508941600294148805463813033600265199391786355926897360130501425551527045151050928429747903747132682920396415759640583015362479543114709646152570543071930579859661024980861188668975407501980295120098371203265458044089596401412002520494674489318740352915743291237478713953911646249382334307904415724739430181179398919163388433365425670703882775471800417607412415012813615188755896021763288967233138763204647892218897566138921033106294659311345162982447627026100064086278919599776784445732695063475548879438496895463353557862823311009718586015712855957697736330404531409412027415084128559283790287484784804369144592463281686268553663995193187503402696424002490949448282006270456196676352131877422240232702877977483095224049105364183068075243135066183410974207558023912216368326039069652374970224232887177081662376209149583458254928316150079104825815393024699657940934321801819495302519969135038300647434640020465579351807102171672829446938048968402146687625774281631796060658328213632 (by decide +kernel) t (by omega) (by omega)
  by_cases h5376 : t < 5504
  · exact certBlock 4 5376 128 67640932543124998541685090144667983970789485958901968434141530843437051195257357211123844105226768769975916637638021114032862483361319017080467466450516477004035447958406640084666191714078781272064183358715167108680875822869228688748275567563090677209548439954429079032269648044983395614256969029404109109202833685851696332845522675730049408554153940603029530193246394175044116306986779206354986751819794878055657903667841528427616790841761096382371422848124359379991526888733222061870706928082870211305167223375573779628467846183000568180094553243355973221508940248890212479233071859238278095392601741975656360973464040184557654017489487854014094685973278317443730706037159780260319390365789701685700722328325023553040795721689103291064699496098226864090720801648388977739115380078584226995050993457384535224330191247151585768493089573333260510463308400016601274548260021356165335830239541220442881376737761135257579146587594106058289049303240090788916729186819235129233494803571684345953686135921058265212389723993515258673872235600890461 (by decide +kernel) t (by omega) (by omega)
  by_cases h5504 : t < 5632
  · exact certBlock 4 5504 128 68528147380696480170723078662059179065207928865978328658027950853109982359993337224133267007199512174805938793423563289599291761474013724309894002618211671252339257071892459087918418453868333940400715597003256261643884736825097886097445606607633666697872113340652315475776125615787877040024043847159095292671473847761427066365817667227975642033875811765992549732636777386603467542347172647481232576197463841372336720870412749014328291639126511328551041172709792838308561816319590913759778975741506553059145273342026876151493571307014870097469617515428469598407164146074408859942222622893650174712516173906770080920380638923593189101294095137532467266394173490637664565431172733906684706945493339940519363272907609763293021943292313072003906594461831761657391891811128477290144455614817273674183668827132503546803807393231025181778104690565705177693383101905966577942272941023231585380989987772938622844078181961241856668499474252873339427725071397970673882693262279528109631074189969198500222721443057817270241703754348608853286257691009667 (by decide +kernel) t (by omega) (by omega)
  by_cases h5632 : t < 5760
  · exact certBlock 4 5632 128 67639203145872455148917028903565163329549275111531745558718689695114883916494074343346654123808748119062361107928768006067240663155039651274310144124976172173841042979730165778469349444402221163018380672749992423374191401936695155658939092351286272076792690559205798136819840613350104355904541064217158743662499675460460803157010502365860096256987011926410721567869042065992544181484806460684571360058776433688682016920373441414778463819994032410892552512047641721803809015737822970150382791892034799012425455323462952392476139617565620691433404958753068129411842168905452807262154953480580542506377975125499864181087253767519360717124858108520322520138929434914311892044315750338557150067297535084785119947490390418225731757613794598694390082986588702403861479592418177824119475762883829777047369786085814263920165198530222403647435357827355977049824261462338105797189689899673660531981384967956794715393816463887094223128548724989461218978278854226280383498268670713910305240317083669305473147285648553673097370211256613185186786004773507 (by decide +kernel) t (by omega) (by omega)
  by_cases h5760 : t < 5888
  · exact certBlock 4 5760 128 75690307665534008141298407559731167211086018348647841912420647746630463403944880952569281124578076776217332944446986859952654639104389451328693002414961168324924881359979430421168245772761718678777540984685914992075173643352126435792325575420138408593171897975061406032462986427625702769961109046885913145364336395226642893641536392562647299688233542698026824435969422163017449160814738027527451127506740009471527369848379074303032424933815282147737232984407396933310815868513523823953672795748297795534084560304516235662719266516756859945565324248097848104476076668894774983644621197082733386629440622037029953019901645742151973983813836938319696249753976472268751480440191359001933164631295476891967094955971494609523954428057690672341042969688995154670744750472478993865569107893253929067834569301268330590938733101536753761077556767612178857948627081683960459582237869900925778113858379742307017607181988347441529394826140672007277654056092462159233429569426382476887974420557832085451085510089179678943046096271183426915435281802144900 (by decide +kernel) t (by omega) (by omega)
  by_cases h5888 : t < 6016
  · exact certBlock 4 5888 128 77488254684807989433146688583118585742487426342296840182891081796313265589230166858172297549241285756786837542010584154004922439355001257247334866091688812316794072895438958567051683396509581430851589376820828953532724926459932536665388033835768071080709255030126286356332711769026143561140540067412293240787058465790912831619229652145040195036063966583415569140762136389876086682387256749580062233505372863612403258806510508011287458996837570957196046206702032957314984392073724920619297761093080017635516606062929681369900665662263364278955104697275823674319609143930161383403358757683743644679070717947346893265783448677616635539573378266851449453857190799057723011715319304158531384937177972992498479328419562798025098461314962267137779594399367412782750712480929001573379185987387061285070740487864479010488335368636905096917517528588240988461990755382252570969740012690752261205168069473384275149867966023952951512897930168459417002790485106752045833069559998469539778111292863546563984268169201920328692473450541250964975416016971914 (by decide +kernel) t (by omega) (by omega)
  by_cases h6016 : t < 6144
  · exact certBlock 4 6016 128 74797884036833499977738111821727788714354057421142011631877066286159394998176794546300429944016175295942142102768271645559231894067761045219753899047099581855361832900329601137566698021266954735628807030824348488767411606670546569133056043123322627338029759886050514432948266231151052166764140189103087800242980477916737176430585493436437358590312004241625178842781945920530161305199168031456324311837568468070691833650498110289957259350218960442873193842701019043665130767561083799614994424234833293555762612646151771312510269857051624979923220149847464661431024814101527025374276608278931499572212439587597102798044406291013195033958111937148992642543262939629682207717349254236052544526903576916371691396244299360380134864891901818006667390166512197218219584025007164468266335896620236478098430760995779672370629480000395328132556773295993556141850789455146436232735302982653876541661467223914425768348244461044547962769137046807076214204516649784058864766941443811643558871165434970792821160222210215164591532148660019674567319064746637 (by decide +kernel) t (by omega) (by omega)
  by_cases h6144 : t < 6272
  · exact certBlock 4 6144 128 81063242773513283132034507833259188207658390042062006078322640121467259417626183778100698126084728528297157721396071114704898224639657793234971952770397203552143801427614715173146603343041803919355072860565753823956967771024877163875954213253264572495711976436093869398200053557860491256162068944904972827651585482245595199848132517115645512966179303343756158939305156409620896415981621236324460160473285958843607706125471270670873908417968983454945836195586711726693701215058615932498681894812973619933878953085464173958497648486409165514005703194814047218335393680629316130921108443985700176068170642862259687152824345643169741098305252846899653083451581817910339866297240539605952829615981678454118897207141174273637461594933028485994948620885372126170308961972060297424852571293486544501521068613672387371210781638714610231344112708335905915414978566720253618827041239349257092789598684384903904445447617731049950775319168660095174945351181880342446598746716468240012283436177221294590525912278290828745352280388123449343119446594906196 (by decide +kernel) t (by omega) (by omega)
  by_cases h6272 : t < 6400
  · exact certBlock 4 6272 128 89998940683268662506854243434448385335431680652578654211775247906897367956635966452682649181886826606979667969946876184253068709815988182191669635165649833248474908378420582240168507274881502341674095650057588058081765182203749897627451027432398571970297711524955137214509920353012931166256240662490717459510047355307959931169306146655528773226723714521465574548178906919415321427979859556384237413611540060468218721174853856389989797227106730098697738451339473811162294366077540555707507046312794865599314760672925712537801682178211609075991782455136760681076892959786326230754455460731837352787275086633516875596166903102720384510654638796194539885630967485710352230342656285124514136641773722769372903314752687967498884134688443088411740897721133856443425902577205534753149230460062358136842481005750075472622610594224952505149433244046942478700199240297373659727952340467589129200105472153298704615095260555823258676086606718118109984280173661327879501205788721806857113322352786518809532433518404026657606645963971137814187698712036993 (by decide +kernel) t (by omega) (by omega)
  by_cases h6400 : t < 6528
  · exact certBlock 4 6400 128 69433698232667802891615030261277905398529844177452714933622346752957206080672678949333469885803266143841013071624363880246857638301310986938095319860327284852496909918361839730106524249261988236704884609513809786352508826383310632541118514889068114847811906625321689065703071160667602643852335932969177072343477634290219920852440666689083453986285275048948409450623353405049645264349917186550167311062149389184696865974542227117711204916515410883312495864096205403052380009772242874753016093151157753236157373342839274712542504059525877372721577971993203802936940200608812660715538755011104072462202295195090140983228246602303663732207501966508117637287468520669844260032007516948051753289169046088591784366438504379950113610801699770960192834104330171533706767859794723630826336417738605256642396330140497107182076102609257726898506356890215386820125725803596065666040728668546436185780752954571816143544094954811806122549186560243796183752141180293227245417898409605772567374337193545972116196225310083167733545800076913803685678321319052 (by decide +kernel) t (by omega) (by omega)
  by_cases h6528 : t < 6656
  · exact certBlock 4 6528 128 77486545827090734036062862154370493875011773368571073105117645905128025970366538146498381122777047536277432939367906103558694076458470635816878747792602632478354537996075147481933397593128721310322286897741555607900636113640679710910605886808649989328322438083556223139325401025524696361299789127444789996364107847356068951894806767573269105891440519868763832225548515115734425177825885295743855022582763903124424274489486208101768379855176986225822408807276854991466942615792120442658643836634530868949766502785904376404222043590255026066438912437274523995435872756912442219694128607068826231970911057827911019894915074746901736424420876947469606425400653137816887655695608436581139550529658030246231066110259230672356342105548490282336144495229363418173900883304221730467490232419306153534628427062100371897856026496319405428870469942084709666813809748748290313242987686476487102661307069482424058060829533746282945543493505405348599162687530385437523385760483670268263931972389429689756326197222873141979492123947039690639436824186794639 (by decide +kernel) t (by omega) (by omega)
  by_cases h6656 : t < 6784
  · exact certBlock 4 6656 128 73908092221875792544521233650474062154935511542402795145552157388269180168880887393147861457660914756078067275557523531251345711355713359289923849832824459907846887694459638850996769970321073349934672865171219417058082603481918196083229122991597308579568935148340528659059074800421428925796291942742255228722339220367150945205431401099499350016478369061264898187668745150231637783407093711571898997115013460698560104862149467562192744379659400681713139663809113176649421560626117953765313392289224705338777128473518513536805102114253792202803413746488078093923569233668134396464351700178442815227093329587736117751118295115806749620286311595626652775603045448522474483536390960082617707229562260272609976135814121502416373965086320410180460493715169250592298235040536578820064986867108861324996011546177639820369856604682953749132538180745629946973694903273256332609367944695638187508761712734293166252419448978819929755064534258425267565815330898202312678423532372232888993988907859847271375546913194289828206555618790229653540750678642311 (by decide +kernel) t (by omega) (by omega)
  by_cases h6784 : t < 6912
  · exact certBlock 4 6784 128 81975745391480911219487897807906942923994115599481851726813602566505941010760329812593858351087098444440684735100488880076252341585414881788702700884629851759561978140146358105472134741524698651419303320499134413001830885177313239018287955978593251730275004672668803138113618285529179016508004562809501299614376016896254688810018443237251419965777127911365224400361853967016139548034351840168791647329297693486563874067001459335758239985450254405183986364328248581432224978270952033401933066608046145854561745962726946353343976808479749998708722005483885735513665749706839034214127558404460020730113357797569202882270805674636339909971286882318996253102054632204347422317491756983641539027447574190040969702883924816673385118412890733185277314866247363345782504875358512491188810651316026685431286217649617478302777513596922138774596006849533360371831159397004897493870848187061580940573617899373692007256952233718811424519920702404860955311223923140156806355728585556267744488811819000207581294515134219948291938380447394812660385044583043 (by decide +kernel) t (by omega) (by omega)
  by_cases h6912 : t < 7040
  · exact certBlock 4 6912 128 89134405822567815978578035245827994723699039599368194853195555370395754617565022432538477755993861043088560051587028506856944206107896694549156516360471624271832005365004440267103065013975499692796256873468040029009778157943579972459743074959843340008253391413539215361278031881364188773317939451631661885382817155184215773246286414487655601594576795978765628593176669781936755391218352745534852863840653224340848097547522302668619008865817183297919299276888263642451715309957577654487443024026202161014501737084727764974719589115572204193449901658404451224234387259579377954619526756264810851625024877813170208444240121224910171310916814371322299725356422177016173789422138129277155996306289126403482481271765368391516347589290506417259479610319989948782702553906545638870665521090971686604161442229979125871621973284969821236833174067587472456304544326068366286665163526570036007399610141180521213151380725899040999790484627827912920000934054863922541567368246903180880562631912258366158696675947313920344271081042352471950474122970879621 (by decide +kernel) t (by omega) (by omega)
  by_cases h7040 : t < 7168
  · exact certBlock 4 7040 128 91789949840846585626519892103523300824296529900009036217352191598266915073916673294416750859673262286046032081451039593141091082686736720954117268890054574373100606302817578081697634891692905160574629438809227577205563340483908240678916211896134465519698340364072038181860763721038135796053550522612757059728630446951554979494235831923234386457326670531543159195248782041042366840275031014778968103669464200785144238841681609739404053619412680824452091933527580627002439949709133273030773281587730813538059174502924899349898659736484962506130441942134065140275075929209197875374952596024429440384157899945096795608838227064356590287982089246499407808038541552465564725524846626137583584797676531227809945688297104562787797749202989049044566348188288271342302259615679724905877531362363684590004215136529503136119748853894451594292770594263884604667458664290650903349015549426330216688936527213938869774400160505276293800259460904804014072929292702320440682717591289806485517441532081559504411328812274498846618831740186589398503982350290573 (by decide +kernel) t (by omega) (by omega)
  exact certBlock 4 7168 32 49345099406725084778189473200816640570957041299762906747313455143127631389248879727883906727799836435892417503694530039353154675103935207571031591512465211956173801592179288455691082830890419026144811980653108632039261628540289476500929128364124390911813452389 (by decide +kernel) t (by omega) (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma row2 (t : ℕ) (ht : 16 * (8*t+7) < 230403) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 16 * (8*t+7)+1 := by
  by_cases h0 : t < 128
  · exact certBlock 16 0 128 26426367363766886174076626054582759653078287094841752132829014653020994623208150916710986938475981732404938948140856018617741039979539826778488100264961189915525532591475238303014541579665254255877298720470336017267529945454907823217373229711116400570474814439656182577727463977016796410403836039525911252231167866997254338654228658249457771898482525029237537404174128669471445469430877666626854630842322839984426670199471842070254469350854795206480227522018132516744696310498067208198133457764284810015446424901064388612072235713931044656745209694640913417049194831171574198373124045049661249223106828435390469157447651507700591424959887291069475554758047954971915766739340442197295140324430647152518046907735570916401466629605454395687569450908866588613845248968340007905807637564437466504810705364272645150513843458208836061011011169768009388636704827403074557568808485292158317589230139616435398100833010572486432964165835336489484674056030445792089540712192218542028874613272551592723876385015917036207117175371203556155255786957701120 (by decide +kernel) t (by omega) (by omega)
  by_cases h128 : t < 256
  · exact certBlock 16 128 128 33597307485098999261901255285221757087140738097650026685102654330743350676394152274550843205561738261756322936286529685636922728848957028633984324927559631134455665054014490695106756802327064707012851270099623875153918756215538227833752384590779990744874732746682232149127154751366768286750626772922518824482411821902989967606554292825770547919062183980848137051791993616598891398084600793402066075070328366584806170258980911303950010456400131623803967213267515385301345840334469380031524837452905509530405218211845557837910671875442562867746982246171846951785608616231486882561052669518977287216758911434672967720616771371452001442722085941611964646045725768948565634811752104935592797237420373879033883120307514602054916864173873484296855674496264952698140551509343661793164742182848457355810334866538288726312985201991170283915642038218706000615366041310880158216628637642142365928514701759098935493051077172909524694578575318604140084635165074813090787806699028971528706925787214913326978767348963562084659372024566388005210011141953577 (by decide +kernel) t (by omega) (by omega)
  by_cases h256 : t < 384
  · exact certBlock 16 256 128 41649341489633501307623477077830828170523735210990907838106162820762558200228554298363144474150161811508213531507170137858410047616405423915761148755616065200162168171852223868038283032660463323823156020175114285942243356219105870640963922829497184933120943930107350412765260694484643233208003342174395958709316611352853414444221183365479305488393412626843499497094227253156592107536240818296850981978732262687006715011347490262862837537693000763401613830844646976698852102804597210592327497135773234436939289916316688437563931143205973073995832015769284381227247590309908505248210086936210697972211934939987485925484066117112766515463162340633384809039644449551817921608638092713328750700173817175204148474256626990936340049143988835486395874552347207681379839872492591755281567696165448389980062814270736287016189110622682965805494224845757320809352571686906344509663886612556197225945736788939443992927019973125573747258956160031731003466421306956836134533700907409391014943030504698824673572280042215200558428877417403583545961463715871 (by decide +kernel) t (by omega) (by omega)
  by_cases h384 : t < 512
  · exact certBlock 16 384 128 45241787173341875759143017444056960325717825933735191412715512507318070217471410537412256405961052589589185308642238586178802113642408835917754403894564799650244891509110958599828962580737244540421986015543853661007305900338025043330341328214087078356456319275226996527286457215337707365059761180475679524459861138772012995099709275845352714622778282599508869473886691777093814907311520802288826222196158430859531129918486727117623520677199347562414632164848099467870712704288929509606305105530801843579734176453452459365473155422457337826242033984395172037394370921345676619677101231004607764873053551711575847342673321551123363549504829274877111416171257340409204324292409377229646016351499732082217765982145171155152774804574990902097107282841201760902818807793066725856004350090671300095314446982018976475505416226251378939388477750360596308903709949324743369738269184471182036303163271795576804351122460407165308954230306574120250445079254290779707681670747748143656871981695299979223738022122296781642780447559826466904053302713697800 (by decide +kernel) t (by omega) (by omega)
  by_cases h512 : t < 640
  · exact certBlock 16 512 128 52411808129353058773636152519717874689191895775780323608565526916811128754609429591471329328561236992763945654435991263978060254095815428763130213530613306678527198986412136521602897982353252182219629952628455682622242739592558668984318173908048730602512609265951256130099947720221046933807640265582042206726195061175486844508137359789347586425365044838813749101639447485605350058732916509329617350711699230642996100555126870518830262038114682213922902278664942541019981157121625796555059247119186673664572705941401412534134634319932679471392065778788003724418561177604168497722351224312061129351793181506797079757044428990782568696471131565642461193568186348449149722701221773467535790130320089287194081758432695684984304677408463504937994832401277074301700128662930240797641264307626516371950588763017346079353966943444659281052125609427243709148347531293525124398439438912621329349306210255431289021367906500264013041331236125976440078975354945155224013729904556252973285775430229793552416230186137863817852596808617706986103815860433999 (by decide +kernel) t (by omega) (by omega)
  by_cases h640 : t < 768
  · exact certBlock 16 640 128 55979861514013224365532967780728957018034736440222071540185945367635042701348574937895851409850515836236153111141508303929728912706011068195555341070127219184766315498819145052307373433663211460953917310246923232525838771159374548886179009426834217234400084171316836446355163478370248894103084184515719948953859600076389518868097551083171367013513968383716584480492412801508135344388010365348908143284670546381916977630767319386788994860469237967286182574226359561913277061107194003147487458084349935702076386975774440955610944624524571896551282422404532262646411897141819630714227514130486292371476127499907451943335530752207675966800255139931216763945728138335536334510342594786544440538141612649528774628379516758777647758901289018761556024622620295242476117972945770662921401962631820626719411474096785537161331662931794859156148636631969300238202106358150779805632406670747192232598247170651201398459353579093335850274355088282534517127630705996385656067639863527302307757144584924133991651672196904666063115346050412576857445276907555 (by decide +kernel) t (by omega) (by omega)
  by_cases h768 : t < 896
  · exact certBlock 16 768 128 59568810901901732524999599422323660224704634816080703984616532855159586860926944352967153222195480978854841121461852157284550576570224624182435484763942664435808322312721822282256197358352472054610937335995624674169829152194911789059583518308620572744514100487837219005951594574110822565708852522292550962841148253081459209050829486142160983175407404986009347669456508708625793848360510964610854054239208961025773469837792593369508742497009399355162736265788156540101274438989622539795007062130304079656042997117557042134023745610427101721080379693625272759877081982514451677715091739390153691461546337042672302323463564124137350548327605314492422039191870126991977006457840524921808374518399454354495547998901811728297077156869960488976951451057153810244110872015813905876035982222417750165079213475345026804898064229803780975570421667051769084694066658090050097550838862589311038931433138546397476251339434860290650041705795395833650394871778742688585427951897428741692350497140412511275300695933989576107167716877969936718687562374116936 (by decide +kernel) t (by omega) (by omega)
  by_cases h896 : t < 1024
  · exact certBlock 16 896 128 63150788177836650338910323182261222264658374045570782925594627869099854049259686720220453418614207977654869366790117843055635889571459819562470408743421249362287508337015657430976262562338744081245392181572467957094085333280679405401027670686718317722739607287061859212955028982768000134859962883495648297566731669676896893853267158672687097785422358106376601903179739534870037651127662665034712212994987932134644776526236848212865276445931682633369689306341920169443124024651153032082007456471143512158078582868052311930905787928672238836244234066737190750619482526173197063775076365636942977769121297672071912886172455545097832614771907507194713245558638087059137370382922682833392373110054687202561022250484242258201283643075503699358883902443901078062335465064376603553279940899015443570176616663728871296913747508764393565578968437845512484194565474056618291605964768920819664897019765582867975920004078750810154176906621352542131875391927547197588073270678928774319014780477180024379693490158400586207014643976091919518623868927146073 (by decide +kernel) t (by omega) (by omega)
  by_cases h1024 : t < 1152
  · exact certBlock 16 1024 128 62259253148134581357684175402893639423584600108519767864894759859593846724552217677801340626828612425106996366370920800052721342620096802754467236876046871535754842171747336421665075283643013204028787948247417684290028301689965421790830162935196480717210514015681752972774137656155885917434554711591328723055037480866196337634554505509719202595036659793980084998025909725099056754657692305026700438291400980795444986266286494549947454535609064042388478983261212213168646339221833695764994353878193403570755349044262735843077762379426347887346257360356236440034817332179760031596646379585661865890632375114853777056323361246568987657104177279421600473810429201080525313037817208737160733545391602126493382353119708236374695812301468235493061956010182054711024069626766213357109611946803470993121555301480865072307602756327153164109223178835237458359532018780213549340534717960606998758655841914899397770479943908967269435164365686361878167022075257822895285494398158864531194379763198600744839088410057601977210620392227083984391854731109453 (by decide +kernel) t (by omega) (by omega)
  by_cases h1152 : t < 1280
  · exact certBlock 16 1152 128 69425784677144302584473980456977244292976653299481073325326948231666426604477381873066127815916482901244454063906095691764767638787951074442530901111846023337629381925572344396287674758514630820350441413338286570415074509031045810418141957487141335060016723981088132092636803546070150446109552203643075610837845344933123600494849618001957161370395420593342152170371893304014794323686257585546043361866035422310957234227622764310280806524560774025303027614168216250276594244261136830111518893717076674226100255405224786852145019796544848414042411186987575284195192557923327540252109355013532010518851824707124220372924427042526093171181323409416663761839016462926784654538564041446967451102569176773639742775184865590442209986409199128132624675608908891323478676775587205121292800419409226553411003037925691986854718384261835053359932896981336474991697059392377989294309197309454019521199830895440776238824220134080012582488934088092438467538608093713911822777289294890841402342957171553022143054301989830583723110005376067176006817632557167 (by decide +kernel) t (by omega) (by omega)
  by_cases h1280 : t < 1408
  · exact certBlock 16 1280 128 84665102757492375206882239458114115462369378944830737972764538782026940473894001303158796141113794693681456087563559185514020199614957959771888664581205076726548447829837367114489209832203512731054286487323740218632956531033298271740311137728021099036839340700036293095268954480214705255362521764102489707954708084504421740465202378924404401367465008294573132183348891041356172541014840845287429396529104425266624019852155750727036649510620962735292265053504282562180899077405837254117355974336995514435595703288947715680960674591700527238156578501358335179638464399867990070367820068230929690967967209054811564919544627022581515961341978725899015284912681502014666149030409126575525432161012108285478431954350090073960295306838304664623706001051452525633566803183688530756559727795921559128722029240128204064579499600176512609787246030740614558891243772955065172250976520838952706916583537143324288132724784969617246855093238605469347104466150504347094349764870659891408043270144514963291648136773729512343169776384640457404978952028889201 (by decide +kernel) t (by omega) (by omega)
  by_cases h1408 : t < 1536
  · exact certBlock 16 1408 128 70326116718289836397106069980253604119191614041102898059239687578681037869415937654355225793242447602238980131126881445986725662347498884386160170695487642726515474511277004434076167112776567602514187951587274765208107796738810815104910239848617703836982359815860862792234236786832580715808699114883161526561523300346495387835109317026032731895805144015266673787536417827334207194998116476001847724619706912263285590712293269222925141213383700529528121619359398790984192677341245216298531408452509822307288577029481531246453395624781478349612539153772147327552100974478162733287579080122966005699032317325541534600901178587656885929572774961921336980435370379417945766740551797957951278123863433750885516061777812101946394652658421585723735343019481316599917754716992941063530349314141945002436839508629489763679249391645922516025650622210529422064657499442791408986944524037457532299693414453605034259174317358663579903543215627561380658545070338503627098815983488894737490429235552782506778600707413439505757655760181236814527055770491019 (by decide +kernel) t (by omega) (by omega)
  by_cases h1536 : t < 1664
  · exact certBlock 16 1536 128 88225404663795727801045086804243536103891290415395941878393456136063518448590084968262612336331106717929221447038063042956894967249999472274660518296430324841879564885069062773017829201553303053116203287796005695048014360039881433477135336832139815674909792280530963075279951369274635845234233228531470569100437310025766709925222492806715855334273283293162099464787408099230939192560690866519179655605343933596045142239392773866340515531929639450051958964360542716948873971472621769338859232584819731496289260067836463988037455359108548164246516382527338256582039010377391336329790505120705944330061709157109081225973474723046696271035302525004429543074299223151739624343070610814068980327004657493764164644438113581546113814098749658793198621537125625158398270082960003127509651143038175958608424539520970085907593481686251106110741106826451257928397929959702479472497464408332604591368061690150483540813071616287187988233633834039600428622568341518181063900017949297563936857400940689359958435452279414512851117890025849314920851672745087 (by decide +kernel) t (by omega) (by omega)
  by_cases h1664 : t < 1792
  · exact certBlock 16 1664 128 98093575001087022954727609432780369241560182692744133729330614597829896786333287190076006203195509796719208632611185663757959783975909770076079686110365283545082922110519225556581814260530290452086525322790190639385265285264100268578067151779880740979363055022471307335448267667054786166145943104379696333728703380399490972260573028942955150855698755129089930063612409953268757499991760873175332981704174409302580752758943996046189850794854834556056693016121675151837942772204863637858524378362910695037644385912081479127282089928751294000983119779001976328465028835406050038091365072461471752223972215288282400259610868066271659442575252048698288798608090822342448823308179061341567750077761312933048855965926816240794627706471498929598114674006902286567826129045332409260283472077642695129293126100179265494200529724481227114918850466319202704830001134989545074780196785872679990305480729453114831112976337640803020884032020514411707304532455015737871146066642965152079376056435921876883359804467407748166337735999754341497555763447282322 (by decide +kernel) t (by omega) (by omega)
  exact certBlock 16 1792 8 35238263750167993497731022636451021400334900136551906841915118729 (by decide +kernel) t (by omega) (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma row3 (t : ℕ) (ht : 64 * (8*t+7) < 230403) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 64 * (8*t+7)+1 := by
  by_cases h0 : t < 128
  · exact certBlock 64 0 128 47923452927660507015636583147714883012678296422467909658495260376168542421605150265764197592329199997074758096792132418958457898182829800672923812386012497195028054244327327492846675698288713341044156232404593929965009629743347696926365566600989663255475849293387099552490899569612366806832658648515276448418342487071891870267327775509116207706192973750665181291484371712308688237750684425595506860708427391415199725741969944238467798619216617647783040144724448460002954441577738052364641981389289595730097982458209121379882867535673902068236887238830176898413439960376367766297783141519645130179357795357083729667038061237788334617838262760831374007106527485073330071420444905366045725588489155532925756859279719801910019663115104914239432787709969903059429230394383734397505458728468319086779058954955382407469582198977047037360909073022583070269014383298028421637557982380948920026738960859761804736118075284683987131876283896786422721290765545127674357194700536391898563901605449477492937946496387466797698324586373908456085808996946432 (by decide +kernel) t (by omega) (by omega)
  by_cases h128 : t < 256
  · exact certBlock 64 128 128 73907024423695454804051259921536332270136040278820425070658898185740961851989897352210166519692890827478288765954475432735541112127640076039479157347974520098252179756167984801639528592505469004745535285904762114396088136517111609017926861349112915992193477946502140244955298197560343434594185511307927602631075379876928874679405879334475986848561808864285300491675678635131152329133954267805869023171974541643341372672101743103107802077003376494804187806628032318569067291821676581621942589602145511981545767450455658406644081275734147800731775342297696293892242965109973803770154963006078354659000492507842946103791613564831426143471673704649206160683467129931127006269048467640300849253672071821893010959509978090284957452701918687389605607201643914636188119657847754691661068551079829247331137000489959495777614281915018253663012145354565125700422434931047678004169537161286122774573114845556439154556445034598480784541671616836021583301979608969673767143525024113572143431858702555111632858084198815131805837103835099527032324568164435 (by decide +kernel) t (by omega) (by omega)
  by_cases h256 : t < 384
  · exact certBlock 64 256 128 90906168041493483308353215294966362568624880333400185402497133396491277965775780533291375715456074092388954204320404338413984656728472926111483845586227169210088332174718926935370238953886738463614901315888354877068524250186607714998804527601518643002184442278342194077479940687544958956687407280970695765347262577037209692456676363910101301253567050649119089600114517221245581696162418680892479165743447961508750602477874731529310226883641202017479541954500738024859711059251553978881488865578281950413024594178562420356202138453791859942399106562996550468908580132045682818001891912743156691937730549992395976632838420313572904648581486305904976481981547752232214093816351147439386179427457549788276220469696886816257964078470221441762567702621629446350914237100980203895180513058412756173185988341653288217548654308665331922108773027771037431905750475147836673138594724458051762895024169398438891792269969788787630604546820515531788095717933999661269196987388726792732785152414564313315089157600526781966705944819324208216614605595940438 (by decide +kernel) t (by omega) (by omega)
  exact certBlock 64 384 66 99724099624607026939609781365265158049375307533042324510811195679353996029965682120041156626061623461039466214560054383730822199475822122613278726014245647589875280203603942475192488399697626314149181470836863580323824116178018199710495116104121843634711316474244193425772545085066796622307060806163474989431952423023657149840448234623172373359366499330218668796890291008623724231957431269593667924821993360158829322875262328936708235680084110203576984790537202420057616273454073451335971155680600465450009599929240247731822171893621853 (by decide +kernel) t (by omega) (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma row4 (t : ℕ) (ht : 256 * (8*t+7) < 230403) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 256 * (8*t+7)+1 := by
  exact certBlock 256 0 112 8279612057162862783627972427356088858925791777738227482234642659683908321252068134181608587086324781803936218249488750149968413663326577533715918738223500979019890152702077768685671197075802419983118263249911563014454894297380494300670573861153591689055420195853656925514043401778684344994561011553342743497664106732550493502054840548009713879407881101836251240356810233586427039384025016297549488270547829384305606028686605211618589328289897372177405331988740306782045270818016546373518453541403071276665241154252383211481182809651745101782481320763218406766668200730726557198772741972588511148224322760480563031034563452347176197542507571274423158197942299527146329107673614502615537090622949515765849679575639162763671361760549794337515274364329089129798965395730395652943296590248387722424967383245400242484985080570165620820922106703603484405696383743223390155147194519422104899395410365417849276769509385 (by decide +kernel) t (by omega) (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma row5 (t : ℕ) (ht : 1024 * (8*t+7) < 230403) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1024 * (8*t+7)+1 := by
  exact certBlock 1024 0 28 146112348401853653621284454766935417807669550851917717175001878068270596805745599844988361292696658284558399196178253681150560977882430195248609786117886369550712582754409574207651157325572896387892126794100455901531997044228622 (by decide +kernel) t (by omega) (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma row6 (t : ℕ) (ht : 4096 * (8*t+7) < 230403) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 4096 * (8*t+7)+1 := by
  exact certBlock 4096 0 7 262536538922592233974133323582652780953518881217379599393 (by decide +kernel) t (by omega) (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma row7 (t : ℕ) (ht : 16384 * (8*t+7) < 230403) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 16384 * (8*t+7)+1 := by
  exact certBlock 16384 0 1 32302700 (by decide +kernel) t (by omega) (by omega)

lemma small (N : ℕ) (hlt : N < 230400) (h4 : N%4=1)
    (he : ∃ s t : ℕ, N+3=4^s*(8*t+7)) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = N+4 := by
  obtain ⟨s,t,e⟩ := he
  have hs : s < 8 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : (0:ℕ)<4) h
    have := Nat.mul_le_mul (show 4^8 ≤ 4^s by assumption) (show 7 ≤ 8*t+7 by omega)
    omega
  rw [show N+4=4^s*(8*t+7)+1 by omega]
  interval_cases s <;> norm_num only [Nat.reducePow, one_mul] at e ⊢
  · omega
  · exact row1 t (by omega)
  · exact row2 t (by omega)
  · exact row3 t (by omega)
  · exact row4 t (by omega)
  · exact row5 t (by omega)
  · exact row6 t (by omega)
  · exact row7 t (by omega)

lemma roots (N s p : ℕ) : ∃ a b : ℕ, p.Prime → p%4=3 →
    ∀ i : ℕ, N % p = (s+16*i)^2 % p → i%p=a ∨ i%p=b := by
  by_cases hp : p.Prime ∧ p%4=3
  · have : Fact p.Prime := ⟨hp.1⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_ofNat (n:=2),ne_eq,ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by decide : 0<2) hd
      omega
    have h16 : (16 : ZMod p) ≠ 0 := by
      rw [show (16:ZMod p) = 2^4 by norm_num]
      exact pow_ne_zero _ h2
    by_cases h : ∃ t : ZMod p, t^2=N
    · obtain ⟨t,ht⟩ := h
      refine ⟨((t-s)/16).val,((-t-s)/16).val,fun _ _ i e => ?_⟩
      have hsq : ((s:ZMod p)+16*i)^2 = t^2 := by
        rw [ht]
        exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ p).mpr (show (s+16*i)^2 ≡ N [MOD p] from e.symm)
      have aux (v : ZMod p) (hv : (s:ZMod p)+16*i=v) : i%p=((v-s)/16).val := by
        have he : (i:ZMod p)=(v-s)/16 := by
          rw [eq_div_iff h16]
          linear_combination hv
        simpa only [ZMod.val_natCast] using congrArg ZMod.val he
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with g|g
      · exact Or.inl (aux _ g)
      · exact Or.inr (aux _ g)
    · refine ⟨0,0,fun _ _ i e => False.elim (h ⟨↑(s+16*i),?_⟩)⟩
      rw [← Nat.cast_pow,ZMod.natCast_eq_natCast_iff]
      exact e.symm
  · exact ⟨0,0,fun h g => False.elim (hp ⟨h,g⟩)⟩

/-- Construct a full block in a single residue class mod 16.
    Its odd square complements have the required 2-adic shape. -/
lemma progression {N : ℕ} (hn : 230400 ≤ N) (h4 : N%4=1)
    (he : ∃ s t : ℕ, N+3=4^s*(8*t+7)) :
    ∃ s : ℕ, ∀ i < N.sqrt/32,
      let z := s+16*i
      z < N.sqrt+1 ∧ z%2=1 ∧ z^2<N ∧ N≤5*z^2 ∧ ordCompl[2] ((N-z^2)/4) % 4 = 1 := by
  have pat : N%32=25 ∨ N%16=13 := by
    obtain ⟨_|_|k,t,e⟩ := he
    · simp only [pow_zero,one_mul] at e
      omega
    · norm_num at e
      omega
    · rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at e
      omega
  let R := N.sqrt
  let r := if N%32=25 then 7 else 3
  let s := R/2 + ((r+16-R/2%16)%16)
  have rs : 480 ≤ R := Nat.le_sqrt.mpr hn
  have rl : R^2 ≤ N := by rw [sq]; exact Nat.sqrt_le _
  have ru : N < (R+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  refine ⟨s,fun i hi => ?_⟩
  let z := s+16*i
  change z < R+1 ∧ z%2=1 ∧ z^2<N ∧ N≤5*z^2 ∧ ordCompl[2] ((N-z^2)/4) % 4 = 1
  change i < R/32 at hi
  have shape : (N%32=25 ∧ z%16=7) ∨ (N%16=13 ∧ z%16=3) := by
    unfold z s r
    split <;> omega
  have lo : R/2 ≤ z := by unfold z s; omega
  have lt : z<R := by unfold z s; omega
  have zz := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mpr lt
  have cone : N ≤ 5*z^2 := by
    have zr : R+1 ≤ 2*z+2 := by omega
    have zlo : 240 ≤ z := by omega
    nlinarith [Nat.pow_le_pow_left zr 2]
  refine ⟨by omega,by omega,by omega,cone,?_⟩
  let m := (N-z^2)/4
  change ordCompl[2] m % 4 = 1
  rcases shape with ⟨en,ez⟩|⟨en,ez⟩
  · have zs : z^2%32=17 := by
      rw [Nat.pow_mod]
      rcases (show z%32=7 ∨ z%32=23 by omega) with h|h <;> rw [h]
    have md : m%8=2 := by unfold m; omega
    have hm : m=2*(m/2) := by omega
    have nd : ¬2 ∣ m/2 := by omega
    rw [hm,Nat.ordCompl_mul]
    have h0 : (m/2).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd nd
    simp only [h0,pow_zero,Nat.div_one]
    have t : ordCompl[2] 2 = 1 := by
      have uniq (v : ℕ) (h : ¬2 ∣ v) (le : v ≤ 2) : v = 1 := by omega
      exact uniq _ (Nat.not_dvd_ordCompl Nat.prime_two (by decide : 2 ≠ 0)) (Nat.ordCompl_le 2 2)
    rw [t,one_mul]
    omega
  · have zs : z^2%16=9 := by rw [Nat.pow_mod,ez]
    have md : m%4=1 := by unfold m; omega
    have h0 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    simpa only [h0,pow_zero,Nat.div_one] using md

lemma fromOdd {N z : ℕ} (hn : N%4=1) (hz : z%2=1) (hz' : z^2<N) :
    N = 4*((N-z^2)/4) + z^2 := by
  have sqz : z^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have : z%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases h : z%4 <;> norm_num <;> omega
  omega

lemma ordered {N m z : ℕ} (he : N=4*m+z^2) (hc : N ≤ 5*z^2)
    (hs : ∃ x y : ℕ, m=x^2+y^2) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = N+4 := by
  obtain ⟨x,y,h⟩ := hs
  have hy : y ≤ z := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (by omega)
  have hx : x ≤ z := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (by omega)
  rcases le_total x y with e|e
  · exact ⟨1,x,y,z,e,hy,by rw [pow_one]; omega⟩
  · exact ⟨1,y,x,z,e,hx,by rw [pow_one]; omega⟩

lemma baseCount (h1 : H1) {N : ℕ} (hN : 230400 ≤ N) (h4 : N%4=1)
    (he : ∃ s t : ℕ, N+3=4^s*(8*t+7)) :
    let m := fun z : ℕ => (N - z^2) / 4
    let A := (Finset.range (N.sqrt+1)).filter fun z =>
      z%2=1 ∧ z^2<N ∧ N≤5*z^2 ∧ ordCompl[2] (m z) % 4 = 1
    let U := A.filter fun z =>
      ∀ p ∈ (m z).primeFactors, p%4=3 → ¬Even (padicValNat p (m z)) → N < p^5
    0 < U.card := by
  let L := N.sqrt/32
  have hL : 15 ≤ L := by
    have h : 480 ≤ N.sqrt := Nat.le_sqrt.mpr hN
    unfold L
    omega
  have hR : N < (32*(L+1))^2 := by
    have k : N.sqrt+1 ≤ 32*(L+1) := by unfold L; omega
    rw [sq]
    exact lt_of_lt_of_le (Nat.lt_succ_sqrt _) (Nat.mul_le_mul k k)
  obtain ⟨s,hs⟩ := progression hN h4 he
  choose a b covers using roots N s
  obtain ⟨i,hi,ok⟩ := h1 L hL a b
  obtain ⟨lt,odd,l,u,res⟩ := hs i hi
  let z := s+16*i
  refine Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr lt,odd,l,u,res⟩,?_⟩⟩
  intro p hp h3 _
  by_contra! bad
  have prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨ha,hb⟩ := ok p prime h3 (lt_of_le_of_lt bad hR)
  have eq : N%p=z^2%p := by
    obtain ⟨d,hd⟩ := Nat.dvd_of_mem_primeFactors hp
    have e : N = 4*((N-z^2)/4)+z^2 := fromOdd h4 odd l
    change (N-z^2)/4 = p*d at hd
    rw [e,hd,mul_left_comm,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod]
  exact (covers p prime h3 i eq).elim ha hb

/-- An odd part of 1 mod 4 forces two distinct obstructions in a failed test. -/
lemma obsPair {m : ℕ} (hm : ordCompl[2] m % 4 = 1)
    (h : ¬ ∃ x y : ℕ, m = x^2+y^2) :
    ∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors,
      p%4=3 ∧ q%4=3 ∧ p≠q ∧ ¬Even (padicValNat p m) ∧ ¬Even (padicValNat q m) := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨p,hp,h3,ho⟩ := h
  have pp := Nat.prime_of_mem_primeFactors hp
  have h0 := (Nat.mem_primeFactors.mp hp).2.2
  let u := ordCompl[2] m
  have u0 : u ≠ 0 := (Nat.ordCompl_pos 2 h0).ne'
  have hfu : u.factorization p = padicValNat p m := by
    rw [← Nat.factorization_def m pp]
    unfold u
    rw [Nat.factorization_ordCompl]
    simp [show p ≠ 2 by omega]
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp ho
  have hp3 : ordProj[p] u % 4 = 3 := by
    rw [hfu,hk,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,Nat.pow_mod p,h3]
    simp
  have hv : ordCompl[p] u % 4 = 3 := by
    have e : u % 4 = 1 := hm
    have f := congrArg (fun n : ℕ => n%4) (Nat.ordProj_mul_ordCompl_eq_self u p)
    change (ordProj[p] u * ordCompl[p] u) % 4 = u % 4 at f
    rw [Nat.mul_mod,hp3,e] at f
    omega
  have bad : ¬ ∃ x y : ℕ, ordCompl[p] u = x^2+y^2 := by
    rintro ⟨x,y,e⟩
    have hsq (a : ℕ) : a^2%4 = a%2 := by
      rw [Nat.pow_mod]
      have : a%4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases hh : a%4 <;> norm_num <;> omega
    have hx := hsq x
    have hy := hsq y
    omega
  rw [Nat.eq_sq_add_sq_iff] at bad
  push Not at bad
  obtain ⟨q,hq,q3,qo⟩ := bad
  have d := Nat.dvd_of_mem_primeFactors hq
  have qm : q ∣ m := dvd_trans d ((Nat.ordCompl_dvd u p).trans (Nat.ordCompl_dvd m 2))
  have qp := Nat.prime_of_mem_primeFactors hq
  have ne : p ≠ q := fun he => Nat.not_dvd_ordCompl pp u0 (he.symm ▸ d)
  refine ⟨p,hp,q,Nat.mem_primeFactors.mpr ⟨qp,qm,h0⟩,h3,q3,ne,ho,?_⟩
  rw [← Nat.factorization_def _ qp,Nat.factorization_ordCompl] at qo
  unfold u at qo
  rw [Nat.factorization_ordCompl] at qo
  simpa [ne,ne.symm,show q ≠ 2 by omega, Nat.factorization_def m qp] using qo

/-- Two large primes leave a cofactor r below N^(1/5)/5. -/
lemma smallCofactor {N m p q : ℕ} (hm : 0 < m) (hbound : 5*m ≤ N)
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hne : p≠q)
    (hp' : N^2 < p^5) (hq' : N^2 < q^5) :
    ∃ r : ℕ, 0 < r ∧ m = p*q*r ∧ (5*r)^5 < N := by
  have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hne
  obtain ⟨r,hr⟩ := hcop.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro he; simp [he] at hr; omega)
  refine ⟨r,hr0,hr,?_⟩
  have hn : 0 < N := by omega
  have hlt : N^4 * (5*r)^5 < N^4 * N := calc
    _ = N^2*N^2 * (5*r)^5 := by ring
    _ < p^5*q^5 * (5*r)^5 := by gcongr
    _ = (5*m)^5 := by rw [hr]; ring
    _ ≤ N^5 := Nat.pow_le_pow_left hbound _
    _ = N^4*N := by ring
  exact lt_of_mul_lt_mul_left' hlt

lemma fromSieve (h1 : H1) (h2 : H2) (h3 : H3) (N : ℕ) (h4 : N%4=1)
    (he : ∃ s t : ℕ, N+3=4^s*(8*t+7)) (hf : Squarefree N) (hmod : N%3≠2) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = N+4 := by
  by_cases smallN : N < 230400
  · exact small N smallN h4 he
  have hN := le_of_not_gt smallN
  let m := fun z : ℕ => (N - z^2) / 4
  let A := (Finset.range (N.sqrt+1)).filter fun z =>
    z%2=1 ∧ z^2<N ∧ N≤5*z^2 ∧ ordCompl[2] (m z) % 4 = 1
  let U := A.filter fun z =>
    ∀ p ∈ (m z).primeFactors, p%4=3 → ¬Even (padicValNat p (m z)) → N < p^5
  let S := A.filter fun z =>
    ∀ p ∈ (m z).primeFactors, p%4=3 → ¬Even (padicValNat p (m z)) → N^2 < p^5
  let B := A.filter fun z =>
    ∃ p ∈ (m z).primeFactors, ∃ q ∈ (m z).primeFactors,
      p%4=3 ∧ q%4=3 ∧ p≠q ∧ N^2 < p^5 ∧ N^2 < q^5 ∧
      (5 * (m z / (p*q)))^5 < N
  have pos : 0 < U.card := baseCount h1 hN h4 he
  have mid : U.card ≤ 3*S.card := h2 N h4 he hf hmod hN
  by_contra fail
  have pair (z : ℕ) (hz : z ∈ S) :
      z ∈ B := by
    obtain ⟨ha,cut⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,odd,lt,cone,oddpart⟩ := Finset.mem_filter.mp ha
    have eq : N = 4*m z + z^2 := fromOdd h4 odd lt
    have bad : ¬ ∃ x y : ℕ, m z = x^2+y^2 := fun h => fail (ordered eq cone h)
    obtain ⟨p,hp,q,hq,p3,q3,ne,op,oq⟩ := obsPair oddpart bad
    have lp := cut p hp p3 op
    have lq := cut q hq q3 oq
    obtain ⟨r,_,er,b⟩ := smallCofactor (by omega : 0 < m z)
      (by omega : 5*m z ≤ N) hp hq ne lp lq
    refine Finset.mem_filter.mpr ⟨ha,p,hp,q,hq,p3,q3,ne,lp,lq,?_⟩
    have hpos : 0 < p*q := Nat.mul_pos (Nat.prime_of_mem_primeFactors hp).pos
      (Nat.prime_of_mem_primeFactors hq).pos
    rw [er,Nat.mul_div_cancel_left _ hpos]
    exact b
  have large : 4*B.card ≤ U.card := h3 N h4 he hf hmod hN
  have sub : S.card ≤ B.card := Finset.card_le_card (fun z hz => pair z hz)
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275656.main := by
  intro h1 h2 h3
  exact reduceOrdered (fromSieve h1 h2 h3)

end OMA.R_oeis_a275656_R3
