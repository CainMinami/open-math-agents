import OMAReductions.R_mo_331984_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Ring

/-!
# Shifted divisors and a small-prime search for the diagonal Goldbach case

Source: https://mathoverflow.net/questions/331984
Credit: @retiredrats

Put u = 2p-1. The previous filters cover preimages supported on at most
two primes. This reduction gives a product test for support sizes three
and four and a different bounded search for larger supports.

For C = phi(d) and A = d-C, removing powers of two distinct primes b,c
outside d gives the test (Ab+C)(Ac+C) = At+dC. For d a prime a this
specializes to (a+b-1)(a+c-1) = t+a(a-1). The factors beyond the
first occurrences of b and c simply scale t.

If a preimage x has at least five distinct prime factors, its least
prime q leaves a cofactor m=x/q with q^4 <= m <= u. The lower bound
uses four further prime factors and the upper bound counts the
multiples of q. For each m, test only u and u-phi(m) divided by
m-phi(m), depending on whether q divides m. H2 is the open coverage
problem. The implications used below do not assume a Goldbach theorem.
-/

namespace OMA.R_mo_331984_R1_H2_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ d b c i j t : ℕ, 1 < d → b.Prime → c.Prime → b ≠ c → ¬ b ∣ d → ¬ c ∣ d →
    let C := d.totient
    let A := d - C
    (A*b+C)*(A*c+C) = A*t+d*C →
    let x := d * b^(i+1) * c^(j+1)
    x = b^i*c^j*t + x.totient

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime →
    (¬ ∃ a b i j : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
      2 * p - 1 = a ^ i * b ^ j * (a + b - 1)) →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ 2 * p - 1 = q ^ e) →
    let u := 2*p-1
    (∃ d b c i j t : ℕ, 1 < d ∧ d ≤ u ∧ d.primeFactors.card ≤ 2 ∧
      b.Prime ∧ c.Prime ∧ b < c ∧ ¬ b ∣ d ∧ ¬ c ∣ d ∧
      u = b^i*c^j*t ∧
      ((d-d.totient)*b+d.totient)*((d-d.totient)*c+d.totient) =
        (d-d.totient)*t+d*d.totient) ∨
    (∃ m q : ℕ, 2 ≤ m ∧ m ≤ u ∧ q.Prime ∧ q^4 ≤ m ∧
      u = q*(m-m.totient) + if q ∣ m then 0 else m.totient)

theorem main : H1 → H2 → OMA.R_mo_331984_R1_H2_R1_H2_R1.H2 := by
  intro shift cover p hp hprime htwo hone
  rcases cover p hp hprime htwo hone with
    ⟨d,b,c,i,j,t,hd,_,_,hb,hc,hbc,hbd,hcd,hu,h⟩ | ⟨m,q,_,_,hq,_,hu⟩
  · refine ⟨d * b^(i+1) * c^(j+1), ?_⟩
    rw [hu]
    exact shift d b c i j t hd hb hc hbc.ne hbd hcd h
  · refine ⟨q*m, ?_⟩
    have hm := Nat.totient_le m
    have split : q * (m - m.totient) + q * m.totient = q * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hm]
    by_cases dv : q ∣ m
    · rw [if_pos dv, Nat.add_zero] at hu
      rw [hu, Nat.totient_mul_of_prime_of_dvd hq dv]
      exact split.symm
    · rw [if_neg dv] at hu
      have step : m.totient + (q-1)*m.totient = q*m.totient := by
        rw [Nat.add_comm, ← Nat.succ_mul, show (q-1).succ = q by have := hq.pos; omega]
      rw [hu, Nat.totient_mul_of_prime_of_not_dvd hq dv, Nat.add_assoc, step]
      exact split.symm

end OMA.R_mo_331984_R1_H2_R1_H2_R1_H2_R2
