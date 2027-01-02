import OMAReductions.R_oeis_a373490_R1
import Mathlib

/-!
# The omitted part must contain 2 or 3

Write n = P/m with P = p#. The parent H1 is the equation D(n) = e L(n) in
cofactor form, where D is the arithmetic derivative and L the primorial
base logarithm. Suppose neither 2 nor 3 divides m, so both divide n.

Modulo 3, D(n) is the sum of n/q over the primes q dividing n. Every term
with q different from 3 is a multiple of 3, and n/3 is not, because n is
squarefree. So D(n) is not divisible by 3.

L(n) is the sum of (q-1)# over the same primes. For q at least 5 this
contains the factor 3, so modulo 3 only q = 2 and q = 3 remain. They give
1 + 2 = 3. Hence 3 divides e L(n) = D(n), a contradiction.

The two remaining tasks are the cases 2 dividing m, and 3 dividing m with
m odd.
-/

namespace OMA.R_oeis_a373490_R1_H1_R1
open OMA.S_oeis_a373490 ParallelPrimorial Nat Finset

private lemma five_le {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) : 5 ≤ q := by
  have := hq.two_le
  by_contra! h
  interval_cases q <;> first | omega | exact absurd hq (by norm_num)

private lemma log_three {n : ℕ} (hsq : Squarefree n) (n0 : n ≠ 0) (h2 : 2 ∣ n)
    (h3 : 3 ∣ n) : 3 ∣ plog n := by
  rw [log_sf hsq]
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, n0⟩
  have m3 : 3 ∈ n.primeFactors.erase 2 :=
    mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, n0⟩⟩
  rw [← add_sum_erase _ _ m2, ← add_sum_erase _ _ m3]
  have rest : 3 ∣ ∑ q ∈ (n.primeFactors.erase 2).erase 3, primorial (q-1) := by
    apply dvd_sum
    intro q hq
    obtain ⟨q3, hq⟩ := mem_erase.mp hq
    obtain ⟨q2, hq⟩ := mem_erase.mp hq
    have := five_le (Nat.prime_of_mem_primeFactors hq) q2 q3
    exact Nat.prime_three.dvd_primorial_iff.mpr (by omega)
  have e1 : primorial (2-1) = 1 := by decide
  have e2 : primorial (3-1) = 2 := by decide
  rw [e1, e2]
  omega

private lemma derivative_three {n : ℕ} (hsq : Squarefree n) (n0 : n ≠ 0) (h3 : 3 ∣ n) :
    ¬ 3 ∣ ader n := by
  rw [derivative_sf hsq]
  have m3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, n0⟩
  rw [← add_sum_erase _ _ m3]
  have rest : 3 ∣ ∑ q ∈ n.primeFactors.erase 3, n/q := by
    apply dvd_sum
    intro q hq
    obtain ⟨q3, hq⟩ := mem_erase.mp hq
    have qp := Nat.prime_of_mem_primeFactors hq
    have split : n = q * (n/q) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)).symm
    have nd : ¬ 3 ∣ q := fun h => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h).symm
    rw [split] at h3
    exact (Nat.prime_three.dvd_mul.mp h3).resolve_left nd
  have once : ¬ 3 ∣ n/3 := by
    rintro ⟨k, hk⟩
    have e : n = 3 * (n/3) := (Nat.mul_div_cancel' h3).symm
    have nine : 3 * 3 ∣ n := ⟨k, by omega⟩
    have := Nat.isUnit_iff.mp (hsq 3 nine)
    omega
  intro h
  exact once ((Nat.dvd_add_left rest).mp h)

private lemma coprime_six {p m e : ℕ} (hp : 127 < p) (hmd : m ∣ primorial p)
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) :
    m^2*e*(plog (primorial p)-plog m)+primorial p*ader m ≠ m*ader (primorial p) := by
  intro eq
  obtain ⟨n, hn⟩ := hmd
  have hm : primorial p = n*m := by rw [hn, Nat.mul_comm]
  have der := (cofactor_identity (e := e) hm).mpr eq
  have square : Squarefree (n*m) := hm ▸ squarefree_primorial p
  obtain ⟨-, sn, -⟩ := Nat.squarefree_mul_iff.mp square
  have n0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.zero_mul] at hm
    exact (primorial_pos p).ne' hm
  have d2 : 2 ∣ n*m := hm ▸ Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  have d3 : 3 ∣ n*m := hm ▸ Nat.prime_three.dvd_primorial_iff.mpr (by omega)
  have n2 : 2 ∣ n := (Nat.prime_two.dvd_mul.mp d2).resolve_right h2
  have n3 : 3 ∣ n := (Nat.prime_three.dvd_mul.mp d3).resolve_right h3
  apply derivative_three sn n0 n3
  rw [der]
  exact Dvd.dvd.mul_left (log_three sn n0 n2 n3) e

/-- The omitted product is even. -/
def H1 : Prop := ∀ p m e : ℕ, p.Prime → 127<p → m∣primorial p → ¬p∣m → 2∣m →
    22<(primorial p/m).primeFactors.card → 1<e → (∀q∈e.primeFactors,q∣m) →
    (e:ℚ)*m ≤ p*∑t∈(primorial p/m).primeFactors,(t:ℚ)⁻¹ →
    m^2*e*(plog (primorial p)-plog m)+primorial p*ader m≠m*ader (primorial p)

/-- The omitted product is odd and divisible by 3. -/
def H2 : Prop := ∀ p m e : ℕ, p.Prime → 127<p → m∣primorial p → ¬p∣m → ¬2∣m → 3∣m →
    22<(primorial p/m).primeFactors.card → 1<e → (∀q∈e.primeFactors,q∣m) →
    (e:ℚ)*m ≤ p*∑t∈(primorial p/m).primeFactors,(t:ℚ)⁻¹ →
    m^2*e*(plog (primorial p)-plog m)+primorial p*ader m≠m*ader (primorial p)

theorem main : H1 → H2 → OMA.R_oeis_a373490_R1.H1 := by
  intro h1 h2 p m e hp big md pm
  by_cases t : 2 ∣ m
  · exact h1 p m e hp big md pm t
  by_cases r : 3 ∣ m
  · exact h2 p m e hp big md pm t r
  intro _ _ _ _
  exact coprime_six big md t r

end OMA.R_oeis_a373490_R1_H1_R1
