import OMAReductions.R_oeis_a236025_R1_H3_R1

/-!
For the equal-count branch, the small prime divisor forces another
prime divisor strictly above the base Y = k v². Remove the full power
of that prime from the larger input. Its divisor sum is then replaced
by an explicit geometric series times the divisor sum of a cofactor
with at most half the original number of divisors.
-/

namespace OMA.R_oeis_a236025_R1_H3_R1_H2_R1
open ArithmeticFunction Finset

/-- A smooth number with a small prime factor cannot attain this divisor sum. -/
def H1 : Prop :=
  ∀ n k v a : ℕ, 1 < n → 0 < k → n.minFac < v → n.divisors.card = 2*a →
    sigma 1 n = (k*v^2)^a → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ k*v^2 < q

/-- Extract the large prime power, retaining the exact count and the size bound. -/
def H2 : Prop :=
  ∀ n Y a q : ℕ, 1 < n → n.divisors.card = 2*a → sigma 1 n = Y^a →
    q.Prime → q ∣ n → Y < q →
    ∃ j c : ℕ, 0 < j ∧ j < a ∧ 1 < c ∧ c < Y^(a-j) ∧
      ¬ q ∣ c ∧ n = q^j*c ∧ c.divisors.card ≤ a ∧
      (j+1)*c.divisors.card = 2*a ∧ (∑ i ∈ range (j+1), q^i)*sigma 1 c = Y^a

/-- The remaining collision is between a full input and a small cofactor.
In particular, the prime in the geometric series is larger than k v². -/
def H3 : Prop :=
  ∀ k r u v a m q j c : ℕ, 0 < k → Squarefree k → 10 ≤ u → u < v →
    9*v < 10*u → 380*v < r → 3 ≤ a → 100000000 < m →
    ¬m.Prime → m.divisors.card = 2*a → m+1=k*(u+r)^2 → sigma 1 m=(k*u^2)^a →
    q.Prime → k*v^2 < q → 0 < j → j < a → 1 < c → c < (k*v^2)^(a-j) →
    ¬ q ∣ c → c.divisors.card ≤ a → (j+1)*c.divisors.card = 2*a →
    c.minFac*(v-u) < u → q^j*c+1 = k*(v+r)^2 →
    (∑ i ∈ range (j+1), q^i)*sigma 1 c = (k*v^2)^a → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a236025_R1_H3_R1.H2 := by
  intro large peel tail k r u v e m n hk sf hu huv hclose hr he hm hmn _ht hsmall
    hmp _hnp cm cn em en sm sn
  have hn : 1 < n := by omega
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hpu : n.minFac < u :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega : 0 < v-u)) hsmall
  obtain ⟨q,hq,hd,hbig⟩ := large n k v (e+1) hn hk (by omega) cn sn
  have hv : v ≤ k*v^2 := by
    have h := Nat.le_mul_of_pos_left (v^2) hk
    nlinarith
  obtain ⟨j,c,hj,hja,hc,hcl,hnd,hnc,hca,hcc,hsc⟩ :=
    peel n (k*v^2) (e+1) q hn cn sn hq hd hbig
  have hdv : n.minFac ∣ q^j*c := by
    rw [← hnc]
    exact Nat.minFac_dvd n
  have hpc : n.minFac ∣ c := by
    rcases hp.dvd_mul.mp hdv with h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
      omega
    · exact h
  have hmin : c.minFac ≤ n.minFac := Nat.minFac_le_of_dvd hp.two_le hpc
  have hcm := lt_of_le_of_lt (Nat.mul_le_mul_right (v-u) hmin) hsmall
  exact tail k r u v (e+1) m q j c hk sf hu huv hclose hr (by omega) hm hmp cm em sm
    hq hbig hj hja hc hcl hnd hca hcc hcm (by rwa [← hnc]) hsc

end OMA.R_oeis_a236025_R1_H3_R1_H2_R1