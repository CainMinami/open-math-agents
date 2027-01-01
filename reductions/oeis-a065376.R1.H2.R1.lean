import OMAReductions.R_oeis_a065376_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A065376

namespace OMA.R_oeis_a065376_R1_H2_R1

open Finset ArithmeticFunction

/-
The direct check through 100000 only needs roots 2,4,...,58.
For larger q, sift residuals by all primes up to q^(2/5).
Those left are either primes or products of two primes, including
squares. The exact Liouville identity below shows that a nonpositive
sum suffices to make at least half the surviving residuals prime.
-/

/-- Lower sieve problem, allowing semiprimes. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 100000 < q → q % 3 = 2 →
    (∀ k : ℕ, 0 < k → q ≠ 2 + k^2) →
    let S := (Icc 1 (Nat.sqrt q)).filter (fun j =>
      let r := q - (2*j)^2
      1 < r ∧ q^2 < r.minFac^5)
    S.Nonempty

/-- Sign of the Liouville sum on the sifted set. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 100000 < q → q % 3 = 2 →
    (∀ k : ℕ, 0 < k → q ≠ 2 + k^2) →
    let S := (Icc 1 (Nat.sqrt q)).filter (fun j =>
      let r := q - (2*j)^2
      1 < r ∧ q^2 < r.minFac^5)
    (∑ j ∈ S, liouville (q - (2*j)^2)) ≤ 0

/-- A single gcd with 316! detects compositeness in this range. -/
theorem sieve_prime {m : ℕ} (hm : 1 < m) (hu : m ≤ 100000)
    (hg : m.gcd (Nat.factorial 316) = 1) : m.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  have hb : m.minFac ≤ 316 := by
    by_contra! h
    have hh : 100489 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h 2
    omega
  exact Nat.not_coprime_of_dvd_of_dvd (Nat.minFac_prime hm.ne').one_lt
    (Nat.minFac_dvd m) (Nat.dvd_factorial (Nat.minFac_pos m) hb)
    (Nat.coprime_iff_gcd_eq_one.mpr hg)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 30000 in
theorem table :
    (List.range' 0 15333).all (fun i =>
      let q := 8003 + 6*i
      q.gcd (Nat.factorial 316) != 1 ||
        (List.range' 1 29).any (fun j =>
          (q - (2*j)^2).gcd (Nat.factorial 316) == 1)) = true := by
  decide +kernel

theorem finite_case (q : ℕ) (hq : q.Prime) (hl : 8000 < q)
    (hu : q ≤ 100000) (hr : q % 3 = 2) :
    ∃ j : ℕ, 0 < j ∧ (q - (2*j)^2).Prime := by
  have ho : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  let i := (q-8003)/6
  have he : 8003 + 6*i = q := by unfold i; omega
  have hi : i ∈ List.range' 0 15333 := by
    rw [List.mem_range']
    exact ⟨i,by unfold i; omega,by simp⟩
  have hg : q.gcd (Nat.factorial 316) = 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one, hq.coprime_iff_not_dvd, hq.dvd_factorial]
    omega
  have h := List.all_eq_true.mp table i hi
  simp only [he,hg,bne_self_eq_false,Bool.false_or,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨j,hj,hw⟩ := h
  rw [List.mem_range'] at hj
  obtain ⟨r,hr',he'⟩ := hj
  have hsq : (2*j)^2 ≤ 3364 := Nat.pow_le_pow_left (by omega : 2*j ≤ 58) 2
  exact ⟨j,by omega,sieve_prime (by omega) (by omega) hw⟩

/-- The complementary factor to the least prime divisor must be prime. -/
theorem semiprime {r q : ℕ} (hr : 1 < r) (hb : r ≤ q) (hs : q^2 < r.minFac^5)
    (hn : ¬r.Prime) : ∃ p t : ℕ, p.Prime ∧ t.Prime ∧ r = p*t := by
  have hp := Nat.minFac_prime hr.ne'
  obtain ⟨t,ht⟩ := Nat.minFac_dvd r
  have ht0 : t ≠ 0 := by
    intro he
    rw [he,mul_zero] at ht
    omega
  have ht1 : t ≠ 1 := by
    intro he
    rw [he,mul_one] at ht
    exact hn (Nat.prime_def_minFac.mpr ⟨hr,ht.symm⟩)
  refine ⟨_,t,hp,?_,ht⟩
  by_contra hc
  have hdiv : t.minFac ∣ r := (Nat.minFac_dvd t).trans
    (show t ∣ r by rw [ht]; exact dvd_mul_left _ _)
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime ht1).two_le hdiv
  have hsq := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self
    (Nat.pos_of_ne_zero ht0) hc)
  have hcube : r.minFac^3 ≤ q := calc
    _ = r.minFac * r.minFac^2 := by ring
    _ ≤ r.minFac*t := Nat.mul_le_mul_left _ hsq
    _ = r := ht.symm
    _ ≤ q := hb
  have hbad : r.minFac^5 ≤ q^2 := calc
    _ ≤ r.minFac^6 := Nat.pow_le_pow_right (Nat.minFac_pos _) (by decide)
    _ = (r.minFac^3)^2 := by ring
    _ ≤ q^2 := Nat.pow_le_pow_left hcube 2
  exact hs.not_ge hbad

theorem parity_identity {q : ℕ} (S : Finset ℕ) (g : ℕ → ℕ)
    (hs : ∀ j ∈ S, 1 < g j ∧ g j ≤ q ∧ q^2 < (g j).minFac^5) :
    (∑ j ∈ S, liouville (g j)) =
      (S.card : ℤ) - 2*((S.filter fun j => (g j).Prime).card : ℤ) := by
  have hprime (p : ℕ) (hp : p.Prime) : liouville p = -1 := by
    rw [liouville_apply hp.ne_zero,cardFactors_apply_prime hp,pow_one]
  calc
    _ = ∑ j ∈ S, ((1 : ℤ) - 2*(if (g j).Prime then 1 else 0)) := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hr,hb,hrf⟩ := hs j hj
      by_cases hp : (g j).Prime
      · rw [if_pos hp,hprime _ hp]
        norm_num
      · obtain ⟨p,t,hp',ht,he⟩ := semiprime hr hb hrf hp
        rw [if_neg hp,he,liouville_apply_mul,hprime _ hp',hprime _ ht]
        norm_num
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum,sum_boole]
      simp

theorem main : H1 → H2 → OMA.R_oeis_a065376_R1.H2 := by
  intro sieve parity q hq hlo hr hex
  by_cases hu : q ≤ 100000
  · exact finite_case q hq hlo hu hr
  let g := fun j : ℕ => q - (2*j)^2
  let S := (Icc 1 (Nat.sqrt q)).filter fun j => 1 < g j ∧ q^2 < (g j).minFac^5
  have hs : S.Nonempty := sieve q hq (by omega) hr hex
  have hsum : (∑ j ∈ S, liouville (g j)) ≤ 0 := parity q hq (by omega) hr hex
  rw [parity_identity (q := q) S g (by
    intro j hj
    have hh := (mem_filter.mp hj).2
    exact ⟨hh.1,Nat.sub_le _ _,hh.2⟩)] at hsum
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < (S.filter fun j => (g j).Prime).card by
      have := card_pos.mpr hs
      omega)
  obtain ⟨hm,hp⟩ := mem_filter.mp hj
  exact ⟨j,(mem_Icc.mp (mem_filter.mp hm).1).1,hp⟩

end OMA.R_oeis_a065376_R1_H2_R1
