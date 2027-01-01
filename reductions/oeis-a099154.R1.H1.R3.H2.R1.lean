import OMAReductions.R_oeis_a099154_R1_H1_R3

/-!
Translate the sieve to the right endpoints n of each pair (n-2,n).
For a surviving composite n the smaller prime is at most k, while
its partner is strictly larger than k. Count such n once by their
small divisor. In each row with fixed small divisor, the cofactor
is prime and runs over a much shorter interval. This leaves a
comparison between the total number of such pairs and the number
of ends coprime to the small-prime sieve at both endpoints.

The factorization argument is adapted from @treybeathard-jpg in
the parent reduction.
-/

namespace OMA.R_oeis_a099154_R1_H1_R3_H2_R1
open ArithmeticFunction Finset

theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

lemma fibre {k n p : ℕ} (hk : 2 ≤ k) (lo : k^2 < n) (hi : n < (k+1)^2)
    (rough : (k+1)^2 < n.minFac^3) (hp : Nat.Prime p) (pk : p ≤ k)
    (dv : p ∣ n) :
    n.minFac = p ∧ (n/p).Prime ∧ k < n/p := by
  have mn : 1 < n := by nlinarith
  have nk : k < n := by nlinarith
  have hn : ¬ n.Prime := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp h).mp dv
    omega
  obtain ⟨s,hs,le,eq⟩ := semiprime_of_rough_composite mn hn (hi.trans rough)
  have sk : k < s := by
    by_contra! h
    exact lo.not_ge (eq.le.trans (by simpa only [sq] using Nat.mul_le_mul (le.trans h) h))
  have ps : ¬ p ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hs).mp h
    omega
  have pd := (hp.dvd_mul.mp (dv.trans (dvd_of_eq eq))).resolve_right ps
  have ep := (Nat.prime_dvd_prime_iff_eq hp (Nat.minFac_prime (by omega : n ≠ 1))).mp pd
  rw [← ep] at eq
  have val : n/p=s := by nth_rw 1 [eq]; exact Nat.mul_div_cancel_left _ hp.pos
  rw [val]
  exact ⟨ep.symm,hs,sk⟩

lemma small_free {n t : ℕ} (hn : 1 < n) :
    t < n.minFac ↔ n.Coprime t.factorial := by
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp dn dt
    exact (not_le_of_gt h) ((Nat.minFac_le_of_dvd hp.two_le dn).trans (hp.dvd_factorial.mp dt))
  · intro h
    by_contra! le
    have dv := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) le)
    rw [h.gcd_eq_one] at dv
    exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one dv

lemma cube_iff {n t k : ℕ} (hn : 1 < n) (lt : t^3 ≤ (k+1)^2) (gt : (k+1)^2 < (t+1)^3) :
    (k+1)^2 < n.minFac^3 ↔ n.Coprime t.factorial := by
  rw [← small_free hn]
  constructor
  · intro h
    by_contra! le
    exact h.not_ge ((Nat.pow_le_pow_left le 3).trans lt)
  · intro h
    exact gt.trans_le (Nat.pow_le_pow_left h 3)

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ S : Finset ℕ,
    (∀ n ∈ S, k^2 < n ∧ n < (k+1)^2 ∧ (k+1)^2 < n.minFac^3) →
    (∑ n ∈ S, liouville n) =
      2*(∑ p ∈ k.primesLE, ((S.filter fun n => p ∣ n).card:ℤ)) - S.card

def H2 : Prop :=
  ∀ k t p : ℕ, 2 ≤ k → t < k → p.Prime → p ≤ k →
    t^3 ≤ (k+1)^2 → (k+1)^2 < (t+1)^3 →
    let S := (Ico (k^2+3) ((k+1)^2)).filter (fun n =>
      (k+1)^2 < n.minFac^3 ∧ (k+1)^2 < (n-2).minFac^3)
    (S.filter (fun n => p ∣ n)).card =
      ((Icc (k+1) (((k+1)^2-1)/p)).filter (fun r =>
        t < p ∧ k^2+2 < p*r ∧ Nat.Prime r ∧ (p*r-2).Coprime t.factorial)).card

def H3 : Prop :=
  ∀ k t : ℕ, 20480 ≤ k → t^3 ≤ (k+1)^2 → (k+1)^2 < (t+1)^3 →
    let B := t.factorial
    let S := (Ico (k^2+3) ((k+1)^2)).filter (fun n =>
      n.Coprime B ∧ (n-2).Coprime B)
    2 * (∑ p ∈ k.primesLE,
      ((Icc (k+1) (((k+1)^2-1)/p)).filter (fun r =>
        t < p ∧ k^2+2 < p*r ∧ Nat.Prime r ∧ (p*r-2).Coprime B)).card) < S.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a099154_R1_H1_R3.H2 := by
  intro signs rows sieve k hk
  let P := fun x : ℕ => x^3 ≤ (k+1)^2
  let t := Nat.findGreatest P k
  have lt : t^3 ≤ (k+1)^2 := Nat.findGreatest_spec (P:=P) (Nat.zero_le k) (by simp [P])
  have tk : t < k := by
    by_contra! le
    have := (Nat.pow_le_pow_left le 3).trans lt
    nlinarith [mul_le_mul_of_nonneg_right (by omega : 5 ≤ k) (Nat.zero_le (k^2))]
  have gt : (k+1)^2 < (t+1)^3 :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self t) tk)
  let S := (Ico (k^2+3) ((k+1)^2)).filter (fun n =>
    (k+1)^2 < n.minFac^3 ∧ (k+1)^2 < (n-2).minFac^3)
  have all (n : ℕ) (h : n ∈ S) : k^2 < n ∧ n < (k+1)^2 ∧ (k+1)^2 < n.minFac^3 := by
    obtain ⟨hr,hc,_⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Ico.mp hr
    exact ⟨by omega,hi,hc⟩
  have e : S = (Ico (k^2+3) ((k+1)^2)).filter (fun n =>
      n.Coprime t.factorial ∧ (n-2).Coprime t.factorial) := by
    apply filter_congr
    intro n hn
    have := (mem_Ico.mp hn).1
    have hn3 : 3 < n := by nlinarith
    have hn1 : 1 < n := by omega
    exact and_congr (cube_iff hn1 lt gt) (cube_iff (by omega) lt gt)
  let L := (Ico (k^2+1) ((k+1)^2-2)).filter (fun n =>
    (k+1)^2 < n.minFac^3 ∧ (k+1)^2 < (n+2).minFac^3)
  have shift : (∑ n ∈ L, liouville (n+2)) = ∑ n ∈ S, liouville n := by
    apply sum_bij (fun n _ => n+2)
    · intro n hn
      obtain ⟨hr,hl,hu⟩ := mem_filter.mp hn
      obtain ⟨lo,hi⟩ := mem_Ico.mp hr
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hu,by simpa using hl⟩
    · intro n _ m _ eq
      omega
    · intro n hn
      obtain ⟨hr,hl,hu⟩ := mem_filter.mp hn
      obtain ⟨lo,hi⟩ := mem_Ico.mp hr
      have e : n-2+2=n := by omega
      exact ⟨n-2,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hu,by rw [e]; exact hl⟩,e⟩
    · intros
      rfl
  change (∑ n ∈ L, liouville (n+2)) < 0
  rw [shift]
  rw [signs k (by omega) S all, sub_neg]
  have cmp : 2*(∑ p ∈ k.primesLE, (S.filter fun n => p ∣ n).card) < S.card := by
    have z := sieve k t hk lt gt
    refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq z (congrArg Finset.card e.symm))
    congr 1
    refine sum_congr rfl fun p hp => ?_
    exact rows k t p (by omega) tk (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1 lt gt
  exact_mod_cast cmp

end OMA.R_oeis_a099154_R1_H1_R3_H2_R1
