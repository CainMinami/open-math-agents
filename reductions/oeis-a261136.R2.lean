import OMAStatements.S_oeis_a261136
import Mathlib

-- Reduction oeis-a261136.R2 of A261136: Primes p such that prime(p)-p+1 = prime(q) for some prime q.
-- Credit: @MonMothma1ABY
-- The prime-counting criterion is also used in the OEIS A261136 programs.
-- For the count at an enumerated prime, compare the primeCounting_nth_prime
-- method in mo-437857. Here we use Mathlib Nat.primeCounting'_nth_eq.

/-!
A dyadic sieve for the shifted prime and its rank

Write P for the one-based prime enumeration, D = P(p) - p + 1 and R = π(D).
The required witness is equivalent to the primality of D and R. First sieve
each value of size at most 4^m by primes through 2^(m - floor(m/7)).
We use m = n for R and m = n + 2 for D, with the size cutoff on D explicit.

H1 asks just for nonempty sifted sets at arbitrarily large scales. Both D and
R can still be composite. H2 and H3 ask separately for upper bounds on the
mean number of survivors divisible in one coordinate by a prime q in
(2^i, 2^(i+1)]. The mean is bounded by 3/2 times the population divided by
2^i. The inequalities involve no division and make sense for empty sets.

Here is the finite argument. Every remaining composite has a prime divisor
in one of the last k = floor(m/7) bands. The central binomial coefficient
bounds the number of possible divisors per band by strictly less than
2 * 2^i / i. Since i ≥ 6k, each band then accounts for strictly less than
1/(2k) of the population. This counts incidences, so overlapping divisors
and small primes counted as their own divisors cause no problem. Fewer than
half fail in either coordinate, leaving a simultaneous hit.
-/

namespace OMA.R_oeis_a261136_R2

private lemma rank_step {x : ℕ} (hx : x.Prime) :
    x.primeCounting = x.primeCounting' + 1 := by
  change Nat.count Nat.Prime (x + 1) = Nat.count Nat.Prime x + 1
  rw [Nat.count_succ, if_pos hx]

private lemma rank_prime (q : ℕ) (hq : 1 ≤ q) :
    (Nat.nth Nat.Prime (q - 1)).primeCounting = q := by
  rw [rank_step (Nat.prime_nth_prime _), Nat.primeCounting'_nth_eq]
  omega

private lemma witness_iff (x : ℕ) :
    (∃ q : ℕ, q.Prime ∧ x = Nat.nth Nat.Prime (q - 1)) ↔
      x.Prime ∧ x.primeCounting.Prime := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨Nat.prime_nth_prime _, by rwa [rank_prime q hq.pos]⟩
  · rintro ⟨hx, hk⟩
    refine ⟨x.primeCounting, hk, ?_⟩
    rw [rank_step hx, Nat.add_sub_cancel]
    exact (Nat.nth_count hx).symm

private lemma rank_bounds {p : ℕ} (hp : p.Prime) :
    let x := Nat.nth Nat.Prime (p - 1) - p + 1
    2 ≤ x ∧ 1 ≤ x.primeCounting ∧ x.primeCounting < p := by
  have hp2 := hp.two_le
  have hn := Nat.add_two_le_nth_prime (p - 1)
  let x := Nat.nth Nat.Prime (p - 1) - p + 1
  have hx : 2 ≤ x := by
    unfold x
    omega
  have hlt : x + 1 ≤ Nat.nth Nat.Prime (p - 1) := by
    unfold x
    omega
  refine ⟨hx, le_trans ?_ (Nat.monotone_primeCounting hx), ?_⟩
  · decide
  · have := Nat.monotone_primeCounting' hlt
    rw [Nat.primeCounting'_nth_eq] at this
    change Nat.primeCounting' (x + 1) < p
    omega

/-- Multiply the primes in a band and compare with the central binomial coefficient. -/
private lemma band_size (i : ℕ) :
    i * ((Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime).card < 2 * 2 ^ i := by
  let s := (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime
  have hdvd : (∏ p ∈ s, p) ∣ Nat.centralBinom (2 ^ i) := by
    apply Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime)
    intro p hp
    obtain ⟨hu, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hu
    rw [pow_succ] at hhi
    rw [Nat.centralBinom, two_mul]
    exact hprime.dvd_choose_add hlo hlo (by omega)
  have hpow : (2 : ℕ) ^ (i * s.card) ≤ ∏ p ∈ s, p := by
    rw [pow_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)
  have hlt := (hpow.trans (Nat.le_of_dvd (Nat.centralBinom_pos _) hdvd)).trans_lt
    (Nat.centralBinom_lt_four_pow (by positivity))
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul] at hlt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hlt

private lemma locate {a b q : ℕ} (hlo : 2 ^ a < q) (hhi : q ≤ 2 ^ b) :
    ∃ i ∈ Finset.Ico a b, 2 ^ i < q ∧ q ≤ 2 ^ (i + 1) := by
  have hz : 0 < 2 ^ a := by positivity
  have hp : 1 < q := by omega
  let i := Nat.log 2 (q - 1)
  have hlo' : a ≤ i := Nat.le_log_of_pow_le (by decide) (by omega)
  have hpow : 2 ^ i ≤ q - 1 := Nat.pow_log_le_self 2 (by omega)
  have hu : q - 1 < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hib : i < b := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    omega
  exact ⟨i, Finset.mem_Ico.mpr ⟨hlo',hib⟩, by omega, by omega⟩

/-- With k bands remaining, each consumes less than one part in 2k. -/
private lemma mass_bound {i k s e t : ℕ} (hs : 0 < s) (hi : 6*k ≤ i)
    (ht : i * t < 2 * 2 ^ i) (he : 2 * 2 ^ i * e ≤ 3 * t * s) :
    2 * k * e < s := by
  have h1 := Nat.mul_le_mul_right e hi
  have h2 := Nat.mul_le_mul_left i he
  have h3 := Nat.mul_lt_mul_of_pos_right ht hs
  by_contra! h
  have h4 := Nat.mul_le_mul_left (3 * (2 * 2 ^ i)) h
  have h5 := Nat.mul_le_mul_left (2 * 2 ^ i) h1
  nlinarith only [h2, h3, h4, h5]

/-- Cover composite entries by the divisibility sets of their least factors. -/
private lemma few_bad (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℕ)
    (m : ℕ) (hm : 7 ≤ m)
    (hf : ∀ p ∈ s, 0 < f p ∧ f p ≤ (2 ^ m) ^ 2 ∧ 2 ^ (m - m / 7) < (f p).minFac)
    (hc : ∀ i ∈ Finset.Ico (m - m / 7) m,
      let Q := (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime
      2 * 2 ^ i * (∑ q ∈ Q, (s.filter (fun p => q ∣ f p)).card) ≤
        3 * Q.card * s.card) :
    2 * (s.filter (fun p => ¬ (f p).Prime)).card < s.card := by
  let k := m / 7
  let I := Finset.Ico (m - k) m
  let Q := fun i : ℕ => (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime
  let R := fun q : ℕ => s.filter (fun p => q ∣ f p)
  let E := fun i : ℕ => ∑ q ∈ Q i, (R q).card
  let bad := s.filter (fun p => ¬ (f p).Prime)
  have hk : 0 < k ∧ 7 * k ≤ m := by
    unfold k
    omega
  have hi : I.Nonempty := ⟨m - k, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hcI : I.card = k := by
    unfold I
    rw [Nat.card_Ico]
    omega
  have hsub : bad ⊆ I.biUnion (fun i => (Q i).biUnion R) := by
    intro p hp
    obtain ⟨hps, hnp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpos, hsize, hmin⟩ := hf p hps
    have hsquare := (Nat.minFac_sq_le_self hpos hnp).trans hsize
    have hbound : (f p).minFac ≤ 2 ^ m := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ (0 : ℕ))).mp hsquare
    have hne : f p ≠ 1 := by
      intro h
      rw [h, Nat.minFac_one] at hmin
      have : 0 < 2 ^ (m - m / 7) := by positivity
      omega
    obtain ⟨i,hi',hl,hu⟩ := locate hmin hbound
    refine Finset.mem_biUnion.mpr ⟨i,hi', Finset.mem_biUnion.mpr ⟨(f p).minFac,?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl,hu⟩, Nat.minFac_prime hne⟩
    · exact Finset.mem_filter.mpr ⟨hps, Nat.minFac_dvd _⟩
  have hcard : bad.card ≤ ∑ i ∈ I, E i := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
  have hlt : ∑ i ∈ I, 2 * k * E i < ∑ _i ∈ I, s.card := by
    apply Finset.sum_lt_sum_of_nonempty hi
    intro i hii
    have hl := (Finset.mem_Ico.mp hii).1
    exact mass_bound (Finset.card_pos.mpr hs) (by omega : 6 * k ≤ i) (band_size i) (hc i hii)
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hcI] at hlt
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  rw [← mul_assoc, mul_comm k 2]
  exact (Nat.mul_le_mul_left _ hcard).trans_lt hlt

private lemma both_prime (s : Finset ℕ) (f g : ℕ → ℕ)
    (hf : 2 * (s.filter (fun p => ¬ (f p).Prime)).card < s.card)
    (hg : 2 * (s.filter (fun p => ¬ (g p).Prime)).card < s.card) :
    ∃ p ∈ s, (f p).Prime ∧ (g p).Prime := by
  by_contra! h
  have hsub : s ⊆ (s.filter (fun p => ¬ (f p).Prime)) ∪
      (s.filter (fun p => ¬ (g p).Prime)) := by
    intro p hp
    by_cases hfp : (f p).Prime
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h p hp hfp⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hfp⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Simultaneous avoidance of small prime divisors at unbounded scales. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N,
    let D := fun p : ℕ => Nat.nth Nat.Prime (p - 1) - p + 1
    let R := fun p : ℕ => (D p).primeCounting
    let S := (Finset.Ioc (2 ^ (n - n / 7)) ((2 ^ n) ^ 2)).filter (fun p =>
      p.Prime ∧ D p ≤ (2 ^ (n + 2)) ^ 2 ∧
      2 ^ (n + 2 - (n + 2) / 7) < (D p).minFac ∧ 2 ^ (n - n / 7) < (R p).minFac)
    S.Nonempty

/-- Mean divisibility in each remaining band for the shifted value. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    let D := fun p : ℕ => Nat.nth Nat.Prime (p - 1) - p + 1
    let R := fun p : ℕ => (D p).primeCounting
    let S := (Finset.Ioc (2 ^ (n - n / 7)) ((2 ^ n) ^ 2)).filter (fun p =>
      p.Prime ∧ D p ≤ (2 ^ (n + 2)) ^ 2 ∧
      2 ^ (n + 2 - (n + 2) / 7) < (D p).minFac ∧ 2 ^ (n - n / 7) < (R p).minFac)
    let m := n + 2
    ∀ i ∈ Finset.Ico (m - m / 7) m,
      let Q := (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime
      2 * 2 ^ i * (∑ q ∈ Q, (S.filter (fun p => q ∣ D p)).card) ≤
        3 * Q.card * S.card

/-- Mean divisibility in each remaining band for the prime count. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    let D := fun p : ℕ => Nat.nth Nat.Prime (p - 1) - p + 1
    let R := fun p : ℕ => (D p).primeCounting
    let S := (Finset.Ioc (2 ^ (n - n / 7)) ((2 ^ n) ^ 2)).filter (fun p =>
      p.Prime ∧ D p ≤ (2 ^ (n + 2)) ^ 2 ∧
      2 ^ (n + 2 - (n + 2) / 7) < (D p).minFac ∧ 2 ^ (n - n / 7) < (R p).minFac)
    let m := n
    ∀ i ∈ Finset.Ico (m - m / 7) m,
      let Q := (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime
      2 * 2 ^ i * (∑ q ∈ Q, (S.filter (fun p => q ∣ R p)).card) ≤
        3 * Q.card * S.card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a261136.main := by
  intro h1 h2 h3
  obtain ⟨N₂, h₂⟩ := h2
  obtain ⟨N₃, h₃⟩ := h3
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hn, hS⟩ := h1 (N₂ + N₃ + 2 * B + 7)
  let D := fun p : ℕ => Nat.nth Nat.Prime (p - 1) - p + 1
  let R := fun p : ℕ => (D p).primeCounting
  let S := (Finset.Ioc (2 ^ (n - n / 7)) ((2 ^ n) ^ 2)).filter (fun p =>
    p.Prime ∧ D p ≤ (2 ^ (n + 2)) ^ 2 ∧
    2 ^ (n + 2 - (n + 2) / 7) < (D p).minFac ∧ 2 ^ (n - n / 7) < (R p).minFac)
  have hs : S.Nonempty := hS
  have hd := few_bad S hs D (n + 2) (by omega) (by
    intro p hp
    obtain ⟨_,hp',hd',hm,_⟩ := Finset.mem_filter.mp hp
    exact ⟨lt_of_lt_of_le (by decide : 0 < 2) (rank_bounds hp').1, hd',hm⟩)
    (h₂ n (by omega))
  have hr := few_bad S hs R n (by omega) (by
    intro p hp
    obtain ⟨hpI,hp',_,_,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hl,hu⟩ := rank_bounds hp'
    exact ⟨hl,hu.le.trans (Finset.mem_Ioc.mp hpI).2,hm⟩)
    (h₃ n (by omega))
  obtain ⟨p,hp,hpd,hpr⟩ := both_prime S D R hd hr
  obtain ⟨hpI,hp',_⟩ := Finset.mem_filter.mp hp
  refine ⟨p, ⟨hp', (witness_iff (D p)).mpr ⟨hpd,hpr⟩⟩, ?_⟩
  have hx : n - n / 7 < 2 ^ (n - n / 7) := Nat.lt_two_pow_self
  have hy := (Finset.mem_Ioc.mp hpI).1
  omega

end OMA.R_oeis_a261136_R2
