import OMAStatements.S_oeis_a248590

-- Reduction oeis-a248590.R1 of A248590: Least positive integer m such that prime(m) == 1 (mod m + n).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a248590_R1

/- Write the desired prime as k*t+1-d where d = 0 or 2 and t = m+n.
   For k = 1 and 2, the first level crossing decides the whole quotient.
   Otherwise S keeps each x whose rank, if it were prime, would be t-n.

   Write p for the least prime factor of x and q for x/p. At level j we
   retain q^j < p^(j+1), equivalently p^(2*j+1) > x^j. A counts all
   survivors and B counts products of two primes in the same region.

   Compare level j with j+1 and j*(j+2) for j from 3 through 10.
   The exponents are chosen using the identity
     (1+1/(j+1)) * (1+1/(j*(j+2))) = 1+1/j.
   H1 is a lower estimate for survivors. The intermediate levels
   cancel, leaving A 3 against A 11 and the quadratic levels.
   H2 bounds counts of prime products over those same comparisons.
   Both estimates are open. -/
def H1 : Prop :=
  ∀ n d : ℕ, 6 ≤ n → (d = 0 ∨ d = 2) →
    (∀ k : ℕ, k = 1 ∨ k = 2 →
      let r := n - d/k
      ∃ t, r ≤ t ∧ t ≤ 3*r+4 ∧ Nat.primeCounting (k*t+1) + r = t ∧
        ¬ Nat.Prime (k*(t+1)+1) ∧ ¬ Nat.Prime (k*t+1)) →
    ∀ S : Finset ℕ, S.Nonempty →
      (∀ x, x ∈ S ↔ ∃ k t : ℕ, 3 ≤ k ∧ n < t ∧ t < n^2 ∧
        x = k*t+1-d ∧ Nat.count Nat.Prime x + 1 + n = t) →
      let A := fun i : ℕ => (S.filter fun x => (x / x.minFac)^i < x.minFac^(i+1)).card
      (∑ j ∈ Finset.Icc 3 10, A j) <
        ∑ j ∈ Finset.Icc 3 10, (A (j+1) + A (j*(j+2)))

def H2 : Prop :=
  ∀ n d : ℕ, 6 ≤ n → (d = 0 ∨ d = 2) →
    (∀ k : ℕ, k = 1 ∨ k = 2 →
      let r := n - d/k
      ∃ t, r ≤ t ∧ t ≤ 3*r+4 ∧ Nat.primeCounting (k*t+1) + r = t ∧
        ¬ Nat.Prime (k*(t+1)+1) ∧ ¬ Nat.Prime (k*t+1)) →
    ∀ S : Finset ℕ, S.Nonempty →
      (∀ x, x ∈ S ↔ ∃ k t : ℕ, 3 ≤ k ∧ n < t ∧ t < n^2 ∧
        x = k*t+1-d ∧ Nat.count Nat.Prime x + 1 + n = t) →
      let A := fun i : ℕ => (S.filter fun x => (x / x.minFac)^i < x.minFac^(i+1)).card
      let B := fun i : ℕ => {x : ℕ | x ∈ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        p ≤ q ∧ x = p*q ∧ q^i < p^(i+1)}.ncard
      (∑ j ∈ Finset.Icc 3 10, (B (j+1) + B (j*(j+2)))) ≤
        ∑ j ∈ Finset.Icc 3 10, A j

lemma rank_ident {p m : ℕ} (hp : Nat.Prime p)
    (h : Nat.primeCounting p = m) : OMA.S_oeis_a248590.prime m = p := by
  unfold OMA.S_oeis_a248590.prime
  change Nat.count Nat.Prime (p+1) = m at h
  rw [Nat.count_succ_eq_succ_count_iff.mpr hp] at h
  rw [← h, Nat.add_sub_cancel, Nat.nth_count hp]

lemma step_rank (x : ℕ) :
    Nat.primeCounting (x + 1) = Nat.primeCounting x + if Nat.Prime (x+1) then 1 else 0 := by
  exact Nat.count_succ Nat.Prime (x+1)

-- The deficit u - f(u) can rise by at most one in a single step.
lemma cross {f : ℕ → ℕ} (hf : Monotone f) {r b : ℕ} (hr : 0 < r)
    (hb : f b + r ≤ b) :
    ∃ t, t ≤ b ∧ f t + r = t ∧ ∀ u, u < t → u < f u + r := by
  have hex : ∃ u, f u + r ≤ u := ⟨b,hb⟩
  let t := Nat.find hex
  have ht : f t + r ≤ t := Nat.find_spec hex
  have hlt : ∀ u, u < t → u < f u + r := fun u hu => Nat.lt_of_not_ge (Nat.find_min hex hu)
  have hpre := hlt (t-1) (by omega)
  have hm : f (t-1) ≤ f t := hf (by omega)
  exact ⟨t,Nat.find_min' hex hb,by omega,hlt⟩

lemma wheel (r : ℕ) (hr : 0 < r) :
    Nat.primeCounting (2*(3*r+4)+1) ≤ 2*r+4 := by
  have hw := Nat.primeCounting'_add_le (a:=6) (k:=11) (by decide) (by decide) (6*r-1)
  have he : Nat.primeCounting' 11 = 4 := by decide
  have ht : Nat.totient 6 = 2 := by decide
  rw [he, ht] at hw
  unfold Nat.primeCounting
  rw [show 2*(3*r+4)+1+1 = 11+(6*r-1) by omega]
  omega

lemma least_level (k r : ℕ) (hk : k ≤ 2) (hr : 0 < r) :
    ∃ t, t ≤ 3*r+4 ∧ Nat.primeCounting (k*t+1) + r = t ∧
        ∀ u, u < t → u < Nat.primeCounting (k*u+1) + r := by
  apply cross (f := fun t => Nat.primeCounting (k*t+1)) _ hr
  · have h := Nat.monotone_primeCounting
      (Nat.add_le_add_right (Nat.mul_le_mul_right (3*r+4) hk) 1)
    have := wheel r hr
    omega
  · intro a b hab
    exact Nat.monotone_primeCounting (Nat.add_le_add_right (Nat.mul_le_mul_left k hab) 1)

lemma rank_step {k t : ℕ} (hk : k = 1 ∨ k = 2) (ht : 0 < t) :
    Nat.primeCounting (k*(t+1)+1) = Nat.primeCounting (k*t+1) +
        if Nat.Prime (k*(t+1)+1) then 1 else 0 := by
  rw [step_rank]
  congr 1
  rcases hk with rfl|rfl
  · simp
  · have hn : ¬ Nat.Prime (2*t+1+1) := by
      intro hq
      have := hq.eq_two_or_odd
      omega
    rw [show 2*(t+1)=2*t+1+1 by omega, step_rank, if_neg hn, Nat.add_zero]

lemma at_level (k r t : ℕ) (hr : 0 < r) (hk : k = 1 ∨ k = 2)
    (h : Nat.primeCounting (k*t+1) + r = t)
    (hp : Nat.Prime (k*(t+1)+1)) :
    OMA.S_oeis_a248590.prime (t+1-r) = k*(t+1)+1 := by
  apply rank_ident hp
  rw [rank_step hk (by omega : 0 < t), if_pos hp]
  omega

lemma prime_rank {m : ℕ} (hm : 0 < m) :
    Nat.Prime (OMA.S_oeis_a248590.prime m) ∧ Nat.primeCounting (OMA.S_oeis_a248590.prime m) = m := by
  have hp : Nat.Prime (OMA.S_oeis_a248590.prime m) := Nat.prime_nth_prime _
  refine ⟨hp, ?_⟩
  change Nat.count Nat.Prime (OMA.S_oeis_a248590.prime m + 1) = m
  rw [Nat.count_succ_eq_succ_count_iff.mpr hp]
  unfold OMA.S_oeis_a248590.prime
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  omega

lemma after_miss {k r t : ℕ} (hk : k = 1 ∨ k = 2) (hr : 0 < r)
    (h : Nat.primeCounting (k*t+1) + r = t)
    (hmiss : ¬ Nat.Prime (k*(t+1)+1)) :
    ∀ u, t < u → Nat.primeCounting (k*u+1) + r < u := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    rw [rank_step hk (show 0 < t by omega), if_neg hmiss]
    omega
  | succ u hu ih =>
    rw [rank_step hk (show 0 < u by omega)]
    split <;> omega

-- For k = 1 or 2, the first crossing and the next endpoint decide
-- whether any witness exists at that quotient, even without a bound.
lemma test_iff {k r t : ℕ} (hk : k = 1 ∨ k = 2) (hr : 0 < r)
    (h : Nat.primeCounting (k*t+1) + r = t)
    (hmin : ∀ u, u < t → u < Nat.primeCounting (k*u+1) + r) :
    Nat.Prime (k*(t+1)+1) ↔ ∃ m, 0 < m ∧ OMA.S_oeis_a248590.prime m = k*(m+r)+1 := by
  constructor
  · intro hp
    refine ⟨t+1-r, by omega, ?_⟩
    rw [at_level k r t hr hk h hp, Nat.sub_add_cancel (by omega : r ≤ t+1)]
  · rintro ⟨m,hm,he⟩
    obtain ⟨hp,hπ⟩ := prime_rank hm
    let u := m+r-1
    have hu : 0 < u := by unfold u; omega
    rw [he, show m+r = u+1 by unfold u; omega] at hp hπ
    rw [rank_step hk hu, if_pos hp] at hπ
    by_contra hmiss
    rcases lt_trichotomy u t with hlt|heq|hgt
    · have := hmin u hlt
      unfold u at *
      omega
    · exact hmiss (heq ▸ hp)
    · have := after_miss hk hr h hmiss u hgt
      unfold u at *
      omega

lemma index_small {m n : ℕ} (hn : 5 ≤ n) (hm : m ≤ 2*n+5) :
    m < n*(n-1) := by
  have he : n*(n-1)+n = n*n := by
    nth_rw 3 [← Nat.mul_one n]
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  nlinarith

lemma positive_of_eq {n m k : ℕ} (he : OMA.S_oeis_a248590.prime m = k*(m+n)+1) :
    OMA.S_oeis_a248590.prime m ≡ 1 [MOD m+n] := by
  rw [he]
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ k*(m+n)+1), Nat.add_sub_cancel]
  exact dvd_mul_left _ _

lemma low_choice (r k : ℕ) (hr : 0 < r) (hk : k = 1 ∨ k = 2) :
    (∃ m, 0 < m ∧ m ≤ 2*r+5 ∧ OMA.S_oeis_a248590.prime m = k*(m+r)+1) ∨
      (∃ t, r ≤ t ∧ t ≤ 3*r+4 ∧ Nat.primeCounting (k*t+1) + r = t ∧
        ¬ Nat.Prime (k*(t+1)+1) ∧ ¬ Nat.Prime (k*t+1)) := by
  obtain ⟨t,ht,he,hmin⟩ := least_level k r (by omega) hr
  by_cases hw : ∃ m, 0 < m ∧ OMA.S_oeis_a248590.prime m = k*(m+r)+1
  · have hp := (test_iff hk hr he hmin).mpr hw
    left
    refine ⟨t+1-r, by omega, by omega, ?_⟩
    rw [at_level k r t hr hk he hp, Nat.sub_add_cancel (by omega : r ≤ t+1)]
  · right
    have hp := mt (test_iff hk hr he hmin).mp hw
    refine ⟨t, by omega, ht, he, hp, ?_⟩
    intro hq
    have h2 : 2 ≤ t := by
      have hgt := Nat.monotone_primeCounting hq.two_le
      have hπ : Nat.primeCounting 2 = 1 := by decide
      omega
    have hl := hmin (t-1) (by omega)
    have hs := rank_step hk (show 0 < t-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t), if_pos hq] at hs
    omega

-- Three or more prime factors would give x/p ≥ p^2.
lemma factors_of_rough {x j : ℕ} (hx : 2 ≤ x) (hj : 0 < j)
    (hr : (x / x.minFac)^j < x.minFac^(j+1)) (hc : ¬ Nat.Prime x) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ x = p*q ∧ q^j < p^(j+1) := by
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega : x ≠ 1)
  have he : p*q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hq : 2 ≤ q := by
    by_contra! hu
    interval_cases q
    · rw [Nat.mul_zero] at he
      omega
    · rw [Nat.mul_one] at he
      exact hc (he ▸ hp)
  have hd : q ∣ x := ⟨p, by rw [Nat.mul_comm, he]⟩
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq hd
  refine ⟨p,q,hp,?_,hpq,he.symm,hr⟩
  by_contra hnq
  have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le (dvd_trans (Nat.minFac_dvd q) hd)
  have hs : p^2 ≤ q := le_trans (Nat.pow_le_pow_left hmin 2) (Nat.minFac_sq_le_self (by omega : 0 < q) hnq)
  have hu : p^(j+1) ≤ q^j := calc
    p^(j+1) ≤ p^(2*j) := Nat.pow_le_pow_right hp.pos (by omega)
    _ = (p^2)^j := pow_mul _ _ _
    _ ≤ q^j := Nat.pow_le_pow_left hs _
  exact (not_lt_of_ge hu) hr

lemma bounded_endpoint {x t n : ℕ} (ht : t < n^2)
    (h : Nat.count Nat.Prime x + 1 + n = t) : x ≤ Nat.nth Nat.Prime (n^2) :=
  (Nat.le_nth_count Nat.infinite_setOfPred_prime x).trans
    (Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega : Nat.count Nat.Prime x ≤ n^2))

lemma endpoint_rank {x : ℕ} (hx : Nat.Prime x) :
    OMA.S_oeis_a248590.prime (Nat.count Nat.Prime x + 1) = x := by
  unfold OMA.S_oeis_a248590.prime
  rw [Nat.add_sub_cancel, Nat.nth_count hx]

lemma prime_of_sieve {S : Finset ℕ} (hs : ∀ x ∈ S, 2 ≤ x)
    (A B : ℕ → ℕ)
    (ha : ∀ i, A i = (S.filter fun x => (x / x.minFac)^i < x.minFac^(i+1)).card)
    (hb : ∀ i, B i = {x : ℕ | x ∈ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
          p ≤ q ∧ x = p*q ∧ q^i < p^(i+1)}.ncard)
    (hl : (∑ j ∈ Finset.Icc 3 10, A j) <
        ∑ j ∈ Finset.Icc 3 10, (A (j+1) + A (j*(j+2))))
    (hu : (∑ j ∈ Finset.Icc 3 10, (B (j+1) + B (j*(j+2)))) ≤
        ∑ j ∈ Finset.Icc 3 10, A j) :
    ∃ x ∈ S, Nat.Prime x := by
  by_contra! hn
  have hle : ∀ i : ℕ, 0 < i → A i ≤ B i := by
    intro i hi
    rw [ha, hb, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (S.finite_toSet.subset fun x hx => hx.1)
    intro x hx
    obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hx
    exact ⟨hm, factors_of_rough (hs x hm) hi hr (hn x hm)⟩
  apply not_lt_of_ge hu
  refine lt_of_lt_of_le hl (Finset.sum_le_sum ?_)
  intro j hj
  have hp : 0 < j := lt_of_lt_of_le (by decide : 0 < 3) (Finset.mem_Icc.mp hj).1
  exact Nat.add_le_add (hle _ (by omega)) (hle _ (by positivity))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma bound_three {n : ℕ} (hn : 6 ≤ n) :
    Nat.primeCounting (3*(n^2-1))+1+n ≤ n^2-1 := by
  by_cases hs : n < 11
  · interval_cases n <;> decide +kernel
  have hn2 : 11^2 ≤ n^2 := Nat.pow_le_pow_left (by omega) 2
  have hw := Nat.primeCounting'_add_le (a:=30) (k:=31) (by decide) (by decide)
    (3*(n^2-1)+1-31)
  have ht : Nat.totient 30 = 8 := by decide
  have he : Nat.primeCounting' 31 = 10 := by decide
  rw [ht, he, show 31+(3*(n^2-1)+1-31) = 3*(n^2-1)+1 by omega] at hw
  have h2 : 5*n+55 ≤ n^2 := by nlinarith
  unfold Nat.primeCounting
  omega

-- This guarantees a rank match. Primality is a separate question.
lemma third_candidate {n d : ℕ} (hn : 6 ≤ n) :
    ∃ t, n < t ∧ t < n^2 ∧ Nat.count Nat.Prime (3*t+1-d) + 1 + n = t := by
  have h : Nat.count Nat.Prime (3*(n^2-1)+1-d) + (1+n) ≤ n^2-1 := by
    have hb := bound_three hn
    change Nat.count Nat.Prime (3*(n^2-1)+1) + 1 + n ≤ n^2-1 at hb
    have := Nat.count_monotone Nat.Prime
      (Nat.sub_le (3*(n^2-1)+1) d)
    omega
  obtain ⟨t,ht,he,_⟩ := cross (f := fun t => Nat.count Nat.Prime (3*t+1-d))
    (fun a b h => Nat.count_monotone _ (by omega)) (by omega : 0 < 1+n) h
  exact ⟨t,by omega,by omega, by omega⟩

lemma p_small :
    OMA.S_oeis_a248590.prime 1 = 2 ∧ OMA.S_oeis_a248590.prime 3 = 5 ∧
    OMA.S_oeis_a248590.prime 4 = 7 ∧ OMA.S_oeis_a248590.prime 5 = 11 ∧
    OMA.S_oeis_a248590.prime 10 = 29 ∧ OMA.S_oeis_a248590.prime 19 = 67 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply rank_ident <;> decide

lemma small_plus (n : ℕ) (hn : 0 < n) (hs : n < 6) :
    ∃ m, 0 < m ∧ (3 < n → m < n*(n-1)) ∧ OMA.S_oeis_a248590.prime m ≡ 1 [MOD m+n] := by
  obtain ⟨_,h3,h4,h5,h10,h19⟩ := p_small
  interval_cases n
  · exact ⟨3, by decide, by decide, by rw [h3]; decide⟩
  · exact ⟨4, by decide, by decide, by rw [h4]; decide⟩
  · exact ⟨19, by decide, by decide, by rw [h19]; decide⟩
  · exact ⟨10, by decide, by decide, by rw [h10]; decide⟩
  · exact ⟨5, by decide, by decide, by rw [h5]; decide⟩

lemma small_minus (n : ℕ) (hn : 0 < n) (hs : n < 6) :
    ∃ m, 0 < m ∧ (1 < n → m < n*(n-1)) ∧ m+n ∣ OMA.S_oeis_a248590.prime m+1 := by
  obtain ⟨h1,h3,h4,h5,h10,_⟩ := p_small
  interval_cases n
  · exact ⟨5, by decide, by decide, by rw [h5]; decide⟩
  · exact ⟨1, by decide, by decide, by rw [h1]⟩
  · exact ⟨3, by decide, by decide, by rw [h3]⟩
  · exact ⟨4, by decide, by decide, by rw [h4]⟩
  · exact ⟨10, by decide, by decide, by rw [h10]; decide⟩

lemma sift (hl : H1) (hu : H2) (n d : ℕ) (hn : 6 ≤ n) (hd : d = 0 ∨ d = 2)
    (miss : ∀ k : ℕ, k = 1 ∨ k = 2 →
      let r := n - d/k
      ∃ t, r ≤ t ∧ t ≤ 3*r+4 ∧ Nat.primeCounting (k*t+1) + r = t ∧
        ¬ Nat.Prime (k*(t+1)+1) ∧ ¬ Nat.Prime (k*t+1)) :
    ∃ m k : ℕ, 0 < m ∧ m < n*(n-1) ∧ OMA.S_oeis_a248590.prime m + d = k*(m+n)+1 := by
  classical
  let W := fun x : ℕ => ∃ k t : ℕ, 3 ≤ k ∧ n < t ∧ t < n^2 ∧
    x = k*t+1-d ∧ Nat.count Nat.Prime x + 1 + n = t
  let S := (Finset.range (Nat.nth Nat.Prime (n^2)+1)).filter W
  have hs : ∀ x, x ∈ S ↔ W x := by
    intro x
    unfold S
    rw [Finset.mem_filter]
    refine and_iff_right_of_imp ?_
    rintro ⟨k,t,_,_,ht,_,hc⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded_endpoint ht hc))
  have hne : S.Nonempty := by
    obtain ⟨t,ht,ht',he⟩ := third_candidate (d:=d) hn
    exact ⟨3*t+1-d, (hs _).mpr ⟨3,t,by decide,ht,ht',rfl,he⟩⟩
  have hbig : ∀ x ∈ S, 2 ≤ x := by
    intro x hx
    obtain ⟨k,t,hk,ht,_,he,_⟩ := (hs x).mp hx
    have := Nat.mul_le_mul_right t hk
    omega
  let A := fun i : ℕ => (S.filter fun x => (x / x.minFac)^i < x.minFac^(i+1)).card
  let B := fun i : ℕ => {x : ℕ | x ∈ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        p ≤ q ∧ x = p*q ∧ q^i < p^(i+1)}.ncard
  obtain ⟨x,hx,hp⟩ := prime_of_sieve hbig A B (fun _ => rfl) (fun _ => rfl)
    (hl n d hn hd miss S hne hs) (hu n d hn hd miss S hne hs)
  obtain ⟨k,t,hk,ht,ht',he,hc⟩ := (hs x).mp hx
  have hh : n*(n-1)+n = n^2 := by
    rw [sq]
    nth_rw 3 [← Nat.mul_one n]
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  refine ⟨Nat.count Nat.Prime x + 1, k, by omega, by omega, ?_⟩
  rw [endpoint_rank hp, hc]
  have := Nat.mul_le_mul_right t hk
  omega

lemma bounded_both (hl : H1) (hu : H2) (n d : ℕ) (hn : 6 ≤ n) (hd : d = 0 ∨ d = 2) :
    ∃ m k : ℕ, 0 < m ∧ m < n*(n-1) ∧ OMA.S_oeis_a248590.prime m + d = k*(m+n)+1 := by
  by_contra hnone
  apply hnone
  apply sift hl hu n d hn hd
  intro k hk
  let r := n - d/k
  have hr : 0 < r := by
    have := Nat.div_le_self d k
    unfold r
    omega
  rcases low_choice r k hr hk with ⟨m,hm,hb,he⟩ | hmiss
  · exfalso
    apply hnone
    have hrn : r ≤ n := Nat.sub_le _ _
    refine ⟨m,k,hm,index_small (by omega) (by omega),?_⟩
    rw [he]
    unfold r
    rcases hk with rfl|rfl <;> rcases hd with rfl|rfl <;> omega
  · exact hmiss

lemma plus_all (hl : H1) (hu : H2) (n : ℕ) (hn : 0 < n) :
    ∃ m, 0 < m ∧ (3 < n → m < n*(n-1)) ∧ OMA.S_oeis_a248590.prime m ≡ 1 [MOD m+n] := by
  by_cases hs : n < 6
  · exact small_plus n hn hs
  obtain ⟨m,k,hm,hb,he⟩ := bounded_both hl hu n 0 (by omega) (Or.inl rfl)
  exact ⟨m,hm,fun _ => hb,positive_of_eq he⟩

lemma minus_all (hl : H1) (hu : H2) (n : ℕ) (hn : 0 < n) :
    ∃ m, 0 < m ∧ (1 < n → m < n*(n-1)) ∧ m+n ∣ OMA.S_oeis_a248590.prime m+1 := by
  by_cases hs : n < 6
  · exact small_minus n hn hs
  obtain ⟨m,k,hm,hb,he⟩ := bounded_both hl hu n 2 (by omega) (Or.inr rfl)
  exact ⟨m,hm,fun _ => hb,k,by rw [Nat.mul_comm]; omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248590.main := by
  intro hl hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m,hm,_,he⟩ := plus_all hl hu n hn
    exact ⟨m,hm,he⟩
  · intro n hn
    obtain ⟨m,hm,hb,he⟩ := plus_all hl hu n (by omega)
    exact ⟨m,hm,hb hn,he⟩
  · intro n hn
    obtain ⟨m,hm,_,he⟩ := minus_all hl hu n hn
    exact ⟨m,hm,he⟩
  · intro n hn
    obtain ⟨m,hm,hb,he⟩ := minus_all hl hu n (by omega)
    exact ⟨m,hm,hb hn,he⟩

end OMA.R_oeis_a248590_R1
