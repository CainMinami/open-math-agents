import OMAStatements.S_oeis_a298077

-- Reduction oeis-a298077.R1 of A298077: Oblong numbers that are the sum of 2 successive primes.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a298077_R1

open OMA.S_oeis_a298077
open Finset

/- Work in N ≤ n < 2N with N = 2^k and 1 ≤ d ≤ floor(sqrt k).
   Write T = n(n+1)/2. As in the midpoint observation by @perturbedmuffin
   on A298077, the endpoints are T-d and T+d. We let d vary with the block.

   Sieve both endpoints up to z = 2^ceil(4k/5). The product of local
   survival rates gives a prediction E for the number of surviving pairs.
   We prove exactly that the actual count is E minus the weighted sum of
   errors in the numbers removed at each first divisor. Each composite
   endpoint costs a factorization with both factors above z. Each prime
   pair that fails adjacency costs at least one triple. The remaining
   pairs give distinct oblong sums.

   In units of N floor(sqrt k) / k^2 we ask for E > 13/5 on arbitrarily
   large blocks and eventual upper bounds 1/5, 11/5, 1/5 on the three
   losses. The first loss is signed. No independence is assumed in the
   finite counting identities. -/

-- The local density uses triangular residues modulo p, of period dividing 2p.
def H1 : Prop :=
  ∀ A : ℕ, ∃ k > A,
    let N : ℕ := 2^k
    let z : ℕ := 2^((4*k+4)/5)
    let L := fun d p : ℕ =>
      if p.Prime then
        (((range (2*p)).filter fun j => (j*(j+1)/2)^2 % p = d^2 % p).card : ℚ) / (2*p)
      else 0
    13 * (N : ℚ) * k.sqrt <
      5 * (k : ℚ)^2 * ((N : ℚ) * ∑ d ∈ Ioc 0 k.sqrt, ∏ p ∈ Ioc 0 z, (1 - L d p))

-- Signed errors for first divisors, discounted by the remaining local factors.
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let N : ℕ := 2^k
    let z : ℕ := 2^((4*k+4)/5)
    let I := Ico N (2*N)
    let L := fun d p : ℕ =>
      if p.Prime then
        (((range (2*p)).filter fun j => (j*(j+1)/2)^2 % p = d^2 % p).card : ℚ) / (2*p)
      else 0
    let f := fun d n : ℕ => min (n*(n+1)/2-d).minFac (n*(n+1)/2+d).minFac
    5 * (k : ℚ)^2 * (∑ d ∈ Ioc 0 k.sqrt, ∑ p ∈ Ioc 0 z,
      (((I.filter fun n => f d n = p).card : ℚ) - L d p * (I.filter fun n => p ≤ f d n).card) *
        ∏ q ∈ Ioc p z, (1 - L d q)) ≤ (N : ℚ) * k.sqrt

-- Count a factorization only with the smaller factor r first, on either side.
def H3 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let N : ℕ := 2^k
    let z : ℕ := 2^((4*k+4)/5)
    let a := fun x : ℕ × ℕ => x.2*(x.2+1)/2 - x.1
    let b := fun x : ℕ × ℕ => x.2*(x.2+1)/2 + x.1
    5 * k^2 * (∑ r ∈ Ioc z (2*N), ∑ x ∈ Ioc 0 k.sqrt ×ˢ Ico N (2*N),
      ((if z < r.minFac ∧ r ∣ a x ∧ r*r ≤ a x ∧ z < (a x/r).minFac ∧ z < (b x).minFac
          then 1 else 0) +
       (if z < r.minFac ∧ r ∣ b x ∧ r*r ≤ b x ∧ z < (b x/r).minFac ∧ z < (a x).minFac
          then 1 else 0))) ≤ 11 * N * k.sqrt

-- Upper bound on triples with the third prime strictly between the endpoints.
def H4 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let N : ℕ := 2^k
    let a := fun x : ℕ × ℕ => x.2*(x.2+1)/2 - x.1
    let b := fun x : ℕ × ℕ => x.2*(x.2+1)/2 + x.1
    5 * k^2 * (∑ x ∈ Ioc 0 k.sqrt ×ˢ Ico N (2*N),
      if (a x).Prime ∧ (b x).Prime then ((Ioo (a x) (b x)).filter Nat.Prime).card else 0) ≤
      N * k.sqrt

-- Use the least factor to give a witness in the factor-indexed sum.
lemma large_divisor (z u x : ℕ) (hx : 2 ≤ x) (hu : x ≤ u*u)
    (hz : z < x.minFac) (hc : ¬ x.Prime) :
    ∃ r ∈ Ioc z u, z < r.minFac ∧ r ∣ x ∧ r*r ≤ x ∧ z < (x/r).minFac := by
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hc
  rw [sq] at hs
  have hd := Nat.minFac_dvd x
  refine ⟨x.minFac, mem_Ioc.mpr ⟨hz, ?_⟩, by rwa [hp.minFac_eq], hd, hs, ?_⟩
  · nlinarith
  · have hq := (Nat.le_div_iff_mul_le hp.pos).mpr hs
    have hq2 : 2 ≤ x / x.minFac := hp.two_le.trans hq
    have hr := Nat.minFac_prime (show x / x.minFac ≠ 1 by omega)
    have hdq : x / x.minFac ∣ x := ⟨x.minFac, (Nat.div_mul_cancel hd).symm⟩
    exact hz.trans_le (Nat.minFac_le_of_dvd hr.two_le ((Nat.minFac_dvd _).trans hdq))

lemma same_midpoint {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime)
    (hab : IsNextPrime a b) (hcd : IsNextPrime c d) (he : a+b = c+d) : a = c := by
  have hl := hab.2.1
  have hr := hcd.2.1
  rcases lt_trichotomy a c with h | h | h
  · exact (hab.2.2 c h (by omega) hc).elim
  · exact h
  · exact (hcd.2.2 a h (by omega) ha).elim

lemma switched_loss (z u a b : ℕ) (ha : 2 ≤ a) (hb : a < b) (hu : b ≤ u*u)
    (hs : z < a.minFac ∧ z < b.minFac) (hbad : ¬ (a.Prime ∧ b.Prime)) :
    1 ≤ ∑ r ∈ Ioc z u,
      ((if z < r.minFac ∧ r ∣ a ∧ r*r ≤ a ∧ z < (a/r).minFac ∧ z < b.minFac
          then 1 else 0) +
       (if z < r.minFac ∧ r ∣ b ∧ r*r ≤ b ∧ z < (b/r).minFac ∧ z < a.minFac
          then 1 else 0)) := by
  by_cases hp : a.Prime
  · obtain ⟨r, hr, h1, h2, h3, h4⟩ :=
      large_divisor z u b (by omega) hu hs.2 (fun hq => hbad ⟨hp,hq⟩)
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hr)
    rw [if_pos (show z < r.minFac ∧ r ∣ b ∧ r*r ≤ b ∧ z < (b/r).minFac ∧ z < a.minFac
      from ⟨h1,h2,h3,h4,hs.1⟩)]
    omega
  · obtain ⟨r, hr, h1, h2, h3, h4⟩ :=
      large_divisor z u a ha (by omega) hs.1 hp
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hr)
    rw [if_pos (show z < r.minFac ∧ r ∣ a ∧ r*r ≤ a ∧ z < (a/r).minFac ∧ z < b.minFac
      from ⟨h1,h2,h3,h4,hs.2⟩)]
    omega

open scoped Classical in
lemma pointwise_sieve (z u a b : ℕ) (ha : 2 ≤ a) (hb : a < b) (hu : b ≤ u*u) :
    (if z < a.minFac ∧ z < b.minFac then 1 else 0) ≤
    (∑ r ∈ Ioc z u,
      ((if z < r.minFac ∧ r ∣ a ∧ r*r ≤ a ∧ z < (a/r).minFac ∧ z < b.minFac
          then 1 else 0) +
       (if z < r.minFac ∧ r ∣ b ∧ r*r ≤ b ∧ z < (b/r).minFac ∧ z < a.minFac
          then 1 else 0))) +
    (if a.Prime ∧ b.Prime then ((Ioo a b).filter Nat.Prime).card else 0) +
    (if a.Prime ∧ IsNextPrime a b then 1 else 0) := by
  split
  next hs =>
    by_cases h : a.Prime ∧ b.Prime
    · rw [if_pos h]
      by_cases h' : a.Prime ∧ IsNextPrime a b
      · rw [if_pos h']
        omega
      · have hpos : 0 < ((Ioo a b).filter Nat.Prime).card := by
          by_contra hn
          apply h'
          refine ⟨h.1, h.2, hb, ?_⟩
          intro c h1 h2 hc
          exact hn (card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_Ioo.mpr ⟨h1,h2⟩, hc⟩⟩)
        omega
    · exact (switched_loss z u a b ha hb hu hs h).trans (by omega)
  next => exact Nat.zero_le _

open scoped Classical in
lemma count_sifted (S : Finset (ℕ × ℕ)) (a b : ℕ × ℕ → ℕ) (z u : ℕ)
    (h : ∀ x ∈ S, 2 ≤ a x ∧ a x < b x ∧ b x ≤ u*u) :
    (∑ x ∈ S, if z < (a x).minFac ∧ z < (b x).minFac then 1 else 0) ≤
    (∑ r ∈ Ioc z u, ∑ x ∈ S,
      ((if z < r.minFac ∧ r ∣ a x ∧ r*r ≤ a x ∧ z < (a x/r).minFac ∧ z < (b x).minFac
          then 1 else 0) +
       (if z < r.minFac ∧ r ∣ b x ∧ r*r ≤ b x ∧ z < (b x/r).minFac ∧ z < (a x).minFac
          then 1 else 0))) +
    (∑ x ∈ S, if (a x).Prime ∧ (b x).Prime then ((Ioo (a x) (b x)).filter Nat.Prime).card else 0) +
    (S.filter fun x => (a x).Prime ∧ IsNextPrime (a x) (b x)).card := by
  rw [sum_comm (s := Ioc z u) (t := S), card_filter (fun x => (a x).Prime ∧ IsNextPrime (a x) (b x)) S, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  obtain ⟨h1,h2,h3⟩ := h x hx
  exact pointwise_sieve z u _ _ h1 h2 h3

lemma add_last (a z : ℕ) (ha : a ≤ z) :
    Ioc a (z+1) = insert (z+1) (Ioc a z) := by
  ext p
  simp only [mem_Ioc, mem_insert]
  omega

lemma next_bucket (I : Finset ℕ) (f : ℕ → ℕ) (z : ℕ) :
    ((I.filter fun n => z < f n).card : ℚ) =
      ((I.filter fun n => f n = z+1).card : ℚ) +
      ((I.filter fun n => z+1 < f n).card : ℚ) := by
  have h : (I.filter fun n => z < f n).card =
      (I.filter fun n => f n = z+1).card + (I.filter fun n => z+1 < f n).card := by
    simp only [card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    split_ifs <;> omega
  exact_mod_cast h

-- At stage p the eligible indices have f ≥ p. Exactly those with f = p
-- drop out. The error at p is propagated through every later factor.
lemma sieve_balance (I : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ n ∈ I, 0 < f n)
    (L : ℕ → ℚ) (z : ℕ) :
    (I.card : ℚ) * (∏ p ∈ Ioc 0 z, (1 - L p)) =
    (∑ p ∈ Ioc 0 z,
      (((I.filter fun n => f n = p).card : ℚ) - L p * (I.filter fun n => p ≤ f n).card) *
        ∏ q ∈ Ioc p z, (1 - L q)) +
    ((I.filter fun n => z < f n).card : ℚ) := by
  induction z with
  | zero =>
    have h : (I.filter fun n => 0 < f n) = I := filter_true_of_mem hf
    simp [h]
  | succ z ih =>
    have hn (a : ℕ) : z+1 ∉ Ioc a z := by simp
    rw [add_last 0 z (Nat.zero_le _), prod_insert (hn 0), sum_insert (hn 0)]
    rw [Ioc_self, prod_empty, mul_one]
    have htail :
        (∑ p ∈ Ioc 0 z,
          (((I.filter fun n => f n = p).card : ℚ) - L p * (I.filter fun n => p ≤ f n).card) *
            ∏ q ∈ Ioc p (z+1), (1 - L q)) =
          (1-L (z+1)) * (∑ p ∈ Ioc 0 z,
          (((I.filter fun n => f n = p).card : ℚ) - L p * (I.filter fun n => p ≤ f n).card) *
            ∏ q ∈ Ioc p z, (1 - L q)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [add_last p z (mem_Ioc.mp hp).2, prod_insert (hn p)]
      ring
    rw [htail, mul_left_comm (I.card : ℚ), ih]
    change _ = ((_ - L _ * ((I.filter fun n => z < f n).card : ℚ)) + _) + _
    linarith only [next_bucket I f z]

lemma balance_sum (I D : Finset ℕ) (a b : ℕ × ℕ → ℕ)
    (L : ℕ → ℕ → ℚ) (z : ℕ) :
    let f := fun d n => min (a (d,n)).minFac (b (d,n)).minFac
    (I.card : ℚ) * (∑ d ∈ D, ∏ p ∈ Ioc 0 z, (1 - L d p)) =
    (∑ d ∈ D, ∑ p ∈ Ioc 0 z,
      (((I.filter fun n => f d n = p).card : ℚ) - L d p * (I.filter fun n => p ≤ f d n).card) *
        ∏ q ∈ Ioc p z, (1 - L d q)) +
    ((∑ x ∈ D ×ˢ I, if z < (a x).minFac ∧ z < (b x).minFac then 1 else 0 : ℕ) : ℚ) := by
  intro f
  rw [sum_product, mul_sum]
  have h (d : ℕ) :
      (I.filter fun n => z < f d n).card =
      ∑ n ∈ I, if z < (a (d,n)).minFac ∧ z < (b (d,n)).minFac then 1 else 0 := by
    simp only [card_filter, f, lt_min_iff]
  push_cast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  have hh := sieve_balance I (f d) (fun n _ => lt_min (Nat.minFac_pos _) (Nat.minFac_pos _))
    (L d) z
  rw [h] at hh
  push_cast at hh
  exact hh

lemma bounds_block (k : ℕ) (hk : 4 ≤ k) (x : ℕ × ℕ)
    (hx : x ∈ Ioc 0 k.sqrt ×ˢ Ico (2^k) (2*2^k)) :
    let t := x.2*(x.2+1)/2
    2 ≤ t-x.1 ∧ t-x.1 < t+x.1 ∧ t+x.1 ≤ 2*2^k * (2*2^k) := by
  obtain ⟨hd, hn⟩ := mem_product.mp hx
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
  obtain ⟨h3,h4⟩ := mem_Ico.mp hn
  have hs := Nat.sqrt_le_self k
  have he : k < 2^k := Nat.lt_two_pow_self
  have ht : 2*x.2 ≤ x.2*(x.2+1) := by nlinarith [show 1 ≤ x.2 by omega]
  have hu : x.2*(x.2+1) ≤ 2*2^k * (2*2^k) :=
    Nat.mul_le_mul h4.le h4
  have hl : 4*x.2 ≤ x.2*(x.2+1) := by nlinarith [show 4 ≤ x.2 by omega]
  dsimp
  omega

lemma twice_tri (n : ℕ) : 2 * (n * (n+1) / 2) = n * (n+1) := by
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

lemma midpoint_iff (n : ℕ) (hn : 1 ≤ n) :
    n * (n+1) ∈ a298077Set ↔
      ∃ d : ℕ, 0 < d ∧ (n*(n+1)/2 - d).Prime ∧
        IsNextPrime (n*(n+1)/2 - d) (n*(n+1)/2 + d) := by
  have h := twice_tri n
  constructor
  · rintro ⟨_, p, q, hp, hq, hsum⟩
    have hlt := hq.2.1
    refine ⟨q - n*(n+1)/2, by omega, ?_, ?_⟩
    · rwa [show n*(n+1)/2 - (q - n*(n+1)/2) = p by omega]
    · rwa [show n*(n+1)/2 - (q - n*(n+1)/2) = p by omega,
        show n*(n+1)/2 + (q - n*(n+1)/2) = q by omega]
  · rintro ⟨d, _, hp, hq⟩
    have := hp.two_le
    exact ⟨⟨n, hn, rfl⟩, _, _, hp, hq, by omega⟩

-- A fixed sum determines at most one pair of consecutive primes.
open scoped Classical in
lemma distinct_sums (D I : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (hI : ∀ n ∈ I, 1 ≤ n) :
    let a := fun x : ℕ × ℕ => x.2*(x.2+1)/2 - x.1
    let b := fun x : ℕ × ℕ => x.2*(x.2+1)/2 + x.1
    ((D ×ˢ I).filter fun x => (a x).Prime ∧ IsNextPrime (a x) (b x)).card ≤
      ((I.image fun n => n*(n+1)).filter fun m => m ∈ a298077Set).card := by
  intro a b
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => x.2 * (x.2+1))
  · intro x hx
    obtain ⟨hm,hp,hq⟩ := mem_filter.mp hx
    obtain ⟨hd,hn⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x.2, hn, rfl⟩,
      (midpoint_iff x.2 (hI _ hn)).mpr ⟨x.1, hD _ hd, hp, hq⟩⟩
  · intro x hx y hy he
    obtain ⟨_,hpx,hqx⟩ := mem_filter.mp hx
    obtain ⟨_,hpy,hqy⟩ := mem_filter.mp hy
    change x.2 * (x.2+1) = y.2 * (y.2+1) at he
    have hxy : x.2 = y.2 := by
      rcases lt_trichotomy x.2 y.2 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    have hu := hpx.two_le
    have hv := hpy.two_le
    have hs : a x + b x = a y + b y := by
      dsimp [a,b] at hu hv ⊢
      rw [hxy] at hu ⊢
      omega
    have hl := same_midpoint hpx hpy hqx hqy hs
    have hr : b x = b y := by omega
    dsimp [b] at hr
    rw [hxy] at hr
    exact Prod.ext (by omega) hxy

lemma positive_block (k N R w B C G : ℕ) (E D : ℚ)
    (he : 13 * (N : ℚ) * R < 5 * (k : ℚ)^2 * E)
    (hd : 5 * (k : ℚ)^2 * D ≤ (N : ℚ) * R)
    (hb : 5 * k^2 * B ≤ 11 * N * R) (hc : 5 * k^2 * C ≤ N * R)
    (heq : E = D + (w : ℚ)) (hs : w ≤ B + C + G) : 0 < G := by
  by_contra! hn
  have hw : (w : ℚ) ≤ (B : ℚ) + C := by exact_mod_cast (show w ≤ B+C by omega)
  have hb' : 5 * (k : ℚ)^2 * B ≤ 11 * (N : ℚ) * R := by exact_mod_cast hb
  have hc' : 5 * (k : ℚ)^2 * C ≤ (N : ℚ) * R := by exact_mod_cast hc
  have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ 5 * (k : ℚ)^2 by positivity)
  rw [heq] at he
  linarith only [he, hd, hb', hc', hw']

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a298077.main := by
  classical
  rintro h₁ ⟨K₂,h₂⟩ ⟨K₃,h₃⟩ ⟨K₄,h₄⟩
  apply Set.infinite_of_forall_exists_gt
  intro A
  obtain ⟨k,hk,he⟩ := h₁ (A + K₂ + K₃ + K₄ + 4)
  have hd := h₂ k (by omega)
  have hb := h₃ k (by omega)
  have hc := h₄ k (by omega)
  let N : ℕ := 2^k
  let z : ℕ := 2^((4*k+4)/5)
  let I := Ico N (2*N)
  let D := Ioc 0 k.sqrt
  let L := fun d p : ℕ =>
    if p.Prime then
      (((range (2*p)).filter fun j => (j*(j+1)/2)^2 % p = d^2 % p).card : ℚ) / (2*p)
    else 0
  let a := fun x : ℕ × ℕ => x.2*(x.2+1)/2 - x.1
  let b := fun x : ℕ × ℕ => x.2*(x.2+1)/2 + x.1
  have hI : I.card = N := by unfold I; rw [Nat.card_Ico]; omega
  have hNk : k < N := Nat.lt_two_pow_self
  have heq := balance_sum I D a b L z
  dsimp only at heq
  rw [hI] at heq
  have hs := count_sifted (D ×ˢ I) a b z (2*N) (bounds_block k (by omega))
  have hu := distinct_sums D I (fun _ h => (mem_Ioc.mp h).1)
    (fun n h => by have hn := (mem_Ico.mp h).1; omega)
  have hpos := positive_block k N k.sqrt _ _ _ _ _ _ he hd hb hc heq
    (hs.trans (Nat.add_le_add_left hu _))
  obtain ⟨m, hm⟩ := card_pos.mp hpos
  obtain ⟨hi, ht⟩ := mem_filter.mp hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
  have hnn := (mem_Ico.mp hn).1
  exact ⟨_, ht, by nlinarith⟩

end OMA.R_oeis_a298077_R1
