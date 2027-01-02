import FormalConjectures.ErdosProblems.«418»
import Mathlib

-- Reduction Erdos418.erdos_418.variants.odd_noncototient.R2 of Erdős Problem 418 — odd noncototient
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R2

/-!
For an even N, sieve x and N - x at the cube root of N. A prime p in
this sieve removes one residue class if p divides N and two otherwise.
V is N times the product of the fractions left by the individual primes.
We use V only as a common comparison quantity. Neither estimate is
assumed to follow from independence.

Let S count the ordered pairs left off the diagonal, B those with
composite first coordinate, and C those with both coordinates composite.
If no two distinct primes sum to N, reflection and inclusion-exclusion
give S + C ≤ 2 B. The extra C matters because the two bad sets overlap.
Every composite survivor is a product p*q of primes above the cutoff.
Thus B is at most the sum T in H2, counting p ≤ q only once. The two
open estimates give 2 T < V ≤ S + C.

Below 8192 we check the distinct prime pairs directly for even N ≥ 8.
For N = k + 1, the resulting prime pair yields the witness x*y by the
totient identity also used in the upstream conditional variant.
-/

open Finset

/-- A lower sieve estimate. Count ordered off-diagonal pairs of numbers
free of primes up to the cube root of N, with a second count for pairs
in which both components have proper least prime factors. -/
def H1 : Prop :=
  ∀ N : ℕ, 8192 ≤ N → Even N →
    let S := ((range N).filter fun x => 1 < x ∧ 1 < N - x ∧ x ≠ N - x ∧
      N < x.minFac ^ 3 ∧ N < (N - x).minFac ^ 3)
    let C := S.filter fun x => x.minFac < x ∧ (N - x).minFac < N - x
    let V := (N : ℚ) * ∏ p ∈ (range N).filter (fun p => p.Prime ∧ p ^ 3 ≤ N),
      (1 - (if p ∣ N then (1 : ℚ) else 2) / p)
    V ≤ ((S.card + C.card : ℕ) : ℚ)

/-- An upper sieve estimate. For p ≤ q prime above the cube root of N,
count how often the complementary number N - p*q survives the sieve.
The upper bound even allows the diagonal N = 2*p*q. -/
def H2 : Prop :=
  ∀ N : ℕ, 8192 ≤ N → Even N →
    let P := ((range N).filter fun p => p.Prime ∧ N < p ^ 3 ∧ p * p ≤ N)
    let Q := fun p : ℕ => (Icc p (N / p)).filter fun q => q.Prime ∧
        1 < N - p * q ∧ N < (N - p * q).minFac ^ 3
    let V := (N : ℚ) * ∏ p ∈ (range N).filter (fun p => p.Prime ∧ p ^ 3 ≤ N),
      (1 - (if p ∣ N then (1 : ℚ) else 2) / p)
    2 * ((∑ p ∈ P, (Q p).card : ℕ) : ℚ) < V

-- A nonprime surviving the sieve must have exactly two prime factors.
lemma rough_semiprime {N x : ℕ} (hx : 1 < x) (hxN : x ≤ N)
    (hr : N < x.minFac ^ 3) (hc : ¬x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ^ 3 ∧ p ≤ q ∧ x = p * q := by
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 := hp.two_le
  obtain ⟨q,hq⟩ := Nat.minFac_dvd x
  change x = p * q at hq
  have hq2 : 1 < q := by
    by_contra! h
    interval_cases q
    · simp at hq
      omega
    · simp at hq
      exact hc (by rw [hq]; exact hp)
  have hsmall : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
      (dvd_trans (Nat.minFac_dvd q) (show q ∣ x by rw [hq]; exact dvd_mul_left _ _))
  refine ⟨p, q, hp, ?_, hr, hsmall.trans (Nat.minFac_le (show 0 < q by omega)), hq⟩
  by_contra hn
  have hs : p ^ 2 ≤ q :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hn)
  have hl : p ^ 3 ≤ x := by
    rw [hq, pow_succ']
    exact Nat.mul_le_mul_left p hs
  exact (not_le.mpr hr) (hl.trans hxN)

-- Assign each bad first coordinate to its ordered factor pair.
lemma first_side (N : ℕ) :
    let S := ((range N).filter fun x => 1 < x ∧ 1 < N - x ∧ x ≠ N - x ∧
      N < x.minFac ^ 3 ∧ N < (N - x).minFac ^ 3)
    let P := ((range N).filter fun p => p.Prime ∧ N < p ^ 3 ∧ p * p ≤ N)
    let Q := fun p : ℕ => (Icc p (N / p)).filter fun q => q.Prime ∧
        1 < N - p * q ∧ N < (N - p * q).minFac ^ 3
    (S.filter fun x => ¬x.Prime).card ≤ ∑ p ∈ P, (Q p).card := by
  intro S P Q
  let blocks := fun p : ℕ => (Q p).image (fun q => p * q)
  have sub : (S.filter fun x => ¬x.Prime) ⊆ P.biUnion blocks := by
    intro x hx
    obtain ⟨hs,hc⟩ := mem_filter.mp hx
    obtain ⟨hxn,hx1,hy1,_,hr,hy⟩ := mem_filter.mp hs
    have hlt := mem_range.mp hxn
    obtain ⟨p,q,hp,hq,hz,hord,he⟩ := rough_semiprime hx1 hlt.le hr hc
    have hp2 := hp.two_le
    have hpq : p * q < N := by omega
    have hpp := (Nat.mul_le_mul_left p hord).trans hpq.le
    have hpl : p < N := by nlinarith
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr hpl, hp, hz, hpp⟩, ?_⟩
    refine mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hord, ?_⟩, hq, ?_, ?_⟩, he.symm⟩
    · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hpq.le)
    · rwa [← he]
    · rwa [← he]
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun p _ => card_image_le))

lemma reflect_pairs (N : ℕ) :
    let S := ((range N).filter fun x => 1 < x ∧ 1 < N - x ∧ x ≠ N - x ∧
      N < x.minFac ^ 3 ∧ N < (N - x).minFac ^ 3)
    let C := S.filter fun x => x.minFac < x ∧ (N - x).minFac < N - x
    2 * (S.filter fun x => ¬x.Prime).card < S.card + C.card →
      ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x ≠ y ∧ x + y = N := by
  intro S C h
  let B := S.filter fun x => ¬x.Prime
  by_contra hn
  have sub : S ⊆ B ∪ B.image (fun y => N - y) := by
    intro x hx
    obtain ⟨hlt,hx1,hy1,hne,hx3,hy3⟩ := mem_filter.mp hx
    have hxn := mem_range.mp hlt
    by_cases hp : x.Prime
    · have he : N - (N - x) = x := by omega
      have hc : ¬(N-x).Prime := fun hq => hn ⟨x,N-x,hp,hq,hne, by omega⟩
      have hy : N - x ∈ S := by
        apply mem_filter.mpr
        rw [he]
        exact ⟨mem_range.mpr (by omega),hy1,hx1,hne.symm,hy3,hx3⟩
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨N-x, mem_filter.mpr ⟨hy,hc⟩, he⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,hp⟩))
  have subC : C ⊆ B ∩ B.image (fun y => N - y) := by
    intro x hx
    obtain ⟨hs,hcx,hcy⟩ := mem_filter.mp hx
    obtain ⟨hlt,hx1,hy1,hne,hx3,hy3⟩ := mem_filter.mp hs
    have hxn := mem_range.mp hlt
    have he : N - (N - x) = x := by omega
    have hy : N - x ∈ S := by
      apply mem_filter.mpr
      rw [he]
      exact ⟨mem_range.mpr (by omega),hy1,hx1,hne.symm,hy3,hx3⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hs,fun hp => hcx.ne hp.minFac_eq⟩,
      mem_image.mpr ⟨N-x, mem_filter.mpr ⟨hy,fun hp => hcy.ne hp.minFac_eq⟩, he⟩⟩
  have hb := Nat.add_le_add (card_le_card sub) (card_le_card subC)
  rw [card_union_add_card_inter] at hb
  apply h.not_ge
  rw [two_mul]
  exact hb.trans (Nat.add_le_add_left card_image_le _)

lemma pair_value {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hne : x ≠ y) :
    x * y - (x * y).totient = x + y - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hx hy).mpr hne),
      Nat.totient_prime hx, Nat.totient_prime hy]
  have hx' := Nat.sub_add_cancel (show 1 ≤ x from hx.pos)
  have hy' := Nat.sub_add_cancel (show 1 ≤ y from hy.pos)
  have he : (x - 1) * (y - 1) + (x + y - 1) = x * y := by
    have h : x + y - 1 + 1 = x + y := Nat.sub_add_cancel (by omega)
    nlinarith
  omega

lemma sifted_pair (h1 : H1) (h2 : H2) (N : ℕ) (hl : 8192 ≤ N) (he : Even N) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x ≠ y ∧ x + y = N := by
  let S := ((range N).filter fun x => 1 < x ∧ 1 < N - x ∧ x ≠ N - x ∧
      N < x.minFac ^ 3 ∧ N < (N - x).minFac ^ 3)
  let C := S.filter fun x => x.minFac < x ∧ (N - x).minFac < N - x
  let P := ((range N).filter fun p => p.Prime ∧ N < p ^ 3 ∧ p * p ≤ N)
  let Q := fun p : ℕ => (Icc p (N / p)).filter fun q => q.Prime ∧
        1 < N - p * q ∧ N < (N - p * q).minFac ^ 3
  let V := (N : ℚ) * ∏ p ∈ (range N).filter (fun p => p.Prime ∧ p ^ 3 ≤ N),
      (1 - (if p ∣ N then (1 : ℚ) else 2) / p)
  let T := ∑ p ∈ P, (Q p).card
  have lo : V ≤ ((S.card + C.card : ℕ) : ℚ) := h1 N hl he
  have hi : 2 * (T : ℚ) < V := h2 N hl he
  have gap : 2 * T < S.card + C.card := by exact_mod_cast hi.trans_le lo
  exact reflect_pairs N (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (first_side N)) gap)

-- The small-prime sieve uses the factorial test as in prime_of_sieve.
-- Source for the method: https://github.com/lefttosolve2/open-math-agents/blob/a6b99b060931973254c3671016e7f1b39be4dfa3/proofs/Erdos418.erdos_418.variants.odd_noncototient.R1.H1.R1.H2.R1.H2.R1.H1.lean#L10
lemma prime_from_factorial_418 {q : ℕ} (hlo : 90 < q) (hhi : q < 8192)
    (h : q.gcd (Nat.factorial 90) = 1) : q.Prime := by
  by_contra hc
  have hs := Nat.minFac_sq_le_self (show 0 < q by omega) hc
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  have hle : q.minFac ≤ 90 := by
    by_contra! hgt
    have hsq := Nat.pow_le_pow_left (show 91 ≤ q.minFac by omega) 2
    omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hp.pos hle)
  rw [h] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
lemma tiny_prime_pair_418 (N : ℕ) (lo : 8 ≤ N) (hi : N < 128) (he : Even N) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x ≠ y ∧ x + y = N := by
  have tab : ∀ i ∈ List.range 60,
      ∃ p ∈ ([3,5,7,11,13,17,19,23,29,31] : List ℕ),
        p.Prime ∧ (2*i + 8 - p).Prime ∧ p < 2*i + 8 - p := by
    decide +kernel
  obtain ⟨j,hj⟩ := he
  have hl : j - 4 ∈ List.range 60 := List.mem_range.mpr (by omega)
  obtain ⟨p,_,hp,hq,hle⟩ := tab (j - 4) hl
  exact ⟨p, 2*(j-4)+8-p, hp, hq, hle.ne, by omega⟩

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
lemma medium_prime_pair_418 (N : ℕ) (lo : 128 ≤ N) (hi : N < 8192) (he : Even N) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x ≠ y ∧ x + y = N := by
  let ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,97,103,127,139,173]
  have primes : ∀ p ∈ ps, p.Prime := by decide +kernel
  -- The 63 blocks of 64 even numbers cover 128 through 8190.
  have table : ((List.range 63).all fun a =>
      (List.range 64).all fun b =>
        ps.any fun p =>
          let n := 128 + 2 * (64 * a + b)
          decide (p < n - p) && decide (90 < n - p) &&
            (Nat.gcd (n - p) (Nat.factorial 90) == 1)) = true := by
    decide +kernel
  obtain ⟨j,hj⟩ := he
  let i := j - 64
  have hi' : i < 4032 := by dsimp [i]; omega
  have ha := List.all_eq_true.mp table (i / 64) (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha (i % 64) (List.mem_range.mpr (by omega))
  obtain ⟨p,hp,hgood⟩ := List.any_eq_true.mp hb
  have hn : 128 + 2 * (64 * (i / 64) + i % 64) = N := by dsimp [i]; omega
  simp only [hn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgood
  obtain ⟨⟨hlt,h90⟩,hg⟩ := hgood
  exact ⟨p,N-p,primes p hp,prime_from_factorial_418 h90 (by omega) hg,hlt.ne,by omega⟩

theorem main : H1 → H2 → type_of% @Erdos418.erdos_418.variants.odd_noncototient := by
  intro h1 h2 k hk
  by_contra he
  have ho : Odd k := Nat.not_even_iff_odd.mp he
  apply hk
  change ∃ n : ℕ, n - n.totient = k
  obtain ⟨j,hj⟩ := ho
  by_cases h : k < 7
  · have cases : k = 1 ∨ k = 3 ∨ k = 5 := by omega
    rcases cases with rfl | rfl | rfl
    · exact ⟨2, by decide⟩
    · exact ⟨9, by decide⟩
    · exact ⟨25, by decide⟩
  have ev : Even (k+1) := ⟨j+1, by omega⟩
  have rep : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x ≠ y ∧ x + y = k+1 := by
    by_cases ht : k+1 < 128
    · exact tiny_prime_pair_418 _ (by omega) ht ev
    by_cases hl : k+1 < 8192
    · exact medium_prime_pair_418 _ (by omega) hl ev
    · exact sifted_pair h1 h2 _ (by omega) ev
  obtain ⟨x,y,hx,hy,hne,hxy⟩ := rep
  exact ⟨x*y, by rw [pair_value hx hy hne, hxy, Nat.add_sub_cancel]⟩

end OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R2
