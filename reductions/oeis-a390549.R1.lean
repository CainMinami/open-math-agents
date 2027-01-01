import OMAStatements.S_oeis_a390549
import Mathlib

-- Reduction oeis-a390549.R1 of A390549: Smallest b>=2 for which Q_{n}(b) = prime(n) + Sum{k=1..n-1} b^(prime(n) - prime(k)) is prime, or -1 if no such b exists.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a390549_R1

open OMA.S_oeis_a390549
open Finset

/- The cutoff keeps values m with least prime factor greater than m^(1/5).
Write R for their count and W for the sum of the logarithmic weights below.
Each composite with an odd number of prime factors contributes at least one
to W. If P counts the retained prime values by base and L sums the retained
Liouville signs, the resulting inequality is R ≤ L + 2 W + 2 P.

Removing one copy of the least factor reverses the sign. Thus the two
one-sided estimates give 10 L ≤ 2 R + C along a subsequence. Together these
give 4 (2 R - 5 W) ≤ 20 P + C there. The third estimate allows arbitrarily
slow divergence and does not prescribe a density of prime values. -/

/-- One-sided Liouville estimate over all bases, along a subsequence. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ Y : ℕ, ∃ X : ℕ, Y ≤ X ∧
    let I := Icc 2 X
    let R := I.filter (fun b => Q n b < (Q n b).minFac ^ 5)
    10 * (∑ b ∈ I, (-1 : ℝ) ^ (Q n b).primeFactorsList.length) ≤ (R.card : ℝ)

/-- Upper estimate on the quotient signs, grouped by the first prime removed.
The constant absorbs finite initial fluctuations. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, ∀ X : ℕ,
    let I := Icc 2 X
    let E := I.filter (fun b => (Q n b).minFac ^ 5 ≤ Q n b)
    let P := (Icc 2 (Q n X)).filter (fun p => p.Prime ∧ p ^ 5 ≤ Q n X)
    10 * (∑ p ∈ P, ∑ b ∈ E with (Q n b).minFac = p,
      (-1 : ℝ) ^ (Q n b / p).primeFactorsList.length) ≤
      (I.card : ℝ) - (E.card : ℝ) + C

/-- Divergence of an unsigned sieve surplus. Prime factors count with multiplicity. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ A : ℝ, ∃ Y : ℕ, ∀ X : ℕ, Y ≤ X →
    let R := (Icc 2 X).filter (fun b => Q n b < (Q n b).minFac ^ 5)
    A < 2 * (R.card : ℝ) - 5 * (∑ b ∈ R,
      ((Q n b).primeFactorsList.map (fun p : ℕ =>
        max 0 (Real.log (Q n b) - 2 * Real.log p))).sum / Real.log (Q n b))

lemma q_grows {n : ℕ} (hn : 3 ≤ n) (b : ℕ) : b < Q n b := by
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : 2 < p := by
    have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      (show 0 < n - 1 by omega)
    simpa using h
  have ht : b ^ (p - Nat.nth Nat.Prime 0) ≤
      ∑ k ∈ range (n - 1), b ^ (p - Nat.nth Nat.Prime k) :=
    single_le_sum (f := fun k => b ^ (p - Nat.nth Nat.Prime k))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hb : b ≤ b ^ (p - Nat.nth Nat.Prime 0) :=
    Nat.le_self_pow (by simp; omega) _
  exact lt_of_le_of_lt (hb.trans ht) (Nat.lt_add_of_pos_left (by omega : 0 < p))

/-- Dropping negative summands can only increase the total log deficit. -/
lemma log_deficit (m : ℕ) (hm : 1 < m) :
    ((m.primeFactorsList.length : ℝ) - 2) * Real.log m ≤
      (m.primeFactorsList.map (fun p : ℕ => max 0 (Real.log m - 2 * Real.log p))).sum := by
  have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have hlog : (m.primeFactorsList.map (fun p : ℕ => Real.log p)).sum = Real.log m := by
    have hp : (m.primeFactorsList.map (Nat.cast : ℕ → ℝ)).prod = (m : ℝ) := by
      rw [← Nat.cast_list_prod, hprod]
    conv_rhs => rw [← hp]
    rw [Real.log_list_prod]
    · rw [List.map_map]
      rfl
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact_mod_cast (Nat.prime_of_mem_primeFactorsList hp).ne_zero
  suffices h : ∀ l : List ℕ, (l.length : ℝ) * Real.log m -
      2 * (l.map (fun p : ℕ => Real.log p)).sum ≤
      (l.map (fun p : ℕ => max 0 (Real.log m - 2 * Real.log p))).sum by
    have ht := h m.primeFactorsList
    rw [hlog] at ht
    linarith
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith [le_max_right (0 : ℝ) (Real.log m - 2 * Real.log p)]

/-- An odd number of prime factors in a composite means at least three. -/
lemma composite_bound (m : ℕ) (hm : 1 < m) (hc : ¬ m.Prime) :
    Real.log m ≤ (-1 : ℝ) ^ m.primeFactorsList.length * Real.log m +
    2 * (m.primeFactorsList.map (fun p : ℕ => max 0 (Real.log m - 2 * Real.log p))).sum := by
  rcases Nat.even_or_odd m.primeFactorsList.length with he | ho
  · rw [he.neg_one_pow, one_mul]
    have hw : 0 ≤ (m.primeFactorsList.map
        (fun p : ℕ => max 0 (Real.log m - 2 * Real.log p))).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact le_max_left _ _
    linarith
  · rw [ho.neg_one_pow]
    have hne : m.primeFactorsList.length ≠ 1 := by
      intro he
      obtain ⟨p,heq⟩ := List.length_eq_one_iff.mp he
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [heq])
      have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
      rw [heq, List.prod_singleton] at hprod
      exact hc (hprod ▸ hp)
    have h3 : 3 ≤ (m.primeFactorsList.length : ℝ) := by
      obtain ⟨k,hk⟩ := ho
      exact_mod_cast (show 3 ≤ m.primeFactorsList.length by omega)
    have hpos := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm)
    linarith [log_deficit m hm, mul_le_mul_of_nonneg_right h3 hpos.le]

lemma q_mono (n : ℕ) : Monotone (Q n) := by
  intro a b hab
  unfold Q
  exact Nat.add_le_add_left (sum_le_sum (fun i _ => Nat.pow_le_pow_left hab _)) _

lemma sieve_point (m : ℕ) (hm : 1 < m) :
    (1 : ℝ) ≤ (-1 : ℝ) ^ m.primeFactorsList.length +
      2 * ((m.primeFactorsList.map
        (fun p : ℕ => max 0 (Real.log m - 2 * Real.log p))).sum / Real.log m) +
      2 * (if m.Prime then (1 : ℝ) else 0) := by
  have hp := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm)
  by_cases h : m.Prime
  · rw [if_pos h, Nat.primeFactorsList_prime h]
    simp only [List.length_singleton, pow_one, List.map_singleton, List.sum_singleton]
    linarith [div_nonneg (le_max_left (0 : ℝ) (Real.log m - 2 * Real.log m)) hp.le]
  · rw [if_neg h, mul_zero, add_zero]
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [one_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']
    exact composite_bound m hm h

lemma sign_remove (m p : ℕ) (hm : 1 < m) (hp : p.Prime) (hd : p ∣ m) :
    (-1 : ℝ) ^ (m / p).primeFactorsList.length =
      - ((-1 : ℝ) ^ m.primeFactorsList.length) := by
  have he := Nat.mul_div_cancel' hd
  have hn : m / p ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    omega
  have hl := (Nat.perm_primeFactorsList_mul hp.ne_zero hn).length_eq
  rw [he, Nat.primeFactorsList_prime hp, List.length_append, List.length_singleton] at hl
  rw [hl, pow_add, pow_one]
  ring

/-- Each discarded base occurs in exactly one least-prime class. -/
lemma sum_quotients (n X : ℕ) (hn : 3 ≤ n) :
    let I := Icc 2 X
    let E := I.filter (fun b => (Q n b).minFac ^ 5 ≤ Q n b)
    let P := (Icc 2 (Q n X)).filter (fun p => p.Prime ∧ p ^ 5 ≤ Q n X)
    (∑ p ∈ P, ∑ b ∈ E with (Q n b).minFac = p,
      (-1 : ℝ) ^ (Q n b / p).primeFactorsList.length) =
    - (∑ b ∈ E, (-1 : ℝ) ^ (Q n b).primeFactorsList.length) := by
  intro I E P
  have hbig : ∀ b ∈ E, 1 < Q n b := by
    intro b hb
    have h := (mem_Icc.mp (mem_filter.mp hb).1).1
    exact lt_trans (by omega) (q_grows hn b)
  have hmap : ∀ b ∈ E, (Q n b).minFac ∈ P := by
    intro b hb
    have hp := Nat.minFac_prime (hbig b hb).ne'
    have hle := q_mono n (mem_Icc.mp (mem_filter.mp hb).1).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,
      (Nat.minFac_le (by have := hbig b hb; omega)).trans hle⟩,
      hp, (mem_filter.mp hb).2.trans hle⟩
  rw [← sum_neg_distrib, ← sum_fiberwise_of_maps_to (g := fun b => (Q n b).minFac) hmap]
  refine sum_congr rfl (fun p hp => sum_congr rfl ?_)
  intro b hb
  have he := mem_filter.mp hb
  exact sign_remove _ _ (hbig b he.1) (mem_filter.mp hp).2.1 (he.2 ▸ Nat.minFac_dvd _)

lemma sum_sieve (n : ℕ) (hn : 3 ≤ n) (R : Finset ℕ) (hr : ∀ b ∈ R, 2 ≤ b) :
    (R.card : ℝ) ≤ (∑ b ∈ R, (-1 : ℝ) ^ (Q n b).primeFactorsList.length) +
        2 * (∑ b ∈ R, ((Q n b).primeFactorsList.map (fun p : ℕ =>
          max 0 (Real.log (Q n b) - 2 * Real.log p))).sum / Real.log (Q n b)) +
        2 * ((R.filter fun b => (Q n b).Prime).card : ℝ) := by
  have h := sum_le_sum (s := R) (fun b hb => sieve_point (Q n b)
    (lt_trans (lt_of_lt_of_le (by decide : 1 < 2) (hr b hb)) (q_grows hn b)))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole] at h
  simpa only [sum_const, nsmul_eq_mul, mul_one] using h

lemma remove_first (n X : ℕ) (hn : 3 ≤ n) (C : ℝ)
    (hg : let I := Icc 2 X
          let R := I.filter (fun b => Q n b < (Q n b).minFac ^ 5)
          10 * (∑ b ∈ I, (-1 : ℝ) ^ (Q n b).primeFactorsList.length) ≤ (R.card : ℝ))
    (he : let I := Icc 2 X
          let E := I.filter (fun b => (Q n b).minFac ^ 5 ≤ Q n b)
          let P := (Icc 2 (Q n X)).filter (fun p => p.Prime ∧ p ^ 5 ≤ Q n X)
          10 * (∑ p ∈ P, ∑ b ∈ E with (Q n b).minFac = p,
            (-1 : ℝ) ^ (Q n b / p).primeFactorsList.length) ≤
            (I.card : ℝ) - (E.card : ℝ) + C) :
    let R := (Icc 2 X).filter (fun b => Q n b < (Q n b).minFac ^ 5)
    10 * (∑ b ∈ R, (-1 : ℝ) ^ (Q n b).primeFactorsList.length) ≤
       2 * (R.card : ℝ) + C := by
  let I := Icc 2 X
  let E := I.filter (fun b => (Q n b).minFac ^ 5 ≤ Q n b)
  let R := I.filter (fun b => Q n b < (Q n b).minFac ^ 5)
  let f := fun b => (-1 : ℝ) ^ (Q n b).primeFactorsList.length
  have hsum : ∑ b ∈ R, f b + ∑ b ∈ E, f b = ∑ b ∈ I, f b := by
    simpa only [not_lt, R, E] using
      sum_filter_add_sum_filter_not I (fun b => Q n b < (Q n b).minFac ^ 5) f
  have hcard : (R.card : ℝ) + (E.card : ℝ) = I.card := by
    simpa only [not_lt, R, E, sum_const, nsmul_eq_mul, mul_one] using
      sum_filter_add_sum_filter_not I (fun b => Q n b < (Q n b).minFac ^ 5)
        (fun _ => (1 : ℝ))
  have hh := sum_quotients n X hn
  dsimp only at he hh
  rw [hh] at he
  change 10 * (∑ b ∈ I, f b) ≤ (R.card : ℝ) at hg
  change 10 * (- ∑ b ∈ E, f b) ≤ (I.card : ℝ) - (E.card : ℝ) + C at he
  change 10 * (∑ b ∈ R, f b) ≤ 2 * (R.card : ℝ) + C
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a390549.main := by
  intro h1 h2 h3 n hn
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨C, hc⟩ := h2 n hn
  obtain ⟨Y, hy⟩ := h3 n hn ((C + 20 * (L : ℝ)) / 4)
  obtain ⟨X, hx, hg⟩ := h1 n hn Y
  let R := (Icc 2 X).filter (fun b => Q n b < (Q n b).minFac ^ 5)
  have hr : ∀ b ∈ R, 2 ≤ b := fun b hb => (mem_Icc.mp (mem_filter.mp hb).1).1
  have hs := sum_sieve n hn R hr
  have hp := remove_first n X hn C hg (hc X)
  have hw := hy X hx
  dsimp only at hp hw
  have hm : L < (R.filter fun b => (Q n b).Prime).card := by
    have ht : (L : ℝ) < ((R.filter fun b => (Q n b).Prime).card : ℝ) := by
      unfold R at hs ⊢
      linarith only [hs, hp, hw]
    exact_mod_cast ht
  have hnot : ¬ (R.filter fun b => (Q n b).Prime) ⊆ range L := by
    intro hsub
    have ht := card_le_card hsub
    rw [card_range] at ht
    exact hm.not_ge ht
  obtain ⟨b, hb, hbl⟩ := not_subset.mp hnot
  obtain ⟨hrb,hpb⟩ := mem_filter.mp hb
  exact ⟨Q n b, ⟨hpb, b, hr b hrb, rfl⟩,
    lt_of_le_of_lt (le_of_not_gt (fun h => hbl (mem_range.mpr h))) (q_grows hn b)⟩

end OMA.R_oeis_a390549_R1
