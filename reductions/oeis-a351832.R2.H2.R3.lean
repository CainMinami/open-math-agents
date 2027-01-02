import OMAReductions.R_oeis_a351832_R2

-- Credit: @djinyus
-- Source: https://oeis.org/A351832 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/71e41520792fbc01acbc2be0bb983e437fc65887/reductions/oeis-a351832.R2.lean
/-
A first-moment criterion for the progression of @Ethant35.

Count prime factors congruent to 3 mod 4 with multiplicity. On each
value congruent to 1 mod 4 this count cannot be one. After sieving out
such primes up to sqrt(T), it suffices to beat a combined mean of two.
The two conjectural estimates have overlapping quantifiers: the first
holds eventually, the second along an unbounded sequence. They concern
only counts of individual prime factors, with no character sums or pairs.
-/

namespace OMA.R_oeis_a351832_R2_H2_R3
open Finset Polynomial

private theorem residue (l : List ℕ) :
    let k := (l.filter (fun p => decide (p%4 = 3))).length
    (k = 0 → l.prod % 4 ≠ 3) ∧ (k = 1 → l.prod % 4 ≠ 1) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.filter_cons, List.prod_cons, Nat.mul_mod p l.prod 4,
      decide_eq_true_eq]
    have := Nat.mod_lt p (by decide : 0 < 4)
    interval_cases p % 4 <;> simp only [show (0:ℕ) ≠ 3 by decide,
      show (1:ℕ) ≠ 3 by decide, show (2:ℕ) ≠ 3 by decide,
      if_false, if_true, List.length_cons] <;> omega

private theorem parts (l : List ℕ) (f : ℕ → Bool) :
    (l.filter f).length + (l.filter (fun p => !(f p))).length = l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    cases h : f p <;> simp [h] <;> omega

/-- The medium factors should contribute at most one half per survivor. -/
def H1 : Prop :=
  ∀ (n c r d : ℕ),
    ((n%8 = 2 ∧ d = 8) ∨ (n%16 = 6 ∧ d = 4)) →
    ¬ (n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
        n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206) →
    c+n = (n+1)^6 → r < 32 → (r^6+c)%(4*d) = d →
    ∃ N : ℕ, ∀ T ≥ N,
    let B := fun i : ℕ => (((32*i+r)^6+c)/d).primeFactorsList.filter
      (fun p => decide (p%4 = 3))
    let S := (range T).filter (fun i => (B i).all (fun p => decide (T < p^2)))
    2 * (∑ i ∈ S, ((B i).filter (fun p => decide (p ≤ T))).length) ≤ S.card

/-- On arbitrarily large intervals the large factors contribute less than
three halves per survivor. Strictness also certifies a nonempty sieve. -/
def H2 : Prop :=
  ∀ (n c r d : ℕ),
    ((n%8 = 2 ∧ d = 8) ∨ (n%16 = 6 ∧ d = 4)) →
    ¬ (n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
        n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206) →
    c+n = (n+1)^6 → r < 32 → (r^6+c)%(4*d) = d →
    ∀ N : ℕ, ∃ T ≥ N,
    let B := fun i : ℕ => (((32*i+r)^6+c)/d).primeFactorsList.filter
      (fun p => decide (p%4 = 3))
    let S := (range T).filter (fun i => (B i).all (fun p => decide (T < p^2)))
    2 * (∑ i ∈ S, ((B i).filter (fun p => !decide (p ≤ T))).length) < 3*S.card

theorem main : H1 → H2 → OMA.R_oeis_a351832_R2.H2 := by
  intro medium large n c r d P cases exceptions hc hr hres hp _ _ _
  subst P
  obtain ⟨N,med⟩ := medium n c r d cases exceptions hc hr hres
  obtain ⟨T,ht,big⟩ := large n c r d cases exceptions hc hr hres N
  specialize med T ht
  let U := fun i : ℕ => ((32*i+r)^6+c)/d
  let B := fun i : ℕ => (U i).primeFactorsList.filter (fun p => decide (p%4 = 3))
  let S := (range T).filter (fun i => (B i).all (fun p => decide (T < p^2)))
  let M := fun i => ((B i).filter (fun p => decide (p ≤ T))).length
  let G := fun i => ((B i).filter (fun p => !decide (p ≤ T))).length
  change 2 * (∑ i ∈ S, M i) ≤ S.card at med
  change 2 * (∑ i ∈ S, G i) < 3*S.card at big
  have someSmall : ∃ i ∈ S, M i + G i < 2 := by
    by_contra! h
    have low := Finset.sum_le_sum h
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at low
    omega
  obtain ⟨i,_,small⟩ := someSmall
  have hd : d = 1 ∨ d = 4 ∨ d = 8 := by omega
  obtain ⟨u,eu,hu,ev⟩ := OMA.R_oeis_a351832_R2.on_progression c r d i hd hres
  have e : U i = u := by
    dsimp only [U]
    rw [eu, Nat.mul_div_cancel_left _ (show 0 < d by omega)]
  refine ⟨i,u,ev,?_⟩
  have count : M i + G i = (B i).length := parts (B i) (fun p => decide (p ≤ T))
  rw [count] at small
  dsimp only [B] at small
  rw [e] at small
  have hn : u ≠ 0 := by omega
  have noOne := (residue u.primeFactorsList).2
  rw [Nat.prod_primeFactorsList hn] at noOne
  intro p prime three _
  have nd : ¬ p ∣ u := by
    intro dvd
    have pos : 0 < (u.primeFactorsList.filter (fun q => decide (q%4 = 3))).length :=
      List.length_filter_pos_iff.mpr ⟨p,(Nat.mem_primeFactorsList hn).mpr
        ⟨prime,dvd⟩,by simp [three]⟩
    exact noOne (by omega) hu
  rw [padicValNat.eq_zero_of_not_dvd nd]
  exact Even.zero

end OMA.R_oeis_a351832_R2_H2_R3
