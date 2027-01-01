import OMAReductions.R_oeis_a237595_R1_H1_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Count

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A237595
-- The certificate also includes prime n and gives a common cutoff k = 53.

-- Up to 53², division by these primes suffices. For the small primes
-- themselves we use the ordinary decidable predicate instead.
private def divisors53 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]

private def test53 (m : ℕ) : Bool :=
  if m ≤ 53 then decide m.Prime
  else divisors53.all fun d => decide (m % d ≠ 0)

private lemma test53_iff (m : ℕ) (bound : m ≤ 2809) :
    test53 m = true ↔ m.Prime := by
  unfold test53
  split
  · simp
  · rename_i large
    rw [List.all_eq_true]
    constructor
    · intro tests
      by_contra bad
      have sqb := Nat.minFac_sq_le_self (show 0 < m by omega) bad
      have lt : m.minFac < 54 := by
        by_contra! h
        have := Nat.mul_le_mul h h
        rw [sq] at sqb
        omega
      have small : ∀ i : Fin 54, i.val.Prime → i.val ∈ divisors53 := by decide +kernel
      have mem := small ⟨m.minFac,lt⟩ (Nat.minFac_prime (show m ≠ 1 by omega))
      exact of_decide_eq_true (tests _ mem) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
    · intro prime d hd
      have sizes : divisors53.all (fun i => decide (2 ≤ i ∧ i ≤ 53)) = true := by
        decide +kernel
      have bounds : 2 ≤ d ∧ d ≤ 53 := of_decide_eq_true (List.all_eq_true.mp sizes d hd)
      apply decide_eq_true
      intro z
      have := (Nat.dvd_prime_two_le prime bounds.1).mp (Nat.dvd_of_mod_eq_zero z)
      omega

-- Each entry records k and π(k²). Check only the new interval between
-- successive entries, so all 22 counts together inspect 2810 integers.
private def offsets : List (ℕ × ℕ) :=
  [(2,2),(3,4),(4,6),(5,9),(6,11),(8,18),(9,22),(12,34),(14,44),(16,54),
   (22,92),(28,137),(29,146),(33,181),(35,200),(40,251),(41,263),(43,283),
   (44,295),(49,357),(50,367),(53,409)]

private def verifyOffsets (lo count : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k,t) :: rest =>
    let hi := k^2 + 1
    (decide (2 ≤ k ∧ k ≤ 53 ∧ t ≤ 409 ∧ lo ≤ hi ∧ hi ≤ 2810) &&
      decide (count + Nat.count (fun i => test53 (lo + i) = true) (hi - lo) = t)) &&
      verifyOffsets hi t rest

private lemma verifyOffsets_sound (xs : List (ℕ × ℕ)) (lo count : ℕ)
    (base : Nat.count Nat.Prime lo = count) (ok : verifyOffsets lo count xs = true) :
    ∀ x ∈ xs, 2 ≤ x.1 ∧ x.1 ≤ 53 ∧ x.2 ≤ 409 ∧ Nat.primeCounting (x.1^2) = x.2 := by
  induction xs generalizing lo count with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨k,t⟩
    simp only [verifyOffsets, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨lk,uk,ut,step,top⟩,diff⟩,rest⟩ := ok
    have countEq : Nat.count Nat.Prime (k^2 + 1) = t := by
      have inc : Nat.count (fun i => (lo+i).Prime) (k^2 + 1 - lo) =
          Nat.count (fun i => test53 (lo+i) = true) (k^2 + 1 - lo) := by
        rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro i hi
        rw [Finset.mem_range] at hi
        exact (test53_iff _ (by omega)).symm
      calc
        _ = Nat.count Nat.Prime (lo + (k^2 + 1 - lo)) := by rw [Nat.add_sub_of_le step]
        _ = t := by rw [Nat.count_add, base, inc, diff]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨lk,uk,ut,countEq⟩
    · exact ih _ _ countEq rest x hx

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private lemma counts_checked : verifyOffsets 0 0 offsets = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private lemma squares_cover :
    (List.range 700).all (fun i => offsets.any (fun x => test53 (600 + i + x.2))) = true := by
  decide +kernel

-- The same short certificate works for prime n as well.
private theorem boundedSquares (n : ℕ) (lo : 600 ≤ n) (hi : n ≤ 1299) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 53 ∧ (n + Nat.primeCounting (k^2)).Prime := by
  have hit := List.all_eq_true.mp squares_cover (n-600) (List.mem_range.mpr (by omega))
  obtain ⟨x,mem,ok⟩ := List.any_eq_true.mp hit
  obtain ⟨lk,uk,ut,eq⟩ := verifyOffsets_sound offsets 0 0 (Nat.count_zero _) counts_checked x mem
  refine ⟨x.1,lk,uk,?_⟩
  rw [eq]
  apply (test53_iff _ (by omega)).mp
  change test53 (600 + (n-600) + x.2) = true at ok
  rwa [Nat.add_sub_of_le lo] at ok

theorem OMA.solution : OMA.R_oeis_a237595_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨k,hk,small,prime⟩ := boundedSquares n (by omega) (by omega)
  exact ⟨k,hk,by omega,prime⟩
