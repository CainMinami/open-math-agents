import OMAReductions.R_oeis_a323417_R1_H2_R1

/-!
# Alternating prime-gap certificates for A323417

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A323417 (Hugo van der Sanden)
Statement by @max-otc, prime-prefix reduction by @Zihanbubu in PR #402609.
The prefix calculation below follows prefixBalance in that reduction.

From a value below the next prime, an add/subtract pair spends one
prime gap. A whole block of pairs is legal if the starting value covers
the sum of the gaps. At the end of a block, when the next gap is too
large, a single addition starts another block on the opposite parity.

The block law is proved here. What remains is the existence of finite
certificates involving only prime sums, with no trajectory evaluations.
-/

namespace OMA.R_oeis_a323417_R1_H2_R1_H2_R1
open OMA.S_oeis_a323417 Finset

private lemma start (k j : ℕ) (hj : j ≤ k) :
    traj ((∑ i ∈ range k, Nat.nth Nat.Prime i) + 1) j +
      (∑ i ∈ range j, Nat.nth Nat.Prime i) =
      (∑ i ∈ range k, Nat.nth Nat.Prime i) + 1 := by
  induction j with
  | zero => simp [traj]
  | succ j ih =>
    have prev := ih (by omega)
    have le : ∑ i ∈ range (j+1), Nat.nth Nat.Prime i ≤
        ∑ i ∈ range k, Nat.nth Nat.Prime i :=
      sum_le_sum_of_subset (range_mono hj)
    rw [sum_range_succ] at le
    rw [sum_range_succ, traj, if_neg (by omega)]
    omega

/-- All intermediate add/subtract decisions follow from one inequality. -/
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let G := fun i m : ℕ => ∑ j ∈ range m, (p (i+2*j+1) - p (i+2*j))
  ∀ n i m : ℕ, traj n i < p i → G i m ≤ traj n i →
    traj n (i+2*m) + G i m = traj n i

/-- I indexes unpaired additions, R records the balances just before
them and M gives the number of pairs following each addition. -/
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let G := fun i m : ℕ => ∑ j ∈ range m, (p (i+2*j+1) - p (i+2*j))
  ∀ k : ℕ, 2 ≤ k →
    ∃ (t : ℕ) (I R M : ℕ → ℕ), I 0 = k ∧ R 0 = 1 ∧ R (t+1) = 0 ∧
      ∀ s ≤ t, I (s+1) = I s + 1 + 2*M s ∧
        R s < p (I s) ∧ R s + p (I s) < p (I s+1) ∧
        R (s+1) + G (I s+1) (M s) = R s + p (I s)

theorem blocks : H1 := by
  unfold H1
  intro p G n i m below
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  induction m with
  | zero => simp [G]
  | succ m ih =>
    intro enough
    let j := i+2*m
    have grow : G i (m+1) = G i m + (p (j+1) - p j) := by
      unfold G
      rw [sum_range_succ]
    rw [grow] at enough
    have balance : traj n j + G i m = traj n i := ih (by omega)
    have rise : p j < p (j+1) := mono (Nat.lt_succ_self _)
    have ge : p i ≤ p j := mono.monotone (by unfold j; omega)
    have add : traj n (j+1) = traj n j + p j := by
      rw [traj, if_pos (show p j > traj n j by omega)]
    have sub : traj n (j+1+1) = traj n j + p j - p (j+1) := by
      rw [traj, add, if_neg (show ¬ p (j+1) > traj n j + p j by omega)]
    rw [show i+2*(m+1) = j+1+1 by unfold j; omega, sub, grow]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a323417_R1_H2_R1.H2 := by
  intro block cert k hk
  let p := Nat.nth Nat.Prime
  let G := fun i m : ℕ => ∑ j ∈ range m, (p (i+2*j+1) - p (i+2*j))
  let n := (∑ i ∈ range k, p i) + 1
  obtain ⟨t,I,R,M,first,one,last,steps⟩ := cert k hk
  have replay (s : ℕ) (hs : s ≤ t+1) : k+s ≤ I s ∧ traj n (I s) = R s := by
    induction s with
    | zero =>
      rw [first, one]
      have h : traj n k + (∑ i ∈ range k, p i) = (∑ i ∈ range k, p i) + 1 :=
        start k k le_rfl
      omega
    | succ s ih =>
      obtain ⟨le,atI⟩ := ih (by omega)
      have ⟨jump,below,small,total⟩ : I (s+1) = I s + 1 + 2*M s ∧
          R s < p (I s) ∧ R s + p (I s) < p (I s+1) ∧
          R (s+1) + G (I s+1) (M s) = R s + p (I s) := steps s (by omega)
      have add : traj n (I s+1) = R s + p (I s) := by
        rw [traj, atI, if_pos below]
      have budget : R (s+1) + G (I s+1) (M s) = traj n (I s+1) :=
        total.trans add.symm
      have eq : traj n (I s+1+2*M s) + G (I s+1) (M s) = traj n (I s+1) :=
        block n (I s+1) (M s) (add.trans_lt small)
          ((Nat.le_add_left _ _).trans_eq budget)
      rw [jump]
      exact ⟨by omega, Nat.add_right_cancel (eq.trans budget.symm)⟩
  obtain ⟨le,eq⟩ := replay (t+1) le_rfl
  exact ⟨I (t+1), by omega, eq.trans last⟩

end OMA.R_oeis_a323417_R1_H2_R1_H2_R1