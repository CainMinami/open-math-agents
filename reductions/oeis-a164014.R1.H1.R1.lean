import OMAReductions.R_oeis_a164014_R1
import Mathlib

/-!
For a tuple with at least two non-unit entries, all at most k, the padded
sum of squares is strictly smaller than k times the product. Thus any
divisibility in this finite box rules out k, regardless of the quotient.
-/
namespace OMA.R_oeis_a164014_R1_H1_R1

open OMA.S_oeis_a164014

private theorem ordered_pair {k x y : ℕ} (hk : 4 ≤ k) (hx : 2 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ k) :
    x^2 + y^2 + (k-2) < k * (x*y) := by
  have hsq : x^2 ≤ x*y := by rw [sq]; gcongr
  have hlarge : 2*y^2 ≤ k*(x*y) := by
    have h := Nat.mul_le_mul (show 2*y ≤ x*y by gcongr) hy
    nlinarith
  have hprod : 4 ≤ x*y := by nlinarith
  have hslack := Nat.mul_le_mul_right (k-2) hprod
  have hdiff : (k-2)*(x*y) + 2*(x*y) = k*(x*y) := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  rw [mul_comm (x*y) (k-2)] at hslack
  omega

private theorem padded_lt (k : ℕ) (hk : 4 ≤ k) (m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k)
    (v : Fin m → ℕ) (hv : ∀ i, 2 ≤ v i ∧ v i ≤ k) :
    (∑ i, v i ^ 2) + (k-m) < k * ∏ i, v i := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_two, Fin.prod_univ_two]
    rcases le_total (v 0) (v 1) with h | h
    · exact ordered_pair hk (hv 0).1 h (hv 1).2
    · rw [add_comm ((v 0)^2), mul_comm (v 0)]
      exact ordered_pair hk (hv 1).1 h (hv 0).2
  | succ m hm ih =>
    let w : Fin m → ℕ := fun i => v i.succ
    have hw : ∀ i, 2 ≤ w i ∧ w i ≤ k := fun i => hv i.succ
    have prev := ih (by omega) w hw
    have prod : 2 ≤ ∏ i, w i := by
      have bound : (∏ _i : Fin m, (2 : ℕ)) ≤ ∏ i, w i :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => (hw i).1)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at bound
      exact le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m by omega)) bound
    have hv0 := hv 0
    have gain : v 0 ^ 2 + k * (∏ i, w i) ≤ k * (v 0 * ∏ i, w i) := by
      have hmul : v 0 + (∏ i, w i) ≤ v 0 * (∏ i, w i) := by
        nlinarith [Nat.mul_le_mul (show 2 ≤ v 0 from hv0.1) prod,
          Nat.mul_le_mul_left (v 0) prod, Nat.mul_le_mul_right (∏ i, w i) hv0.1]
      have step := Nat.mul_le_mul_left k hmul
      nlinarith [Nat.mul_le_mul_right (v 0) hv0.2]
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    change v 0 ^ 2 + (∑ i, w i ^ 2) + (k-(m+1)) < k * (v 0 * ∏ i, w i)
    omega

/-- The finite divisibility test for a term of the Hurwitz sequence. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → IsTerm k →
    ∀ m : ℕ, 2 ≤ m → m ≤ k → ∀ v : Fin m → ℕ, (∀ i, 2 ≤ v i ∧ v i ≤ k) →
      ¬ (∏ i, v i) ∣ (∑ i, v i ^ 2) + (k-m)

/-- Finiteness of the survivors of a test using only bounded tuples.
The condition involves neither an unknown multiplier nor unbounded solutions. -/
def H2 : Prop :=
  {k : ℕ | (k-1).Prime ∧ k % 16 = 12 ∧ k % 64 ≠ 28 ∧ k % 9 ≠ 2 ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ k → ∀ v : Fin m → ℕ, (∀ i, 2 ≤ v i ∧ v i ≤ k) →
      ¬ (∏ i, v i) ∣ (∑ i, v i ^ 2) + (k-m))}.Finite

theorem H1_holds : H1 := by
  rintro k hk ht m hm hmk v hv ⟨z,hz⟩
  have small := padded_lt k hk m hm hmk v hv
  refine OMA.R_oeis_a164014_R1.kill k z v (fun i => by have := hv i; omega) hmk ?_ ?_ ht.2
  · rw [hz, mul_comm]
  · intro eq
    subst z
    rw [hz, mul_comm _ k] at small
    exact lt_irrefl _ small

theorem main : H1 → H2 → OMA.R_oeis_a164014_R1.H1 := by
  intro sieve finite
  refine Set.Finite.subset finite ?_
  rintro k ⟨hp, ha, hb, hc, ht⟩
  have term : IsTerm k := ⟨by omega, ht⟩
  exact ⟨hp, ha, hb, hc, sieve k (by omega) term⟩

end OMA.R_oeis_a164014_R1_H1_R1
