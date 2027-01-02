import OMAReductions.R_oeis_a087790_R2_H1_R1
import Mathlib

/-! Bound the negative part by splitting complete ternary blocks along arithmetic progressions. -/

open OMA.S_oeis_a087790 Finset

private lemma splitThreeJ (f : ℕ → ℤ) (N : ℕ) :
    (∑ i ∈ range (N*3), f i) = (∑ i ∈ range N, f (3*i+0)) +
    (∑ i ∈ range N, f (3*i+1)) + (∑ i ∈ range N, f (3*i+2)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [sum_range_succ, sum_range_zero, Nat.mul_comm n 3]
    ring

theorem OMA.solution : OMA.R_oeis_a087790_R2_H1_R1.H1 := by
  intro T hz ht h x L hL
  let U (k n : ℕ) := min 0 (T k n)
  let nextN (n : ℕ) := (4*n+2)/3
  have us (k n : ℕ) : U (k+1) n = if 3 ∣ n then 0 else U k (nextN n) := by
    unfold U nextN
    rw [ht]
    split <;> simp
  have branch (h x d r N : ℕ) :
      (∑ i ∈ range N, U (h+1) (x+d*(3*i+r))) =
      if 3 ∣ x+d*r then 0 else ∑ i ∈ range N, U h (nextN (x+d*r)+4*d*i) := by
    have hs (i : ℕ) : x+d*(3*i+r)=(x+d*r)+3*(d*i) := by ring
    have hn (i : ℕ) : nextN ((x+d*r)+3*(d*i))=nextN (x+d*r)+4*d*i := by
      unfold nextN
      rw [show 4*(x+d*r+3*(d*i))+2=(4*(x+d*r)+2)+3*(4*d*i) by ring,
        Nat.add_mul_div_left _ _ (by decide : 0<3)]
    have hdvd (i : ℕ) : 3 ∣ ((x+d*r)+3*(d*i)) ↔ 3 ∣ x+d*r := by omega
    simp_rw [hs,us,hdvd,hn]
    split_ifs <;> simp

  have lower (k y d : ℕ) (hd : d%3=1) :
      -(4*(2:ℤ)^k) ≤ ∑ i ∈ range (3^k), U k (y+d*i) := by
    induction k generalizing y d with
    | zero =>
      simp only [pow_zero, mul_one, sum_range_one, mul_zero, add_zero, U]
      exact le_min (by norm_num) (hz y)
    | succ k ih =>
      rw [pow_succ 3, splitThreeJ (fun i => U (k+1) (y+d*i))]
      rw [branch, branch, branch, pow_succ]
      have hd' : (4*d)%3=1 := by omega
      have a := ih (nextN (y+d*0)) (4*d) hd'
      have c := ih (nextN (y+d*1)) (4*d) hd'
      have e := ih (nextN (y+d*2)) (4*d) hd'
      split_ifs <;> omega
  have he := lower h x 1 (by decide)
  simp only [one_mul] at he
  rw [← Nat.add_sub_of_le hL, sum_range_add] at he
  have hu : (∑ i ∈ range (3^h-L), U h (x+(L+i))) ≤ 0 :=
    sum_nonpos (fun _ _ => min_le_left _ _)
  exact le_trans (by omega : -(4*(2:ℤ)^h) ≤ ∑ i ∈ range L, U h (x+i))
    (sum_le_sum (fun _ _ => min_le_right _ _))
