import OMAReductions.R_oeis_a122537_R3_H1_R1
import Mathlib

/-!
# Local gaps in the sumset of the earlier terms of A122537

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A122537 (statement by Sudharsan Rajendiran).
Parent: @Zihanbubu, https://github.com/lefttosolve2/open-math-agents/pull/402172
The prefix accounting follows the parent. See also @jgsuresh's R3.

R counts positive quotient jumps before row i and E is their total
excess over two. Only jumps of at least three can spoil 2E ≤ R.
At such a row the multiples i(q+1) and i(q+2) must both be sums of
earlier terms, where q is the previous quotient. Either the sums
can share an addend (so two earlier terms differ by i), or all
representations are disjoint. In each case we ask for a missing
multiple in an explicit interval determined entirely by the past.
-/

namespace OMA.R_oeis_a122537_R3_H1_R1_H3_R1
open OMA.S_oeis_a122537 Finset

private theorem least (i c : ℕ) (hi : 2 ≤ i) (lo : a (i-1) < i*c)
    (miss : ∀ x ∈ terms (i-2), ∀ y ∈ terms (i-2), i*c ≠ x+y) :
    a i ≤ i*c := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  let S := {v : ℕ | (terms j).headD 0 < v ∧ j+2 ∣ v ∧
    ∀ x ∈ terms j, ∀ y ∈ terms j, v ≠ x+y}
  have mem : (j+2)*c ∈ S := ⟨lo, dvd_mul_right _ _, miss⟩
  exact Nat.sInf_le mem

private theorem blocked (i c : ℕ) (hi : 2 ≤ i)
    (lo : a (i-1) / (i-1) < c) (up : c < a i / i) :
    ∃ x ∈ terms (i-2), ∃ y ∈ terms (i-2), x+y = i*c := by
  by_contra none
  have above := (Nat.div_lt_iff_lt_mul (by omega : 0 < i-1)).mp lo
  have lt : a (i-1) < i*c := above.trans_le (by
    rw [mul_comm c]
    exact Nat.mul_le_mul_right _ (by omega))
  have le := least i c hi lt (fun x hx y hy h => none ⟨x,hx,y,hy,h.symm⟩)
  have strict := Nat.mul_lt_mul_of_pos_left up (by omega : 0 < i)
  exact (not_lt_of_ge le) (strict.trans_le (Nat.mul_div_le _ _))

/-- The two sums have a common summand. -/
def H1 : Prop := ∀ i : ℕ, 11 ≤ i →
  let q := a (i-1) / (i-1)
  let L := terms (i-2)
  let r := i*(q+1)
  let D := fun j : ℕ => a j / j - a (j-1) / (j-1)
  let R := ((Ico 11 i).filter fun j => 1 ≤ D j).card
  let E := ∑ j ∈ Ico 11 i, (D j - 2)
  2*E ≤ R →
  (∃ x ∈ L, ∃ y ∈ L, x+y = r ∧ y+i ∈ L) →
  ∃ c : ℕ, a (i-1) < i*c ∧ c ≤ q + 2 + (R+1-2*E)/2 ∧
    ∀ x ∈ L, ∀ y ∈ L, i*c ≠ x+y

/-- Both sums occur but have no summand in common. -/
def H2 : Prop := ∀ i : ℕ, 11 ≤ i →
  let q := a (i-1) / (i-1)
  let L := terms (i-2)
  let r := i*(q+1)
  let D := fun j : ℕ => a j / j - a (j-1) / (j-1)
  let R := ((Ico 11 i).filter fun j => 1 ≤ D j).card
  let E := ∑ j ∈ Ico 11 i, (D j - 2)
  2*E ≤ R →
  (∃ x ∈ L, ∃ y ∈ L, x+y = r) →
  (∃ x ∈ L, ∃ y ∈ L, x+y = r+i) →
  (∀ x ∈ L, ∀ y ∈ L, x+y = r → y+i ∉ L) →
  ∃ c : ℕ, a (i-1) < i*c ∧ c ≤ q + 2 + (R+1-2*E)/2 ∧
    ∀ x ∈ L, ∀ y ∈ L, i*c ≠ x+y

theorem main : H1 → H2 → OMA.R_oeis_a122537_R3_H1_R1.H3 := by
  intro shared separate
  let D := fun j : ℕ => a j / j - a (j-1) / (j-1)
  change ∀ n : ℕ, 10 ≤ n → 2 * (∑ j ∈ Ico 11 (n+1), (D j - 2)) ≤
    ((Ico 11 (n+1)).filter fun j => 1 ≤ D j).card
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [← insert_Ico_right_eq_Ico_add_one (by omega : 11 ≤ n+1),
        sum_insert right_notMem_Ico, filter_insert]
    by_cases small : D (n+1) ≤ 2
    · rw [Nat.sub_eq_zero_of_le small, zero_add]
      split
      · exact ih.trans (card_le_card (subset_insert _ _))
      · exact ih
    have pos : 1 ≤ D (n+1) := by omega
    rw [if_pos pos, card_insert_of_notMem
      (show n+1 ∉ (Ico 11 (n+1)).filter (fun j => 1 ≤ D j) from
        fun h => right_notMem_Ico (mem_filter.mp h).1)]
    let i := n+1
    let q := a (i-1) / (i-1)
    let L := terms (i-2)
    let r := i*(q+1)
    let R := ((Ico 11 i).filter fun j => 1 ≤ D j).card
    let E := ∑ j ∈ Ico 11 i, (D j - 2)
    have hi : 11 ≤ i := by omega
    change 2*E ≤ R at ih
    change ¬ a i / i - q ≤ 2 at small
    have first := blocked i (q+1) (by omega) (Nat.lt_succ_self q) (by omega)
    have second : ∃ x ∈ L, ∃ y ∈ L, x+y = r+i := by
      rw [show r+i = i*(q+2) by unfold r; ring]
      exact blocked i (q+2) (by omega) (show q < q+2 by omega) (by omega)
    have gap :
      ∃ c : ℕ, a (i-1) < i*c ∧ c ≤ q + 2 + (R+1-2*E)/2 ∧
        ∀ x ∈ L, ∀ y ∈ L, i*c ≠ x+y := by
      by_cases common : ∃ x ∈ L, ∃ y ∈ L, x+y = r ∧ y+i ∈ L
      · exact shared i hi ih common
      exact separate i hi ih first second
        (fun x hx y hy eq mem => common ⟨x,hx,y,hy,eq,mem⟩)
    obtain ⟨c,lo,up,miss⟩ := gap
    have bound : a i / i ≤ i*c / i := Nat.div_le_div_right (least i c (by omega) lo miss)
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < i)] at bound
    change 2 * (a i / i - q - 2 + E) ≤ R + 1
    omega

end OMA.R_oeis_a122537_R3_H1_R1_H3_R1
