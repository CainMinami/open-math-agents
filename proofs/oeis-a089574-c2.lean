import OMAStatements.S_oeis_a089574_c2

section
open Finset OMA.S_oeis_a089574_c2
namespace Fourth

private theorem heads (d l : ℕ) (f : List ℕ → ℕ) :
    ∑ w ∈ words d (l+1), f w =
      ∑ x ∈ range (d+1), ∑ w ∈ words d l, f (x :: w) := by
  rw [words, sum_biUnion fun x _ y _ h => disjoint_left.2 (by grind)]
  simp [sum_image List.cons_injective.injOn]

private def B (d l r : ℕ) :=
  ∑ w ∈ words d l, if w.sum = r then 1 else 0

private def E (d l r : ℕ) :=
  #{w ∈ words d l | w.sum = d + r ∧ d ∈ w}

private theorem bounded (d l r : ℕ) :
    B d (l+1) r = ∑ x ∈ range (min d r + 1), B d l (r-x) := by
  simp only [B, heads]
  rw [← sum_subset (range_mono (by omega : min d r + 1 ≤ d+1))]
  · congr! 3
    grind
  · exact fun x _ _ => sum_eq_zero (by grind)

private theorem exactMax (d l r : ℕ) :
    E d (l+1) r = (∑ x ∈ range (min d (r+1)), E d l (r-x)) + B d l r := by
  simp only [E, B, card_filter, heads, sum_range_succ]
  rw [← sum_subset (range_mono (min_le_left d (r+1)))]
  · congr! 4 <;> grind
  · exact fun x _ _ => sum_eq_zero fun w _ => if_neg (by have := List.le_sum_of_mem (xs := w) (x := d); grind)

private theorem table (d l : ℕ) :
    B (d+1) l 0 = 1 ∧ B (d+1) l 1 = l ∧ B (d+1) l 2 = min d 1 * l + l.choose 2 ∧
    B (d+1) l 3 = (min d 2 - min d 1) * l + 2 * min d 1 * l.choose 2 + l.choose 3 ∧
    E (d+1) l 0 = l ∧ E (d+1) l 1 = (min d 1 + 1) * l.choose 2 ∧
    E (d+1) l 2 = min d 2 * l.choose 2 + (2 * min d 1 + 1) * l.choose 3 ∧
    E (d+1) l 3 = (min d 3 - 1) * l.choose 2 + 3 * min d 2 * l.choose 3
      + (3 * min d 1 + 1) * l.choose 4 ∧ B 0 l 3 = 0 := by
  induction l with
  | zero => simp [B, E, words, filter_singleton]
  | succ l ih =>
    rcases d with _|_|_|d <;>
      simp_all [bounded, exactMax, sum_range_succ, Nat.choose_succ_succ] <;> omega

private theorem large (n : ℕ) :
    ∑ i ∈ range n, E (4+i) (n+3-(4+i)) 3 =
      2*n.choose 3 + 6*n.choose 4 + 4*n.choose 5 := by
  induction n <;> simp_all [sum_range_succ', add_comm 4, table, Nat.choose_succ_succ]
  omega

end Fourth

open Fourth

theorem OMA.solution : type_of% @OMA.S_oeis_a089574_c2.main := by
  intro m
  show ∑ d ∈ range (m+2+4), E d (m+5-d) 3 = _
  rw [add_comm _ 4, sum_range_add, large]
  simp [sum_range_succ, show E 0 (m+5) 3 = 0 by simp [exactMax, table 0], table, P,
    Nat.choose_succ_succ]
  omega

end
