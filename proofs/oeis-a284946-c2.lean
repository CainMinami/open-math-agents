import OMAStatements.S_oeis_a284946_c2

open OMA.S_oeis_a284946_c2

namespace Discrepancy


private lemma facts : 1 < (Real.sqrt 2) ∧ (Real.sqrt 2) < 2 ∧ (Real.sqrt 2) ^ 2 = 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith, h⟩

-- d 为当前字母之前的前缀中 1 的个数乘 √2 再减去前缀长度。
def good : List Bool → ℝ → Prop
  | [], _ => True
  | false :: w, d => 0 ≤ d ∧ d ≤ 1 + (Real.sqrt 2) ∧ good w (d - 1)
  | true :: w, d => -1 ≤ d ∧ d ≤ 2 ∧ good w (d + (Real.sqrt 2) - 1)

private lemma expand (w : List Bool) (d : ℝ) (h : good w d) :
    good (w.flatMap sigma) ((2 - (Real.sqrt 2)) * d) := by
  obtain ⟨h1,h2,hs⟩ := facts
  have h3 : 5 < 4 * (Real.sqrt 2) := by nlinarith
  induction w generalizing d with
  | nil => trivial
  | cons b w ih =>
    cases b <;> simp only [good] at h <;>
      obtain ⟨l,u,t⟩ := h <;>
      have L := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h2.le) <;>
      have U := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h2.le) <;>
      specialize ih _ t <;>
      simp only [List.flatMap_cons, sigma, List.cons_append, List.nil_append, good] <;>
      refine ⟨by linarith, by linarith, ?_⟩
    · refine ⟨by linarith, by linarith, ?_⟩
      convert ih using 1
      ring
    · refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, ?_⟩
      convert ih using 1
      linarith

private lemma valid (n : ℕ) : good (word n) 0 := by
  induction n with
  | zero => simp [word, good, Real.sqrt_nonneg, add_nonneg]
  | succ n ih => simpa [word] using expand _ _ ih

private lemma grow (w : List Bool) :
    3 * w.count true ≤ (w.flatMap sigma).count true := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [sigma] at * <;> omega

private lemma enough (k : ℕ) : k < (word (k+1)).count true := by
  induction k with
  | zero => decide
  | succ k ih =>
    have := grow (word (k+1))
    change k + 1 < ((word (k+1)).flatMap sigma).count true
    omega

private lemma readPos (w : List Bool) (d : ℝ) (k : ℕ)
    (h : good w d) (hk : k < w.count true) :
    -1 < d + (k + 1 : ℝ) * (Real.sqrt 2) - pos w k ∧
    d + (k + 1 : ℝ) * (Real.sqrt 2) - pos w k < 3 := by
  induction w generalizing d k with
  | nil => simp at hk
  | cons b w ih =>
    cases b <;> simp only [good] at h <;>
      obtain ⟨l,u,t⟩ := h <;> simp at hk
    · have g := ih _ k t hk
      simp only [pos, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
    · cases k with
      | zero =>
        obtain ⟨h1,h2,_⟩ := facts
        simp only [pos, Nat.cast_zero, Nat.cast_one]
        constructor <;> linarith
      | succ k =>
        have g := ih _ k t (by omega)
        simp only [pos, Nat.cast_succ]
        constructor <;> linarith

private lemma bound (n : ℕ) (hn : 1 ≤ n) :
    -1 < (n : ℝ) * (Real.sqrt 2) - a n ∧ (n : ℝ) * (Real.sqrt 2) - a n < 3 := by
  cases n with
  | zero => omega
  | succ k => simpa [a] using readPos _ _ _ (valid (k+1)) (enough k)

private lemma uniqueSlope (x y : ℝ) (h : ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) * x - a n < 3 ∧ -1 < (n : ℝ) * y - a n) : x ≤ y := by
  by_contra! lt
  obtain ⟨k,hk⟩ := exists_nat_gt (4 / (x - y))
  have hp := sub_pos.mpr lt
  have hn : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    intro e
    rw [e, Nat.cast_zero] at hk
    exact (not_lt_of_ge (by positivity)) hk)
  have := (div_lt_iff₀ hp).mp hk
  linarith [h k hn]

end Discrepancy

open Discrepancy

theorem OMA.solution : type_of% @OMA.S_oeis_a284946_c2.main := by
  intro r
  constructor
  · intro h
    exact le_antisymm
      (uniqueSlope _ _ fun n hn => ⟨(h n hn).2, (bound n hn).1⟩)
      (uniqueSlope _ _ fun n hn => ⟨(bound n hn).2, (h n hn).1⟩)
  · rintro rfl
    exact bound
