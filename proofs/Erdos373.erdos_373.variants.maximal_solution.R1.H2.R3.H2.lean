import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R3
import Mathlib

open scoped Nat

private def rep : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k+1, n => n == 1 || [2, 3, 4, 5, 6, 7, 8].any fun a => n % a ! == 0 && rep k (n / a !)

private lemma sound (l : List ℕ) (k : ℕ) (hk : l.length ≤ k) (h1 : ∀ b ∈ l, 1 < b)
    (h : (l.map Nat.factorial).prod < 9 !) : rep k (l.map Nat.factorial).prod = true := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    obtain _ | k := k
    · simp at hk
    rw [List.forall_mem_cons] at h1
    rw [List.map_cons, List.prod_cons] at h ⊢
    have hp : 0 < (l.map Nat.factorial).prod :=
      List.prod_pos (by simp [Nat.factorial_pos])
    have ha : a < 9 := by
      by_contra! h9
      exact h.not_ge ((Nat.factorial_le h9).trans (Nat.le_mul_of_pos_right _ hp))
    have := ih k (Nat.le_of_succ_le_succ hk) h1.2
      ((Nat.le_mul_of_pos_left _ a.factorial_pos).trans_lt h)
    rw [rep, Bool.or_eq_true, List.any_eq_true]
    refine .inr ⟨a, by simp; omega, by simp [a.factorial_pos, this]⟩

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R3.H2 := by
  intro l h1
  have H (e : (l.map Nat.factorial).prod < 2 ^ 16) :
      rep 16 (l.map Nat.factorial).prod = true := by
    refine sound l 16 ?_ h1 (e.trans (by decide))
    have := List.pow_card_le_prod (l.map Nat.factorial) 2 (by
      simp only [List.mem_map]
      rintro _ ⟨b, hb, rfl⟩
      exact Nat.factorial_le (h1 b hb))
    rw [List.length_map] at this
    exact ((Nat.pow_lt_pow_iff_right (by omega)).mp (this.trans_lt e)).le
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at H <;>
    exact absurd (H (by decide)) (by decide +kernel)
