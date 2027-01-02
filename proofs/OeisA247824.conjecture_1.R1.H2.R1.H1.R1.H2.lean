import OMAReductions.R_OeisA247824_conjecture_1_R1_H2_R1_H1_R1
import Mathlib

/-! Control sums of dyadic averages by every bound on a normalized tail. -/

open ArithmeticFunction Finset Filter

theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H2_R1_H1_R1.H2 := by
  intro x C hc hu hd T B
  by_contra! bad
  obtain ⟨K,hK⟩ := hu
  let g (k : ℕ) := vonMangoldt (x k) / Real.log (x k)
  let a (j : ℕ) := (∑ k ∈ Ico (2^j) (2^(j+1)), vonMangoldt (x k)) / (2:ℝ)^j
  let t := T+K
  have large (j : ℕ) (hj : t ≤ j) : T ≤ 2^j ∧ K ≤ 2^j := by
    have h := Nat.lt_two_pow_self (n := j)
    unfold t at hj
    omega
  have step (j : ℕ) (hj : t ≤ j) :
      a j ≤ (2*C) * ∑ k ∈ Ico (2^j) (2^(j+1)), g k := by
    unfold a
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hk
    obtain ⟨hp,hq⟩ := hK k ((large j hj).2.trans hl)
    have hv : (k:ℝ) ≤ 2^(j+1) := by exact_mod_cast hr.le
    have hlog : Real.log (x k) ≤ 2*C * 2^j := by
      refine hq.trans ((mul_le_mul_of_nonneg_left hv hc.le).trans ?_)
      exact le_of_eq (by ring)
    unfold g
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
    exact (mul_le_mul_of_nonneg_left hlog vonMangoldt_nonneg).trans (le_of_eq (by ring))
  have total (m : ℕ) :
      ∑ i ∈ range m, a (i+t) ≤ 2*C * ∑ k ∈ Ico T (2^(m+t)), g k := by
    induction m with
    | zero =>
      rw [sum_range_zero]
      apply mul_nonneg (by positivity)
      refine sum_nonneg fun k _ => div_nonneg vonMangoldt_nonneg ?_
      by_cases hx : x k = 0
      · simp [hx]
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ x k by omega))
    | succ m ih =>
      have hx : 2^(m+t) ≤ 2^(m+t+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [sum_range_succ, show m+1+t = m+t+1 by omega, ← sum_Ico_consecutive g (large (m+t) (by omega)).1 hx, mul_add]
      exact add_le_add ih (step _ (by omega))
  apply hd
  apply (summable_nat_add_iff t).mp
  refine summable_of_sum_range_le (c := 2*C*B) ?_ ?_
  · intro i
    exact div_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg) (by positivity)
  · intro m
    exact (total m).trans (mul_le_mul_of_nonneg_left (bad _) (by positivity))
