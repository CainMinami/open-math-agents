import OMAStatements.S_arxiv_1804_05479_c2
import Mathlib

namespace W01C

open OMA.S_arxiv_1804_05479_c2

theorem den_pos {N : ℕ} (p0 : Fin N → ℝ) (μ : ℝ) (y s : Fin N → ℝ) (hN : 0 < N)
    (hp : ∀ i, 0 < p0 i) : 0 < ∑ j, p0 j * Real.exp (logLik μ y s j) := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.sum_pos (fun j _ => mul_pos (hp j) (Real.exp_pos _)) Finset.univ_nonempty

end W01C

open OMA.S_arxiv_1804_05479_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N p0 μ y s hN hp
    have hd := W01C.den_pos p0 μ y s hN hp
    refine ⟨fun i => div_pos (mul_pos (hp i) (Real.exp_pos _)) hd, ?_⟩
    unfold posterior
    rw [← Finset.sum_div, div_self hd.ne']
  · intro N c μ y s hc
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    have hd := W01C.den_pos (fun _ => c) μ y s hN (fun _ => hc)
    have hd1 := W01C.den_pos (fun _ => (1 : ℝ)) μ y s hN (fun _ => one_pos)
    refine ⟨?_, ?_⟩
    · intro i
      unfold posterior
      simp only [one_mul]
      rw [← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']
    · intro i j
      unfold posterior
      rw [div_le_div_iff_of_pos_right hd, mul_le_mul_iff_right₀ hc, Real.exp_le_exp]
  · refine ⟨![1, 3], 1, ![1, 0], ![0, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · simp [logLik]
    · unfold posterior
      have hd : 0 < ∑ j, (![1, 3] : Fin 2 → ℝ) j * Real.exp (logLik 1 ![1, 0] ![0, 0] j) :=
        W01C.den_pos _ _ _ _ (by norm_num) (fun i => by fin_cases i <;> simp)
      rw [div_lt_div_iff_of_pos_right hd]
      simp [logLik]
      have h := Real.exp_one_lt_d9
      linarith
