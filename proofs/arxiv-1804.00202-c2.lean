import OMAStatements.S_arxiv_1804_00202_c2
import Mathlib

namespace P180400202

open OMA.S_arxiv_1804_00202_c2

/-- Summability of (n + 1)^p. -/
theorem shifted (p : ℝ) : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) ↔ p < -1 := by
  rw [← Real.summable_nat_rpow (p := p)]
  have := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) 1
  simp only [Nat.cast_add, Nat.cast_one] at this
  exact this

theorem ratio (α β : ℝ) (n : ℕ) :
    c α β n / lam β n = ((n : ℝ) + 1) ^ (-(1 + (α - 1) * β)) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold c lam
  rw [← Real.rpow_sub hpos]
  congr 1
  ring

end P180400202

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_00202_c2.main := by
  intro α β hα hβ
  refine ⟨?_, ?_⟩
  · exact (P180400202.shifted _).mpr (by nlinarith)
  · simp only [P180400202.ratio]
    rw [P180400202.shifted]
    constructor
    · intro h
      by_contra h'
      rw [not_lt] at h'
      nlinarith
    · intro h
      nlinarith
