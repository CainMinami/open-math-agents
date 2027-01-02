import OMAStatements.S_mo_77434_c2
import Mathlib

namespace X6_77434

open Matrix OMA.S_mo_77434_c2

theorem rot (a b d : ℝ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ (c ^ 2 - s ^ 2) * b + c * s * (d - a) = 0 := by
  by_cases hb : b = 0
  · exact ⟨1, 0, by norm_num, by simp [hb]⟩
  set r := Real.sqrt ((d - a) ^ 2 + 4 * b ^ 2)
  have hr : r ^ 2 = (d - a) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  set t := ((d - a) + r) / (2 * b)
  have ht : b * t ^ 2 - (d - a) * t - b = 0 := by
    simp only [t]; field_simp; linear_combination hr
  have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
  set w := Real.sqrt (1 + t ^ 2)
  have hw : w ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hp.le
  have hw0 : w ≠ 0 := by positivity
  refine ⟨1 / w, t / w, ?_, ?_⟩
  · field_simp; linear_combination hw.symm
  · field_simp; linear_combination -ht

theorem entries (A : Matrix (Fin 4) (Fin 4) ℝ) (c s u v : ℝ) :
    stage A c s u v 0 1 = c * (A 0 0 * -s + A 0 1 * c) + s * (A 1 0 * -s + A 1 1 * c) ∧
    stage A c s u v 2 3 = u * (A 2 2 * -v + A 2 3 * u) + v * (A 3 2 * -v + A 3 3 * u) := by
  simp [stage, Q, Matrix.mul_apply, Fin.sum_univ_four]
  constructor <;> ring

end X6_77434

open X6_77434 Matrix OMA.S_mo_77434_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_77434_c2.main := by
  have key : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.IsSymm → ∀ c s u v : ℝ, Admissible A c s u v →
      off (stage A c s u v) = off A - 2 * (A 0 1 ^ 2 + A 2 3 ^ 2) := by
    intro A hA c s u v ⟨hc, hu, h1, h2⟩
    have sy : ∀ i j, A j i = A i j := fun i j => hA.apply i j
    rw [(entries A c s u v).1] at h1
    rw [(entries A c s u v).2] at h2
    simp only [off, stage, Q, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply] at h1 h2 ⊢
    simp [sy 0 1, sy 0 2, sy 0 3, sy 1 2, sy 1 3, sy 2 3] at h1 h2 ⊢
    linear_combination
      2 * ((c ^ 2 - s ^ 2) * A 0 1 + c * s * (A 1 1 - A 0 0)) * h1 +
      2 * ((u ^ 2 - v ^ 2) * A 2 3 + u * v * (A 3 3 - A 2 2)) * h2 +
      2 * (A 0 2 ^ 2 + A 0 3 ^ 2 + A 1 2 ^ 2 + A 1 3 ^ 2) * (u ^ 2 + v ^ 2) * hc +
      2 * (A 0 2 ^ 2 + A 0 3 ^ 2 + A 1 2 ^ 2 + A 1 3 ^ 2) * hu
  refine ⟨?_, key, ?_⟩
  · intro A hA
    have sy : ∀ i j, A j i = A i j := fun i j => hA.apply i j
    obtain ⟨c, s, hc, h1⟩ := rot (A 0 0) (A 0 1) (A 1 1)
    obtain ⟨u, v, hu, h2⟩ := rot (A 2 2) (A 2 3) (A 3 3)
    refine ⟨c, s, u, v, hc, hu, ?_, ?_⟩
    · rw [(entries A c s u v).1, sy 0 1]; linear_combination h1
    · rw [(entries A c s u v).2, sy 2 3]; linear_combination h2
  · refine ⟨!![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0], ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp [off, Fin.sum_univ_four]
    · intro c s u v h
      rw [key _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl) c s u v h]
      simp
