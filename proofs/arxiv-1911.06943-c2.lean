import OMAStatements.S_arxiv_1911_06943_c2
import Mathlib

namespace P191106943

open OMA.S_arxiv_1911_06943_c2

theorem overlap_mem (N : ℕ) (u v : Spin N) : overlap u v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold overlap
  have hu : 0 ≤ dot u u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hv : 0 ≤ dot v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have cs : dot u v ^ 2 ≤ dot u u * dot v v := by
    unfold dot
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    simpa [sq] using this
  have hle : |dot u v| ≤ Real.sqrt (dot u u) * Real.sqrt (dot v v) := by
    rw [← Real.sqrt_mul hu]
    exact Real.abs_le_sqrt cs
  refine ⟨div_nonneg (abs_nonneg _) (by positivity), ?_⟩
  exact div_le_one_of_le₀ hle (by positivity)

theorem energy_interp (N p : ℕ) (A B : Tensor N p) (t : ℝ) (u : Spin N) :
    energy (interpolate A B t) u = Real.sqrt (1 - t) * energy A u + Real.sqrt t * energy B u := by
  unfold energy interpolate
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem energy_smul (N p : ℕ) (A : Tensor N p) (c : ℝ) (u : Spin N) :
    energy A (c • u) = c ^ p * energy A u := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

theorem dot_binary (N : ℕ) (u : Spin N) (hu : u ∈ binaryCube N) : dot u u = N := by
  unfold dot
  have : ∀ i, u i * u i = 1 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> norm_num
  simp [this]

end P191106943

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_06943_c2.main :=
  ⟨P191106943.overlap_mem, P191106943.energy_interp, P191106943.energy_smul, P191106943.dot_binary⟩
