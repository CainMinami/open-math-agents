import OMAStatements.S_mo_251276_c2
import Mathlib

namespace MO251276C2

open Filter Topology

theorem partial_sum (a k : ℕ) (hk : 0 < k) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / (((n : ℝ) + 1 + a) * ((n : ℝ) + 1 + a + k)) =
      ((∑ j ∈ Finset.range k, 1 / ((a : ℝ) + j + 1)) -
        ∑ j ∈ Finset.range k, 1 / ((N : ℝ) + a + j + 1)) / k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have key : ∑ j ∈ Finset.range k, 1 / (((N + 1 : ℕ) : ℝ) + a + j + 1) =
        ∑ j ∈ Finset.range k, 1 / ((N : ℝ) + a + j + 1) + 1 / ((N : ℝ) + a + k + 1)
          - 1 / ((N : ℝ) + a + 0 + 1) := by
      have h1 := Finset.sum_range_succ' (fun j : ℕ => 1 / ((N : ℝ) + a + j + 1)) k
      have h2 := Finset.sum_range_succ (fun j : ℕ => 1 / ((N : ℝ) + a + j + 1)) k
      have h3 : ∑ j ∈ Finset.range k, 1 / (((N + 1 : ℕ) : ℝ) + a + j + 1) =
          ∑ j ∈ Finset.range k, 1 / ((N : ℝ) + a + ((j + 1 : ℕ) : ℝ) + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        push_cast; ring_nf
      rw [h3]
      simp only [Nat.cast_zero] at h1 ⊢
      linarith
    rw [key]
    have hA : (N : ℝ) + 1 + a ≠ 0 := by positivity
    have hB : (N : ℝ) + 1 + a + k ≠ 0 := by positivity
    have hA' : (N : ℝ) + a + 0 + 1 = (N : ℝ) + 1 + a := by ring
    have hB' : (N : ℝ) + a + k + 1 = (N : ℝ) + 1 + a + k := by ring
    rw [hA', hB']
    field_simp
    ring

theorem tail_tendsto (a k : ℕ) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range k, 1 / ((N : ℝ) + a + j + 1)) atTop (𝓝 0) := by
  have : (0 : ℝ) = ∑ j ∈ Finset.range k, (0 : ℝ) := by simp
  rw [this]
  apply tendsto_finsetSum
  intro j _
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat (a + j))
  refine h.congr (fun N => ?_)
  simp only [Function.comp]
  push_cast
  ring_nf

end MO251276C2

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_251276_c2.main := by
  intro a k hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hnn : ∀ n : ℕ, 0 ≤ 1 / (((n : ℝ) + 1 + a) * ((n : ℝ) + 1 + a + k)) := fun n => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hv : ((((∑ j ∈ Finset.range k, (1 : ℚ) / ((a : ℚ) + j + 1)) / k : ℚ)) : ℝ) =
      ((∑ j ∈ Finset.range k, 1 / ((a : ℝ) + j + 1)) - 0) / k := by
    push_cast; ring
  rw [hv]
  simp_rw [MO251276C2.partial_sum a k hk]
  exact ((tendsto_const_nhds.sub (MO251276C2.tail_tendsto a k)).div_const _)
