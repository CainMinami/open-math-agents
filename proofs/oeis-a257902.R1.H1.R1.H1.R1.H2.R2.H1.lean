import OMAReductions.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R2
import Mathlib

open OMA.S_oeis_a257902 OMA.R_oeis_a257902_R1 Finset

namespace KimberlingMeasure

/-- If z has not occurred, every step of size at least z is blocked
at its translate by a strictly earlier position. -/
lemma blocked {z : ℤ} (hz : 0 < z) {N i : ℕ}
    (miss : ∀ j ≤ N, y 0 0 j ≠ z) (hi : i < N)
    (hy : z ≤ y 0 0 (i+1)) : ∃ j ≤ i, x 0 0 j = x 0 0 i + z := by
  have hx : 0 ≤ x 0 0 i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact (x_pos 0 0 i).le
  by_contra! h
  have hle := (spec 0 0 i).2 z (by omega) (fun j hj => miss j (by omega)) h
  exact miss (i+1) hi (le_antisymm hle hy)

/-- Translate every sufficiently large step and count its starting
point with an arbitrary nonnegative weight. Injectivity ensures that
the same earlier position is never charged twice. -/
theorem weighted (z : ℤ) (hz : 0 < z) (N : ℕ)
    (miss : ∀ j ≤ N, y 0 0 j ≠ z) (W : ℤ → ℕ) :
    (∑ i ∈ (range N).filter (fun i => z ≤ y 0 0 (i+1)), W (x 0 0 i + z)) ≤
    ∑ j ∈ range N, W (x 0 0 j) := by
  let A := (range N).filter (fun i => z ≤ y 0 0 (i+1))
  have hsub : A.image (fun i => x 0 0 i + z) ⊆ (range N).image (x 0 0) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨hin,hiy⟩ := mem_filter.mp hi
    obtain ⟨j,hj,he⟩ := blocked hz miss (mem_range.mp hin) hiy
    exact mem_image.mpr ⟨j, mem_range.mpr (lt_of_le_of_lt hj (mem_range.mp hin)), he⟩
  have hinj : Function.Injective (fun i => x 0 0 i + z) :=
    fun _ _ he => x_inj 0 0 (add_right_cancel he)
  have hsum := sum_le_sum_of_subset (f := W) hsub
  rw [sum_image hinj.injOn, sum_image (x_inj 0 0).injOn] at hsum
  exact hsum

end KimberlingMeasure

theorem OMA.solution : OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R2.H1 :=
  KimberlingMeasure.weighted

