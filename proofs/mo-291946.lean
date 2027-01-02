import OMAStatements.S_mo_291946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  have hsum_all : ∑ i ∈ Finset.range (2 * z + 1), (2 * z).choose i = 2 ^ (2 * z) :=
    Nat.sum_range_choose (2 * z)
  have hpart1 :
      ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) =
        ∑ i ∈ Finset.range z, (2 * z).choose i := by
    refine Finset.sum_bij (fun k _ => z - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨z - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hpart2 :
      ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) =
        ∑ j ∈ Finset.Icc (z + 1) (2 * z), (2 * z).choose j := by
    refine Finset.sum_bij (fun k _ => z + k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - z, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← Nat.choose_symm (by omega : z - k ≤ 2 * z)]
      congr 1
      omega
  have hsplit : Finset.range (2 * z + 1) =
      Finset.range z ∪ (insert z (Finset.Icc (z + 1) (2 * z))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint (Finset.range z) (insert z (Finset.Icc (z + 1) (2 * z))) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hi1 hi2
    omega
  have hz_not : z ∉ Finset.Icc (z + 1) (2 * z) := by simp
  have hnat : 2 * (∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k)) + (2 * z).choose z = 4 ^ z := by
    have h4 : 2 ^ (2 * z) = 4 ^ z := by rw [pow_mul]; norm_num
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hz_not, ← hpart1, ← hpart2, h4] at hsum_all
    omega
  have hq : (2 : ℚ) * (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) +
      ((2 * z).choose z : ℚ) = (4 : ℚ) ^ z := by
    exact_mod_cast hnat
  linarith
