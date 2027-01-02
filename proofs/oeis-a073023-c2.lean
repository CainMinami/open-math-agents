import OMAStatements.S_oeis_a073023_c2

open OMA.S_oeis_a073023_c2


/- https://oeis.org/A073023/b073023.txt 中的全部公开项。 -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem published :
    ((List.range 88).map fun i => a (i + 1)) =
    [1, 1, 2, 2, 3, 2, 5, 2, 4, 3, 7, 2, 8, 2, 6, 5, 7, 2, 11, 2, 8, 5, 11, 2, 12, 3, 9, 4, 14, 2, 18, 2, 7, 6, 12, 5, 16, 2, 10, 6, 19, 2, 22, 2, 9, 9, 16, 2, 19, 3, 13, 6, 18, 2, 20, 5, 14, 7, 21, 2, 28, 2, 10, 9, 17, 5, 29, 2, 17, 6, 31, 2, 23, 2, 10, 9, 23, 5, 32, 2, 16, 5, 26, 2, 28, 6, 14, 9] := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem total : partialSum 102 = 1025 := by
  unfold partialSum
  rw [show List.range 102 = List.range 88 ++ List.range' 88 14 by decide,
    List.map_append, published]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073023_c2.main) := by
  intro h
  have h₁ := h 102 (by decide)
  rw [total] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  have h₂ := pow_lt_pow_left₀ h₁ (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 102),
    show (3 : ℝ) / 2 * ↑(2 : ℕ) = ↑(3 : ℕ) by norm_num,
    Real.rpow_natCast] at h₂
  norm_num at h₂
