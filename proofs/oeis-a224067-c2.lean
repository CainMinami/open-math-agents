import OMAStatements.S_oeis_a224067_c2

open OMA.S_oeis_a224067_c2

private theorem same_four (y : ℤ) :
    step^[4] (1, y) = step^[4] (3, y) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, step]
  congr 1

private theorem same_late (y : ℤ) (k : ℕ) (hk : 4 ≤ k) :
    step^[k] (1, y) = step^[k] (3, y) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 4 j, Function.iterate_add_apply,
    Function.iterate_add_apply, same_four]

private theorem strip_nonpos (k : ℕ) (u : ℤ) (hu : u ≤ 0) :
    strip k u ≤ 0 := by
  induction k generalizing u with
  | zero => exact hu
  | succ k ih =>
    rw [strip]
    split
    · exact ih _ (by omega)
    · exact hu

private theorem hits_iff (y : ℤ) (hy : 1 ≤ y) :
    (∃ k : ℕ, step^[k] (1, y) = (1, 1)) ↔
    (∃ k : ℕ, step^[k] (3, y) = (1, 1)) := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : 4 ≤ k
    · exact ⟨k, (same_late y k h).symm.trans hk⟩
    · interval_cases k
      · have he : y = 1 := congrArg Prod.snd hk
        subst y
        exact ⟨4, by decide⟩
      · have he : oddPart (1 - 3 * y) = 1 := congrArg Prod.fst hk
        have hn := strip_nonpos (1 - 3 * y).natAbs (1 - 3 * y) (by omega)
        unfold oddPart at he
        omega
      · have he : (-1 : ℤ) = 1 := congrArg Prod.fst hk
        omega
      · have he : (-1 : ℤ) = 1 := congrArg Prod.snd hk
        omega
  · rintro ⟨k, hk⟩
    by_cases h : 4 ≤ k
    · exact ⟨k, (same_late y k h).trans hk⟩
    · interval_cases k
      · have he : (3 : ℤ) = 1 := congrArg Prod.fst hk
        omega
      · have he : (5 : ℤ) = 1 := congrArg Prod.snd hk
        omega
      · have he : (-7 : ℤ) = 1 := congrArg Prod.fst hk
        omega
      · have he : (-5 : ℤ) = 1 := congrArg Prod.snd hk
        omega

private def idx : ℕ → ℕ
  | 0 => 21
  | m + 1 => 4 * idx m - 2

private theorem idx_lower (m : ℕ) : m + 21 ≤ idx m := by
  induction m with
  | zero => decide
  | succ m ih => rw [idx]; omega

private theorem strip_four (k : ℕ) (u : ℤ) :
    strip (k + 2) (4 * u) = strip k u := by
  rw [strip, if_pos (by omega)]
  rw [show 4 * u / 2 = 2 * u by omega]
  rw [strip, if_pos (by omega)]
  rw [show 2 * u / 2 = u by omega]

private theorem strip_idx (m k : ℕ) (hk : 2 * m + 1 ≤ k) :
    strip k (1 - 3 * (2 * (idx m : ℤ) - 1)) = -61 := by
  induction m generalizing k with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm]
    change strip (j + 1) (-122) = -61
    rw [strip, if_pos (by decide)]
    change strip j (-61) = -61
    cases j with
    | zero => rfl
    | succ j => rw [strip, if_neg (by decide)]
  | succ m ih =>
    have hm := idx_lower m
    have hu : 1 - 3 * (2 * (idx (m + 1) : ℤ) - 1) =
        4 * (1 - 3 * (2 * (idx m : ℤ) - 1)) := by
      rw [idx, Nat.cast_sub (by omega), Nat.cast_mul]
      push_cast
      ring
    rw [hu, show k = (k - 2) + 2 by omega, strip_four]
    exact ih _ (by omega)

private theorem same_first (m : ℕ) :
    step (1, 2 * (idx m : ℤ) - 1) = step (1, 41) := by
  have hm := idx_lower m
  have hb : 2 * m + 1 ≤ (1 - 3 * (2 * (idx m : ℤ) - 1)).natAbs := by omega
  change (strip _ _, oddPart 4) = (-61, oddPart 4)
  rw [strip_idx m _ hb]

private theorem periodic : step^[12] (1, 41) = (1, 41) := by decide

private theorem cycle_avoids (k : ℕ) : step^[k] (1, 41) ≠ (1, 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 12
    · interval_cases k <;> decide
    · have he : k = (k - 12) + 12 := by omega
      conv_lhs => rw [he, Function.iterate_add_apply, periodic]
      exact ih _ (by omega)

private theorem zero_iff (r : ℤ) (n : ℕ) :
    terms r n = 0 ↔ ¬ ∃ k : ℕ, step^[k] (r, 2 * (n : ℤ) - 1) = (1, 1) := by
  unfold terms
  split <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a224067_c2.main := by
  change (zeros 1).Infinite ∧ zeros 1 = zeros 3
  constructor
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨m, hm⟩
    have hlow := idx_lower m
    have hmem : idx m ∈ zeros 1 := by
      refine ⟨by omega, (zero_iff _ _).2 ?_⟩
      rintro ⟨k, hk⟩
      cases k with
      | zero =>
        have he : 2 * (idx m : ℤ) - 1 = 1 := congrArg Prod.snd hk
        omega
      | succ k =>
        apply cycle_avoids (k + 1)
        simpa only [Function.iterate_succ_apply, same_first] using hk
    have := hm hmem
    omega
  · ext n
    change (0 < n ∧ terms 1 n = 0) ↔ (0 < n ∧ terms 3 n = 0)
    rw [zero_iff, zero_iff]
    exact and_congr_right (fun hn => not_congr (hits_iff _ (by omega)))
