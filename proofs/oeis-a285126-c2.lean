import OMAStatements.S_oeis_a285126_c2

open OMA.S_oeis_a285126_c2

private noncomputable def err (r : ℝ) (w : List Bool) : ℝ :=
  (w.count false : ℝ) * r - w.length

private theorem add_err (r : ℝ) (u v : List Bool) :
    err r (u ++ v) = err r u + err r v := by
  simp only [err, List.count_append, List.length_append, Nat.cast_add]
  ring

private theorem endsZero (k : ℕ) : ∃ u, block k false = u ++ [false] := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    simp only [block, hu]
    exact ⟨_, (List.append_assoc _ u [false]).symm⟩

private theorem large (r : ℝ) (hr : 13903 / 10000 ≤ r) (B : ℝ) :
    ∃ n i : ℕ, 1 ≤ n ∧ Position n i ∧ B < |n * r - i| := by
  by_contra! h
  let d := fun k => err r (block k false)
  have bound (k : ℕ) : |d k| ≤ B := by
    obtain ⟨u, hu⟩ := endsZero k
    unfold d err
    rw [hu]
    exact h _ _ (by simp [List.count_append]) ⟨k, u, [], by simp [hu], rfl, rfl⟩
  have recD (k : ℕ) : d (k+2) = 9 * d (k+1) - 16 * d k := by
    unfold d
    simp only [block, add_err]
    ring
  have base : d 0 = r - 1 := by simp [d, err, block]
  have shrink (m : ℕ) (k : ℕ) : |d k| ≤ B - (m : ℝ) / 10 := by
    induction m generalizing k with
    | zero => simpa using bound k
    | succ m ih =>
      have h0 := le_trans (le_abs_self _) (ih 0)
      have h1 := abs_le.mp (ih (k+1))
      have h2 := abs_le.mp (ih (k+2))
      rw [Nat.cast_succ]
      apply abs_le.mpr
      constructor <;> linarith [recD k]
  obtain ⟨m, hm⟩ := exists_nat_gt (10 * B)
  linarith [shrink m 0, abs_nonneg (d 0)]

theorem OMA.solution : type_of% @OMA.S_oeis_a285126_c2.main := by
  refine ⟨?_, fun r hr _ B => large r hr B⟩
  rintro ⟨r, hr, _, h⟩
  obtain ⟨n, i, hn, hi, hb⟩ := large r hr 1
  obtain ⟨hp, hl⟩ := h n i hn hi
  rw [abs_of_pos hp] at hb
  exact (lt_asymm hb hl)
