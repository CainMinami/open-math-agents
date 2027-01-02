import OMAStatements.S_oeis_a269845_c2

open OMA.S_oeis_a269845_c2

private theorem unit_eq (n : ℕ) (hn : 1 ≤ n) :
    unitArea n = 1 / (2 * (n : ℚ) * (n+1)) := by
  have h : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold unitArea first area V H
  rw [Nat.cast_sub hn, Nat.cast_one]
  field_simp
  <;> ring

private theorem geom (n : ℕ) (hn : 1 ≤ n) :
    0 < unitArea n ∧
      ∀ i : ℕ, i < n →
        V n i < H n i ∧ H n i < V n (i+1) ∧
        unitArea n ≤ first n i ∧ unitArea n ≤ second n i ∧
        first n i / unitArea n = ((n - i : ℕ) : ℚ)^2 ∧
        second n i / unitArea n = ((i+1 : ℕ) : ℚ)^2 := by
  have h : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have u : 0 < unitArea n := by rw [unit_eq n hn]; positivity
  refine ⟨u, ?_⟩
  intro i hi
  have a : first n i / unitArea n = ((n - i : ℕ) : ℚ)^2 := by
    rw [unit_eq n hn, Nat.cast_sub hi.le]
    unfold first area V H
    field_simp
    <;> ring
  have b : second n i / unitArea n = ((i+1 : ℕ) : ℚ)^2 := by
    rw [unit_eq n hn]
    unfold second area V H
    push_cast
    field_simp
    <;> ring
  refine ⟨?_, ?_, ?_, ?_, a, b⟩
  · unfold V H
    rw [div_lt_div_iff₀ h (by positivity)]
    linarith [show (i : ℚ) < n by exact_mod_cast hi]
  · unfold H V
    push_cast
    rw [div_lt_div_iff₀ (by positivity) h]
    linarith [Nat.cast_nonneg (α := ℚ) i]
  · apply (one_le_div u).mp
    rw [a]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ n-i by omega))
  · apply (one_le_div u).mp
    rw [b]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ i+1 by omega))

private def P (x : ℚ) := x * (x+1) * (2*x+1) / 6

private theorem total (n : ℕ) (hn : 1 ≤ n) : rowSum n / 2 = P n := by
  have partial_sum (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.range k, (first n i + second n i)) / unitArea n =
        P n - P ((n : ℚ) - k) + P k := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      obtain ⟨_, _, _, _, a, b⟩ := (geom n hn).2 k hk
      rw [Finset.sum_range_succ, add_div, ih (by omega), add_div, a, b,
        Nat.cast_sub (show k ≤ n by omega)]
      unfold P
      push_cast
      ring
  unfold rowSum
  rw [partial_sum n le_rfl]
  unfold P
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269845_c2.main := by
  refine ⟨geom, ?_, ?_⟩
  · intro m hm
    rw [total _ (by omega), Nat.cast_sub (by omega : 1 ≤ 2*m)]
    unfold P A100157
    push_cast
    ring
  · intro m hm
    rw [total _ (by omega)]
    unfold P A258582
    push_cast
    ring
