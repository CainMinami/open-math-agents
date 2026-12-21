import OMAReductions.R_oeis_a127356_R2
-- Credit: @LordMike

def t (B m : ℕ) : Bool :=
  decide (1 < m) && decide (m < (B + 1) ^ 2) && Nat.gcd m (min (m - 1) B).factorial == 1

theorem tp (B m : ℕ) (h : t B m = true) : m.Prime := by
  simp only [t, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, g⟩ := h
  exact Nat.prime_def_le_sqrt.2 ⟨h1, fun d d2 hd hdv => by
    have := Nat.sqrt_lt'.2 h2
    have := Nat.sqrt_lt_self h1
    have := Nat.dvd_gcd hdv (Nat.dvd_factorial (by omega) (by omega : d ≤ min (m - 1) B))
    rw [g, Nat.dvd_one] at this
    omega⟩

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a127356_R2.H1 := fun p hp h2 => by
  have := hp.pos
  have T : ∀ b < 70, (List.range' (1 + 500 * b) 500).all (fun p =>
      (List.range 211).any fun k => decide (0 < k) && t 282 (k ^ 2 + p)) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((p - 1) / 500) (by omega)) p
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at T
  obtain ⟨k, -, h3, h4⟩ := T
  exact ⟨k, h3, tp _ _ h4⟩
