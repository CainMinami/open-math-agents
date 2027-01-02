import OMAReductions.R_mo_515744_R1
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
theorem OMA.solution : OMA.R_mo_515744_R1.H1 := fun p hp h1 h2 => by
  have T : ∀ b < 60, (List.range' (3 + 500 * b) 500).all (fun p =>
      p % 2 == 0 || (List.range 398).any fun b =>
        t 174 b && t 174 ((p + b) / 2) && (p + b) % 2 == 0 && b != (p + b) / 2) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((p - 3) / 500) (by omega)) p
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range, bne_iff_ne] at T
  rcases T with T | ⟨b, -, ⟨⟨h3, h4⟩, h5⟩, h6⟩
  · exact absurd T (by have := hp.eq_two_or_odd; omega)
  · exact ⟨(p + b) / 2, b, tp _ _ h4, tp _ _ h3, h6.symm, by omega⟩
