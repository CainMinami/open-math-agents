import OMAReductions.R_oeis_a280134_R1
-- Credit: @LordMike

def t (F B : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => Nat.blt 0 k && Nat.blt k.succ ((B + 1) ^ 2) &&
    Nat.beq (Nat.gcd k.succ (bif Nat.blt k B then k.factorial else F)) 1

theorem tp (B m : ℕ) (h : t B.factorial B m = true) : m.Prime := by
  cases m with
  | zero => exact absurd h (by simp [t])
  | succ k =>
    simp only [t, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.succ_eq_add_one] at h
    obtain ⟨⟨h1, h2⟩, g⟩ := h
    have := Nat.sqrt_lt'.2 h2
    have := Nat.sqrt_lt_self (show 1 < k + 1 by omega)
    refine Nat.prime_def_le_sqrt.2 ⟨by omega, fun d d2 hd hdv => ?_⟩
    have e : ∃ j, d ≤ j ∧ Nat.gcd (k + 1) j.factorial = 1 := by
      cases q : Nat.blt k B <;> rw [q] at g
      · exact ⟨B, by omega, g⟩
      · exact ⟨k, by omega, g⟩
    obtain ⟨j, hj, g⟩ := e
    have := Nat.dvd_gcd hdv (Nat.dvd_factorial (by omega) hj)
    rw [g, Nat.dvd_one] at this
    omega

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a280134_R1.H1 := fun n g1 g2 => by
  have T : ∀ b < 8, fo (fun F => (List.range' (11 + 3749 * b) 3749).all (fo fun n =>
      (List.range 152).any fun k => Nat.blt k n && Nat.ble (4 * k + 3) n && t F 347 (4 * k + 3) && t F 347 (4 * (n - k - 1) + 3))) (Nat.factorial 347) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((n - 11) / 3749) (by omega))) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.mem_range] at T
  obtain ⟨k, -, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩⟩ := T
  exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 c1, c2, tp _ _ c3, tp _ _ c4⟩⟩
