import OMAReductions.R_OeisA229969_conjecture_5b_R2
-- Step OeisA229969.conjecture_5b.R2.H1: hypothesis H1 of reduction OeisA229969.conjecture_5b.R2
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, n > 2 → n ≠ 16 → n ≤ 5004 →     ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧       x ∈ ({1, 2, 6} : Finset ℕ) ∧       (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime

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
theorem OMA.solution : OMA.R_OeisA229969_conjecture_5b_R2.H1 := fun n h1 h16 h2 => by
  have T : ∀ b < 11, fo (fun F => (List.range' (3 + 500 * b) 500).all (fo fun n =>
      Nat.beq n 16 || (List.range 447).any fun y => Nat.blt 0 y && [1, 2, 6].any fun x =>
        Nat.blt (x + y) n && t F 1569 (x * y + 1) && t F 1569 (x * (n - x - y) + 1) &&
          t F 1569 (y * (n - x - y) + 1))) (Nat.factorial 1569) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((n - 3) / 500) (by omega))) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.mem_range] at T
  rcases T with T | ⟨y, -, h3, x, hx, ⟨⟨h4, h5⟩, h6⟩, h7⟩
  · exact absurd T h16
  · exact ⟨x, y, n - x - y, (by simp at hx; omega), h3, by omega, by omega, by simpa using hx,
      tp _ _ h5, tp _ _ h6, tp _ _ h7⟩
