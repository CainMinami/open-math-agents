import OMAReductions.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1
-- Step oeis-a196660.R1.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a196660.R1.H2.R2.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 1151 < n → n ≤ 5151 → Even n → (4 ∣ n ∨ n ≤ 2002) → ¬ Nat.Prime (n - 1) →     ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n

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
theorem OMA.solution : OMA.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1.H1 := fun n g1 g2 g3 g4 g5 => by
  have := Nat.even_iff.1 g3
  have T : ∀ b < 8, fo (fun F => (List.range' (1152 + 500 * b) 500).all (fo fun n =>
      Nat.beq (n % 2) 1 ||
        decide (¬((4 ∣ n) ∨ (n ≤ 2002))) ||
        t F 307 (n - 1) ||
        (List.range 26).any fun i => Nat.beq ((i * n - 1 + 1) % n) 0 && Nat.blt (i * n - 1) (n * n) && t F 307 (i * n - 1))) (Nat.factorial 307) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((n - 1152) / 500) (by omega))) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, decide_eq_true_eq, List.mem_range] at T
  rcases T with ((T | T) | T) | ⟨i, -, ⟨⟨c2, c3⟩, c1⟩⟩
  · omega
  · exact absurd g4 T
  · exact absurd (tp _ _ T) g5
  · exact ⟨i * n - 1, tp _ _ c1, Nat.dvd_of_mod_eq_zero c2, c3⟩
