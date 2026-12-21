import OMAReductions.R_oeis_a077028_R1_H2_R1
-- Step oeis-a077028.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a077028.R1.H2.R1
-- Credit: @gwr0-0
-- H1 := ∀ n : ℕ, n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 → 999 < n → n ≤ 1499 →
--         ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)
-- Certificate: one witness k per n in [1000,1499], in increasing order, so that a kernel
-- computation (norm_num) checks k ≤ n and the primality of k*(n-k)+1 (all primes ≤ 79 561).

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
theorem OMA.solution : OMA.R_oeis_a077028_R1_H2_R1.H1 := fun n g1 g2 g3 g4 g5 g6 g7 => by
  have T : ∀ b < 1, fo (fun F => (List.range' (1000 + 500 * b) 500).all (fo fun n =>
      Nat.beq n 0 ||
        Nat.beq n 1 ||
        Nat.beq n 6 ||
        Nat.beq n 30 ||
        Nat.beq n 54 ||
        (List.range 61).any fun k => Nat.ble k n && t F 283 (k * (n - k) + 1))) (Nat.factorial 283) = true := by
    intro b hb
    interval_cases b
    decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((n - 1000) / 500) (by omega))) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.mem_range] at T
  rcases T with ((((T | T) | T) | T) | T) | ⟨k, -, ⟨c1, c2⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨k, c1, tp _ _ c2⟩
