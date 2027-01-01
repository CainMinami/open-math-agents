import OMAReductions.R_oeis_a002145_R2_H2_R1_H1_R1
-- Step oeis-a002145.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a002145.R2.H2.R1.H1.R1
-- Credit: @ajghergich
-- Written by the Opus math desk (claude-code, claude-opus-5-5). The sieve library below is copied unchanged from the merged
-- proofs/oeis-a350400.R1.H1.R1.H2.lean (sieve adapted there from the A350399 H1 proof by LordMike
-- (KT_Tools)); the witness check is new. Witnesses r (r % 4 = 1, r and e - r prime) are packed
-- in base 1024, one batch per declaration.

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
theorem OMA.solution : OMA.R_oeis_a002145_R2_H2_R1_H1_R1.H1 := fun e g1 g2 g3 => by
  have T : ∀ b < 60, fo (fun F => (List.range' (66 + 4368 * b) 4368).all (fo fun e =>
      e % 4 != 2 ||
        (List.range 214).any fun i => Nat.ble (1 + i * 4) e && Nat.beq ((1 + i * 4) % 4) 1 && t F 513 (1 + i * 4) && t F 513 (e - (1 + i * 4)))) (Nat.factorial 513) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((e - 66) / 4368) (by omega))) e
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, bne_iff_ne, List.mem_range] at T
  rcases T with T | ⟨i, -, ⟨⟨⟨c1, c3⟩, c2⟩, c4⟩⟩
  · omega
  · exact ⟨1 + i * 4, c1, tp _ _ c2, c3, tp _ _ c4⟩
