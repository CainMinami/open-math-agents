import OMAReductions.R_oeis_a338096_R1
-- Step oeis-a338096.R1.H1: hypothesis H1 of reduction oeis-a338096.R1
-- Credit: @muhuuh

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

def s1 (n r : ℕ) : ℕ := (r + n / r) / 2

def sr (n : ℕ) : ℕ := s1 n (s1 n (s1 n (s1 n (s1 n (s1 n (s1 n (s1 n 21)))))))

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a338096_R1.H1 := fun n g1 => by
  have T : ∀ b < 4, (List.range' (0 + 51 * b) 51).all (fo fun n =>
      (List.range 20).any fun y => Nat.ble (y ^ 2) (2 * n + 1) && (List.range 20).any fun z => Nat.ble (y ^ 2 + z ^ 2) (2 * n + 1) && (List.range 20).any fun u => Nat.ble (2 * y + 3 * z) (2 ^ (1 + u)) && Nat.ble (2 * y) (2 ^ (1 + u)) && Nat.ble ((2 ^ (1 + u) - (2 * y + 3 * z)) ^ 2 + y ^ 2 + z ^ 2) (2 * n + 1) && Nat.beq (2 * n + 1) ((2 ^ (1 + u) - (2 * y + 3 * z)) ^ 2 + y ^ 2 + z ^ 2 + (sr (2 * n + 1 - ((2 ^ (1 + u) - (2 * y + 3 * z)) ^ 2 + y ^ 2 + z ^ 2))) ^ 2)) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((n - 0) / 51) (by omega)) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.mem_range] at T
  obtain ⟨y, -, ⟨-, ⟨z, -, ⟨-, ⟨u, -, ⟨⟨⟨s1, -⟩, -⟩, c3⟩⟩⟩⟩⟩⟩ := T
  exact ⟨2 ^ (1 + u) - (2 * y + 3 * z), y, z, sr (2 * n + 1 - ((2 ^ (1 + u) - (2 * y + 3 * z)) ^ 2 + y ^ 2 + z ^ 2)), 1 + u, by omega, by omega, c3⟩
