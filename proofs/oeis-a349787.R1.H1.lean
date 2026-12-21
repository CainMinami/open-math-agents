import OMAReductions.R_oeis_a349787_R1

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

def s1 (n r : ℕ) : ℕ := (r + n / r) / 2

def sr (n : ℕ) : ℕ := s1 n (s1 n (s1 n (s1 n (s1 n (s1 n (s1 n (s1 n 16)))))))

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a349787_R1.H1 := fun n g1 g2 => by
  have T : ∀ b < 15, (List.range' (2 + 17 * b) 17).all (fo fun n =>
      (List.range 8).any fun y => (List.range 8).any fun a => Nat.ble (2 ^ a) n && (List.range 8).any fun b => Nat.ble (2 ^ a + 2 ^ b) n && Nat.ble b a && (List.range 8).any fun k => Nat.ble (y ^ k + 2 ^ a + 2 ^ b) n && Nat.ble y (sr (n - (y ^ k + 2 ^ a + 2 ^ b))) && (Nat.beq k 2 || Nat.beq k 3) && Nat.beq n ((sr (n - (y ^ k + 2 ^ a + 2 ^ b))) ^ 2 + y ^ k + 2 ^ a + 2 ^ b)) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((n - 2) / 17) (by omega)) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.mem_range] at T
  obtain ⟨y, -, ⟨a, -, ⟨-, ⟨b, -, ⟨⟨-, c2⟩, ⟨k, -, ⟨⟨⟨-, c1⟩, c3⟩, c4⟩⟩⟩⟩⟩⟩⟩ := T
  exact ⟨sr (n - (y ^ k + 2 ^ a + 2 ^ b)), y, a, b, k, c1, c2, c3, c4⟩
