import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R2

-- Affine calculation adapted from Erdos1135.erdos_1135.R2.H1.R2.H3.
private theorem parity {x q c : ℕ} (hx : x % 2 = 0) : (x * q + c) % 2 = c % 2 := by
  rw [Nat.add_mod, Nat.mul_mod, hx]
  simp

private theorem step {T : ℕ → ℕ} (hT : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) = T)
    (x q c : ℕ) (hx : x % 2 = 0) :
    T (x * q + c) = if c % 2 = 0 then x / 2 * q + c / 2 else 3 * (x / 2) * q + (3 * c + 1) / 2 := by
  subst hT
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
  simp only [Nat.mul_div_cancel_left _ two_pos, mul_assoc]
  generalize y * q = t
  split_ifs <;> omega
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R2.H3 := by
  intro n hn _ h
  generalize hT : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) = T
  have e := Nat.div_add_mod n 256
  generalize n / 256 = q at e
  generalize n % 256 = r at e h
  subst e
  refine ⟨if r ∈ [39, 79, 95, 123, 175, 199, 219] then 8 else 7, ?_⟩
  fin_cases h <;>
    simp [Finset.card_filter, Finset.sum_range_succ, Function.iterate_succ_apply', step hT, parity, -Finset.sum_boole] <;>
    omega
