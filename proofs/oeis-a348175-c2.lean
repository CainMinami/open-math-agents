import OMAStatements.S_oeis_a348175_c2
-- Upstream: lefttosolve statements/oeis-a348175-c2.lean (declaration OMA.S_oeis_a348175_c2.main)
-- Credit: @TataSatyaPratheek
-- Idea: 0 = 0/3^0 never occurs: T n k is 0 or not divisible by 2^n, so T n k ≠ 2·2^n (elementary 2-adic argument).
namespace OMA.A348175C2

open OMA.S_oeis_a348175_c2

theorem key (n : ℕ) : ∀ k, T n k = 0 ∨ ¬ 2 ^ n ∣ T n k := by
  induction n with
  | zero => intro k; left; simp [T]
  | succ n ih =>
    intro k
    simp only [T]
    split_ifs with hk
    · rcases ih (k / 2) with h | h
      · left; exact h
      · right; intro hd; exact h (dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) hd)
    · right
      intro hd
      rcases ih (k / 2) with h | h
      · rw [h] at hd
        simp only [mul_zero, zero_add] at hd
        have h1 := Nat.le_of_dvd (by positivity) hd
        rw [pow_succ] at h1
        have hp : 0 < 2 ^ n := by positivity
        linarith
      · exact h ((Nat.Coprime.pow_left n (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
          ((Nat.dvd_add_left (dvd_refl _)).mp (dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) hd)))

end OMA.A348175C2

open OMA.S_oeis_a348175_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348175_c2.main) := by
  intro h
  obtain ⟨n, k, -, hk⟩ := h 0 0
  simp only [Int.cast_zero, zero_div] at hk
  unfold M at hk
  rw [div_eq_zero_iff] at hk
  rcases hk with hk | hk
  · have h2 : (T n k : ℚ) = ((2 * 2 ^ n : ℕ) : ℚ) := by push_cast; linarith
    have h3 : T n k = 2 * 2 ^ n := by exact_mod_cast h2
    rcases OMA.A348175C2.key n k with h4 | h4
    · have h5 : 0 < 2 * 2 ^ n := by positivity
      rw [← h3, h4] at h5
      exact lt_irrefl _ h5
    · rw [h3] at h4
      exact h4 (dvd_mul_left _ _)
  · exact (pow_ne_zero _ (by norm_num : (3 : ℚ) ≠ 0)) hk
