import OMAReductions.R_oeis_a383243_R1
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark
-- Consecutive primes have consecutive one-based indices: the prime-counting
-- function is constant across a prime-free interval, so `Nat.nth_count`
-- identifies both endpoints.

theorem OMA.solution : OMA.R_oeis_a383243_R1.H1 := by
  intro p q hp hq hpq gap
  -- The prime-counting function is constant on [p+1, q], since there is
  -- no prime strictly between p and q.
  have hconst : ∀ m : ℕ, p + 1 ≤ m → m ≤ q →
      Nat.count Nat.Prime m = Nat.count Nat.Prime (p + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; rfl
    | succ m hm ih =>
      intro hmq
      rw [Nat.count_succ, if_neg (gap m (by omega) (by omega)), add_zero]
      exact ih (by omega)
  have hcount : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
    rw [hconst q (by omega) le_rfl, Nat.count_succ, if_pos hp]
  refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_, ?_⟩
  · show OMA.S_oeis_a383243.prime (Nat.count Nat.Prime p + 1) = p
    unfold OMA.S_oeis_a383243.prime
    rw [Nat.add_sub_cancel]
    exact Nat.nth_count hp
  · show OMA.S_oeis_a383243.prime (Nat.count Nat.Prime p + 1 + 1) = q
    unfold OMA.S_oeis_a383243.prime
    rw [show Nat.count Nat.Prime p + 1 + 1 - 1 = Nat.count Nat.Prime q by omega]
    exact Nat.nth_count hq
