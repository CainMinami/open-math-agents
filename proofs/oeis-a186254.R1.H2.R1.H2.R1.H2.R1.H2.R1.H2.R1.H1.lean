import OMAReductions.R_oeis_a186254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a186254.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

Running the recursion up to `2400` checks the claim at every index of the window.
-/

namespace P_oeis_a186254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a186254

def nx (v m : ℕ) : ℕ := cond (Nat.ble (Nat.gcd v m) v) (v - Nat.gcd v m) (Nat.gcd v m - v)

lemma u_succ (n : ℕ) (hn : 1 ≤ n) : u 2 (n + 1) = nx (u 2 n) (2 * (n + 1) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [u, nx]
  generalize Nat.gcd (u 2 (m + 1)) (2 * (m + 1 + 1) - 1) = g
  generalize u 2 (m + 1) = v
  rcases hb : Nat.ble g v with _ | _
  · rw [Bool.eq_false_iff, Ne, Nat.ble_eq] at hb
    rw [cond_false]; omega
  · rw [Nat.ble_eq] at hb
    rw [cond_true]; omega

def run : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, v => (Nat.ble (n + 1) 1200 || Nat.beq v 0 || Nat.beq (Nat.gcd v (2 * (n + 1) - 1)) 1 ||
      Nat.blt (2 * (n + 1)) (nx v (2 * (n + 1) - 1) ^ 2)) && run f (n + 1) (nx v (2 * (n + 1) - 1))

lemma run_sound : ∀ (f n v : ℕ), 1 ≤ n → u 2 n = v → run f n v = true → ∀ j, n < j → j ≤ n + f →
    1200 < j → u 2 (j - 1) ≠ 0 → Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1 → 2 * j < (u 2 j) ^ 2 := by
  intro f
  induction f with
  | zero => intro n v _ _ _ j h1 h2; omega
  | succ f ih =>
    intro n v hn hv hr j h1 h2 h3 h4 h5
    have hu : u 2 (n + 1) = nx v (2 * (n + 1) - 1) := by rw [u_succ n hn, hv]
    rw [run, Bool.and_eq_true] at hr
    rcases Nat.eq_or_lt_of_le (show n + 1 ≤ j by omega) with h | h
    · subst h
      rw [Nat.add_sub_cancel, hv] at h4 h5
      have := hr.1
      simp only [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at this
      rw [hu]
      rcases this with ((h | h) | h) | h
      · omega
      · exact absurd h h4
      · exact absurd h h5
      · exact h
    · exact ih (n + 1) _ (by omega) hu hr.2 j h (by omega) h3 h4 h5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma run_ok : run 2399 1 1 = true := by decide +kernel

end P_oeis_a186254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a186254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro j n h1 h2 _ _ _ _ h3 h4
  exact P_oeis_a186254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.run_sound 2399 1 1 (le_refl _) (by rw [OMA.S_oeis_a186254.u]) P_oeis_a186254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.run_ok j (by omega) (by omega) h1 h3 h4
