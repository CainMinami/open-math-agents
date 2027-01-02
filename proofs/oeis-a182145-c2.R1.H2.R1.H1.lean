import OMAReductions.R_oeis_a182145_c2_R1_H2_R1
import Mathlib

namespace A182145H1
open OMA.S_oeis_a182145_c2

theorem prime_odd {n : ℕ} (hn : 1 ≤ n) : prime n % 2 = 1 := by
  have hp : (prime n).Prime := Nat.prime_nth_prime n
  have h3 : 3 ≤ prime n := by
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have h0 : prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have hlt : prime 0 < prime n := hmono (by omega)
    have h2 : prime n ≠ 2 := by
      intro h
      rw [h0, h] at hlt
      exact lt_irrefl _ hlt
    have := hp.two_le
    omega
  rcases hp.eq_two_or_odd with h | h
  · omega
  · exact h

theorem gap_even {n : ℕ} (hn : 1 ≤ n) : gap n % 2 = 0 := by
  have h1 := prime_odd hn
  have h2 := prime_odd (show 1 ≤ n + 1 by omega)
  have hle : prime n ≤ prime (n + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)).le
  unfold gap
  omega

theorem xor_even {x y : ℕ} (hx : x % 2 = 0) (hy : y % 2 = 0) : (x ^^^ y) % 2 = 0 := by
  have h := Nat.testBit_xor x y 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h
  simp only [hx, hy] at h
  by_contra hne
  have : (x ^^^ y) % 2 = 1 := by omega
  simp [this] at h

theorem a_even {n : ℕ} (hn : 1 ≤ n) : a n % 2 = 0 :=
  xor_even (gap_even hn) (gap_even (by omega))

end A182145H1

theorem OMA.solution : OMA.R_oeis_a182145_c2_R1_H2_R1.H1 := by
  intro N v hv
  unfold OMA.S_oeis_a182145_c2.freq
  calc ((Finset.range N).filter (fun n => OMA.S_oeis_a182145_c2.a n = v)).card
        ≤ ({0} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro n hn
        rw [Finset.mem_filter] at hn
        rw [Finset.mem_singleton]
        by_contra h0
        have := A182145H1.a_even (n := n) (by omega)
        omega
    _ = 1 := rfl
