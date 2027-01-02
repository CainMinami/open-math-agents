import OMAReductions.R_oeis_a201560_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Proof written by Claude Code (Claude Opus) agents.

For 602 < n ≤ 1204 the step only uses two hypotheses: 2 is not a prime factor of n, and every
prime factor p of n has p - 1 ∣ n - 1 and n / p ≡ 1 [MOD p]. For each composite n in the range the
table `wl` names a prime factor that breaks one of these (2 when n is even). The other n are
prime by trial division. Both facts are checked in the kernel.
-/

namespace A201560Mid

/-- Trial division by every d from 2 to 36; correct for n < 37 ^ 2. -/
def td (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 35).all (fun d => !(decide (d * d ≤ n) && decide (n % d = 0)))

theorem prime_of_td {n : ℕ} (hlt : n < 1369) (h : td n = true) : n.Prime := by
  unfold td at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hp
  have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
  have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hge : 2 ≤ Nat.minFac n := (Nat.minFac_prime (by omega)).two_le
  have hsq' : Nat.minFac n * Nat.minFac n ≤ n := by rw [← sq]; exact hsq
  have hlt37 : Nat.minFac n < 37 := by
    by_contra hc
    push_neg at hc
    have : 37 * 37 ≤ Nat.minFac n * Nat.minFac n := Nat.mul_le_mul hc hc
    omega
  have hmem : Nat.minFac n ∈ List.range' 2 35 := List.mem_range'_1.2 ⟨hge, by omega⟩
  have := hall _ hmem
  rw [decide_eq_true hsq', decide_eq_true (Nat.mod_eq_zero_of_dvd hdvd)] at this
  exact absurd this (by decide)

/-- Witness prime factor for n = 603 + i, or 0 when n is prime. -/
def wl : List ℕ := [
  3, 2, 11, 2, 0, 2, 3, 2, 13, 2, 0, 2, 5, 2, 0, 2, 0, 2, 3, 2,
  7, 2, 5, 2, 3, 2, 17, 2, 0, 2, 211, 2, 5, 2, 7, 2, 3, 2, 0, 2,
  0, 2, 3, 2, 0, 2, 11, 2, 7, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2,
  3, 2, 5, 2, 23, 2, 223, 2, 11, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2,
  0, 2, 5, 2, 229, 2, 13, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2,
  19, 2, 47, 2, 7, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3, 2, 0, 2, 7, 2,
  241, 2, 5, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 11, 2, 0, 2, 13, 2,
  0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 11, 2, 0, 2,
  7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 5, 2, 7, 2, 19, 2, 11, 2,
  3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 13, 2, 5, 2, 0, 2, 17, 2, 3, 2,
  11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 271, 2, 5, 2, 19, 2, 3, 2, 0, 2,
  0, 2, 3, 2, 0, 2, 0, 2, 277, 2, 7, 2, 5, 2, 3, 2, 0, 2, 29, 2,
  3, 2, 5, 2, 7, 2, 283, 2, 23, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2,
  0, 2, 5, 2, 17, 2, 11, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2,
  0, 2, 5, 2, 0, 2, 127, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2,
  7, 2, 181, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 7, 2, 0, 2, 307, 2,
  13, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 313, 2, 0, 2,
  23, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 11, 2, 7, 2, 31, 2,
  3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 5, 2, 0, 2, 11, 2, 3, 2,
  0, 2, 5, 2, 3, 2, 23, 2, 0, 2, 331, 2, 5, 2, 0, 2, 3, 2, 7, 2,
  17, 2, 3, 2, 19, 2, 0, 2, 337, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2,
  3, 2, 5, 2, 13, 2, 7, 2, 0, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2,
  7, 2, 5, 2, 349, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2,
  0, 2, 5, 2, 11, 2, 0, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2,
  19, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 367, 2,
  0, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 373, 2, 19, 2,
  0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 11, 2, 5, 2, 379, 2, 17, 2, 7, 2,
  3, 2, 5, 2, 31, 2, 3, 2, 0, 2, 0, 2, 5, 2, 13, 2, 19, 2, 3, 2,
  0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 17, 2, 5, 2, 11, 2, 3, 2, 0, 2,
  13, 2, 3, 2, 0, 2, 29, 2, 397, 2, 0, 2, 5, 2, 3, 2, 11, 2, 0, 2,
  3, 2]

def w (n : ℕ) : ℕ := wl.getD (n - 603) 0

theorem chk : ∀ n < 1205, 602 < n → td n = true ∨
    (td (w n) = true ∧ w n < 1369 ∧ n % w n = 0 ∧
      (w n = 2 ∨ ¬(w n - 1 ∣ n - 1) ∨ n / w n % w n ≠ 1)) := by
  decide +kernel

end A201560Mid

open A201560Mid in
theorem OMA.solution : OMA.R_oeis_a201560_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ h2 hcond _ _
  rcases chk n (by omega) hlo with htd | ⟨hq, hqlt, hdvd, hfail⟩
  · exact prime_of_td (by omega) htd
  · exfalso
    have qp : (w n).Prime := prime_of_td hqlt hq
    have hmem : w n ∈ n.primeFactors :=
      Nat.mem_primeFactors.2 ⟨qp, Nat.dvd_of_mod_eq_zero hdvd, by omega⟩
    rcases hfail with h2q | hnd | hmod
    · rw [h2q] at hmem
      exact h2 hmem
    · exact hnd (hcond _ hmem).1
    · have hm := (hcond _ hmem).2
      unfold Nat.ModEq at hm
      rw [Nat.mod_eq_of_lt qp.one_lt] at hm
      exact hmod hm
