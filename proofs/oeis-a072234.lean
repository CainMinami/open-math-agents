import OMAStatements.S_oeis_a072234
import Mathlib

/-!
# A counterexample to the Nosnag conjecture
Credit: @DanielZagaynov (Codex).

Mark Ganson conjectured that every positive integer whose decimal reversal equals
the sum of its proper divisors is divisible by three (OEIS A072234, Joseph L. Pe).
Here the witness is 1204 times the 115-digit prime certified below. The cofactor
has divisor sum 2464, so the witness has proper-divisor sum 1260*p + 2464.
Direct calculation gives precisely its reversal and gives remainder 1 modulo 3.
-/

-- Credit: @ayounthenugget
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/73965094b9d7ddb23d635a52d334d5da3684d6e2/proofs/oeis-a072234.lean
-- This revision reuses the Lucas certificate and shares the larger prime factors.

open OMA.S_oeis_a072234

theorem L (p : ℕ) (a : ZMod p) (l : List ℕ) (P : ∀ q ∈ l, q.Prime := by norm_num)
    (h : p - 1 ∣ l.prod ^ 6 := by decide +kernel) (ha : a ^ (p - 1) = 1 := by reduce_mod_char)
    (H : ∀ q ∈ l, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a ha λ q hq hd => by
    obtain ⟨x, hx, e⟩ := (Prime.dvd_prod_iff hq.prime).1 (hq.dvd_of_dvd_pow (hd.trans h))
    rw [(Nat.prime_dvd_prime_iff_eq hq (P x hx)).1 e]
    exact H x hx

theorem F {p : ℕ} (hp : p.Prime) (h1 : ¬p ∣ 1204) (h2 : reverseDecimal (1204 * p) = 1260 * p + 2464)
    (h3 : ¬3 ∣ 1204 * p) : ¬ (type_of% @OMA.S_oeis_a072234.main) := λ c => by
  have := (hp.coprime_iff_not_dvd.2 h1).symm.sum_divisors_mul
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, show ∑ d ∈ Nat.divisors 1204, d = 2464 by decide +kernel,
    hp.sum_divisors] at this
  exact h3 (c _ ⟨by have := hp.pos; omega, h2.trans (by omega)⟩)

abbrev q0 : ℕ := 209905933078495143764825001828265340800335328144658682873747879166367035391379197961915526930313
abbrev q1 : ℕ := 43958429104055735715866085871746186937
abbrev q2 : ℕ := 2264942888666135524567937009215337
abbrev q3 : ℕ := 103323844576645962828599
abbrev q4 : ℕ := 1574677498189694685071
abbrev q5 : ℕ := 32541979726158017

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072234.main) := by
  apply F (L 3514902896926153952746182549753978325406901109560332968098890439667031901109603073888788174502417475825246022066261 2 [2, 3, 5, 11, 43, 7507, 65407, 133519, q0]
    (by simp [L q0 3 [2, 13, 463, 2551, 6208817, 2764341197, q2, q1]
      (by simp [L 2764341197 2 [2, 41, 16855739],
        L q2 3 [2, 61, 163, 275581, q3]
          (by simp [L q3 31 [2, 13, 29, 4211, q5]
            (by simp [L q5 3 [2, 12413641, 40960459]] ; norm_num)] ; norm_num),
        L q1 5 [2, 3, 269, 8231, 525332681, q4]
          (by simp [L 525332681 3 [2, 5, 29, 452873],
            L q4 19 [2, 5, 17, 12713893, 42856354591]
              (by simp [L 42856354591 7 [2, 3, 5, 7, 19, 61, 176081]] ; norm_num)] ; norm_num)] ; norm_num)] ; norm_num)) <;> decide +kernel
