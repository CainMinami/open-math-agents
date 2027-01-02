import OMAReductions.R_OeisA7406_conjecture_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from the merged proof of OeisA7406.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- by @benfavre: https://github.com/lefttosolve2/open-math-agents/commit/90220747929c2a271171395181a8ce29d8352d95
-- That proof itself names:
--   Source: proofs/OeisA7406.conjecture.R1.H2.R1.H2.R1.H1.lean

-- Step OeisA7406.conjecture.R2.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA7406.conjecture.R2.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Adapted from the proof of OeisA7406.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (its `A`, `num_div` and
-- modular sweep idea), keeping its credits and source line:
-- Credit: @huurou
-- Source: proofs/OeisA7406.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: @billylubanski (simultaneous sweep method, `num_div`, and `exclude_square`)
-- H1 := ∀ p t : ℕ, 1200 < p → p ≤ 2400 → p.Prime → 2047 < p → 13 ≤ t → t < (p - 1) / 2 →
--   p ^ 3 < 2 * t.factorial ^ 2 → p ∣ OeisA7406.a (p - 1 - t) → ¬ p ^ 3 ∣ OeisA7406.a t

/-!
For p in (2047, 2400] and 13 ≤ t < (p-1)/2, the numerator `OeisA7406.a t` of the Wolstenholme
harmonic sum `H_t^(2) = ∑_{k=1}^t 1/k^2` is never divisible by `p^3`; the hypothesis
`p ∣ OeisA7406.a (p - 1 - t)` is not needed. Clearing denominators, `A(t) = (t!)^2 H_t^(2)`
is divisible by `a t`, so it suffices to show `A(t) % p^3 ≠ 0`. Starting at `t = 12` (with the
literals `A 12 = 359072203696128000` and `(12!)^2 = 229442532802560000`), `A` and `(t!)^2` are
tracked modulo `p^3` by `A(j) = j^2 A(j-1) + ((j-1)!)^2`, `(j!)^2 = j^2 ((j-1)!)^2`; `decide +kernel`
runs this sweep for every `i ≤ 2400` with `2047 < i` and `gcd(i, 48!) = 1` (these are exactly the
primes in (2047, 2400], because `53^2 > 2400`) up to `t = (i-3)/2`.
-/

open Finset

namespace HarmonicScan2400

def A : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) ^ 2 * A n + (n.factorial) ^ 2

theorem num_div (q : ℕ) : OeisA7406.a q ∣ A q := by
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2) * (n.factorial : ℚ) ^ 2 =
        (A n : ℚ) := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      have hn : ((↑(n + 1) : ℚ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)),
        Nat.factorial_succ, Nat.cast_mul, mul_pow, add_mul, ← mul_assoc (1 / _),
        div_mul_cancel₀ _ hn, one_mul, mul_left_comm, ih, A]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have hq : (∑ k ∈ Finset.Icc 1 q, (1 : ℚ) / (k : ℚ) ^ 2) =
      Rat.divInt (A q : ℤ) ((q.factorial : ℤ) ^ 2) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_pow, Int.cast_natCast,
      eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)))]
    exact hsum q
  unfold OeisA7406.a
  rw [hq]
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natAbs_dvd]
  exact Rat.num_dvd _ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero q)))

/-- `sweep m k i a f` runs `k` steps from index `i`, tracking `A i % m = a` and `(i!)^2 % m = f`,
and requires `A j % m ≠ 0` at every index it passes through. -/
def sweep (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, i, a, f =>
    let j := i + 1
    let j2 := j * j
    let b := (j2 * a + f) % m
    let g := (j2 * f) % m
    (!(b == 0)) && sweep m k j b g

theorem sweep_ok (m : ℕ) (k i : ℕ)
    (h : sweep m k i (A i % m) ((Nat.factorial i) ^ 2 % m) = true) :
    ∀ t, i < t → t ≤ i + k → A t % m ≠ 0 := by
  induction k generalizing i with
  | zero =>
    intro t h1 h2
    omega
  | succ k ih =>
    have hb : ((i + 1) * (i + 1) * (A i % m) + (Nat.factorial i) ^ 2 % m) % m =
        A (i + 1) % m := by
      rw [A, pow_two (i + 1), Nat.add_mod, Nat.mul_mod ((i + 1) * (i + 1)),
        Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hg : ((i + 1) * (i + 1) * ((Nat.factorial i) ^ 2 % m)) % m =
        (Nat.factorial (i + 1)) ^ 2 % m := by
      rw [Nat.factorial_succ, Nat.mul_pow, pow_two (i + 1),
        Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    simp only [sweep, Bool.and_eq_true, hb, hg] at h
    intro t h1 h2
    rcases Nat.lt_or_ge (i + 1) t with hlt | hle
    · exact ih (i + 1) h.2 t hlt (by omega)
    · have het : t = i + 1 := by omega
      subst het
      intro h0
      rw [h0] at h
      simp at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem scan_all :
    ∀ i : Fin 2401, 2047 < i.val → i.val.gcd (Nat.factorial 48) = 1 →
      sweep (i.val ^ 3) ((i.val - 3) / 2 - 12) 12
        (359072203696128000 % i.val ^ 3) (229442532802560000 % i.val ^ 3) = true := by
  decide +kernel

theorem short_scan {p t : ℕ} (hp : p.Prime) (hlo : 2047 < p) (hhi : p ≤ 2400)
    (ht13 : 13 ≤ t) (ht : t < (p - 1) / 2) : ¬ p ^ 3 ∣ OeisA7406.a t := by
  intro hdiv
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_iff.mpr (by omega))
  have hcop : p.gcd (Nat.factorial 48) = 1 :=
    hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_gt (by omega : 48 < p)) (hp.dvd_factorial.mp h))
  have hscan := scan_all ⟨p, Nat.lt_succ_of_le hhi⟩ hlo hcop
  have hA12 : A 12 = 359072203696128000 := by decide +kernel
  have hF12 : (Nat.factorial 12) ^ 2 = 229442532802560000 := by decide +kernel
  have hscan' : sweep (p ^ 3) ((p - 3) / 2 - 12) 12 (A 12 % p ^ 3)
      ((Nat.factorial 12) ^ 2 % p ^ 3) = true := by
    rw [hA12, hF12]; exact hscan
  have hA := sweep_ok (p ^ 3) ((p - 3) / 2 - 12) 12 hscan' t (by omega) (by omega)
  exact hA (Nat.mod_eq_zero_of_dvd (dvd_trans hdiv (num_div t)))

end HarmonicScan2400

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p t hlo hhi hp h2047 ht13 ht hfact hdiv
  exact HarmonicScan2400.short_scan hp h2047 hhi ht13 ht
