import OMAStatements.S_oeis_a373774
import Mathlib

/-!
Second reduction (R2) of OEIS A373774: `a n` counts the primes `p <= 10^n` that divide some term of
every Fibonacci-like sequence, and the target says `a n / pi(10^n) -> (10 / 19) * artin`.

This file PROVES the classical characterisation completely: `IsA000057 p` iff `p` is prime,
`p` divides `fib (p + 1)`, and no `j` with `0 < j < p + 1` has `p | fib j` (the Fibonacci rank of
apparition of `p` is `p + 1`).  Proof: `s k = s 0 * fib (k - 1) + s 1 * fib k` for every Fibonacci-like
`s`, so the property says that the vectors `(fib (k - 1), fib k) mod p` are orthogonal to no common
nonzero vector, i.e. that `T^[j] (0, 1)`, `T x y = (y, x + y)`, meets every line of `(ZMod p)^2`;
with `z` the least `m >= 1` with `p | fib m`, `T^[z]` is multiplication by `fib (z - 1)`, the lines of
`T^[j] (0, 1)` for `j < z` are pairwise distinct (there are `z` of them), and `(ZMod p)^2` has `p + 1`.

Background: R. Kumar, "Kepler Sets of Second-Order Linear Recurrence Sequences Over Q_p",
arXiv:2406.05890, Remark 2.11, says that by a result of Sanna, under the Generalized Riemann
Hypothesis, the primes with rank of apparition `p + 1` have relative density `(10 / 19) * artin`.
That density is not proved unconditionally.  The split below into a finite sieve and a tail is the
usual one for Artin-type problems and is this file's own; it is not quoted from that preprint.

H1 (the finite sieve): for every `K` the primes `p` with `p | fib (p + 1)` and without a prime
obstruction `q | p + 1`, `q <= K`, have a density `d K`, and `d K -> (10 / 19) * artin`.  For fixed
`K` this is a Chebotarev condition in finitely many Kummer-type fields, so no GRH should be needed;
the work is to compute the densities.

H2 (the sieve tail, the hard part, where GRH is used in results of this kind): the primes `p` with
`p | fib (p + 1)` and a prime obstruction `q | p + 1`, `q > K`, have upper density tending to `0` as
`K -> infinity`.

main: `good ⊆ sifted ⊆ good ∪ bad` gives the limit from H1 and H2, and the proved characterisation
identifies `good` with the count `a`.
-/

namespace OMA.R_oeis_a373774_R2

open OMA.S_oeis_a373774

open Classical in
/-- H1: for each `K` the sifted primes have a density `d K`, and `d K` tends to `(10 / 19) * artin`. -/
def H1 : Prop :=
  ∃ d : ℕ → ℝ,
    (∀ K : ℕ, Filter.Tendsto (fun n : ℕ =>
      (((((Finset.Icc 1 (10 ^ n)).filter (fun p : ℕ => p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
        ∀ q : ℕ, q.Prime → q ≤ K → q ∣ p + 1 → ¬ p ∣ Nat.fib ((p + 1) / q))).card : ℕ) : ℝ) /
        (piPow n : ℝ))) Filter.atTop (nhds (d K))) ∧
    Filter.Tendsto d Filter.atTop (nhds ((10 / 19 : ℝ) * artin))

open Classical in
/-- H2: the primes with a prime obstruction above `K` have relative density tending to `0`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in Filter.atTop, ∀ᶠ n : ℕ in Filter.atTop,
    (((((Finset.Icc 1 (10 ^ n)).filter (fun p : ℕ => p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
      ∃ q : ℕ, q.Prime ∧ K < q ∧ q ∣ p + 1 ∧ p ∣ Nat.fib ((p + 1) / q))).card : ℕ) : ℝ) /
      (piPow n : ℝ)) < ε

/-! ### Fibonacci numbers modulo `p` -/

lemma dvd_fib_iff_zmod (p j : ℕ) :
    p ∣ Nat.fib j ↔ ((Nat.fib j : ℕ) : ZMod p) = 0 := by
  constructor
  · intro h
    have h' : ((Nat.fib j : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h
    simpa using h'
  · intro h
    have h' : ((Nat.fib j : ℤ) : ZMod p) = 0 := by simpa using h
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (Nat.fib j : ℤ) p).mp h'
    exact_mod_cast h2

private lemma fib_cast_add_two (p k : ℕ) :
    ((Nat.fib (k + 2) : ℕ) : ZMod p) =
      ((Nat.fib k : ℕ) : ZMod p) + ((Nat.fib (k + 1) : ℕ) : ZMod p) := by
  rw [Nat.fib_add_two, Nat.cast_add]

/-- Iterates of the companion map `T x y = (y, x + y)` on `(ZMod p)^2`. -/
private lemma T_iterate (p m : ℕ) (x y : ZMod p) :
    ((fun v : ZMod p × ZMod p => (v.2, v.1 + v.2))^[m + 1]) (x, y) =
      (((Nat.fib m : ℕ) : ZMod p) * x + ((Nat.fib (m + 1) : ℕ) : ZMod p) * y,
       ((Nat.fib (m + 1) : ℕ) : ZMod p) * x + ((Nat.fib (m + 2) : ℕ) : ZMod p) * y) := by
  induction m generalizing x y with
  | zero =>
    simp [Function.iterate_one, Nat.fib_zero, Nat.fib_one, Nat.fib_two]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih x y]
    refine Prod.ext ?_ ?_
    · dsimp only
    · dsimp only
      have h1 : ((Nat.fib (m + 1 + 1) : ℕ) : ZMod p) =
          ((Nat.fib m : ℕ) : ZMod p) + ((Nat.fib (m + 1) : ℕ) : ZMod p) := fib_cast_add_two p m
      have h2 : ((Nat.fib (m + 1 + 2) : ℕ) : ZMod p) =
          ((Nat.fib (m + 1) : ℕ) : ZMod p) + ((Nat.fib (m + 2) : ℕ) : ZMod p) :=
        fib_cast_add_two p (m + 1)
      rw [h2, h1]
      ring

/-- `T^[k] (0, 1) = (fib k, fib (k + 1))` over `ZMod p`. -/
private lemma w_formula (p k : ℕ) :
    ((fun v : ZMod p × ZMod p => (v.2, v.1 + v.2))^[k]) (0, 1) =
      (((Nat.fib k : ℕ) : ZMod p), ((Nat.fib (k + 1) : ℕ) : ZMod p)) := by
  cases k with
  | zero => simp [Nat.fib_zero, Nat.fib_one]
  | succ k =>
    have h := T_iterate p k 0 1
    simpa using h

/-- If `p | fib z` with `z >= 1` then `T^[z]` is multiplication by `fib (z - 1)`. -/
private lemma T_scalar {p : ℕ} (z : ℕ) (hz : 1 ≤ z) (hF : ((Nat.fib z : ℕ) : ZMod p) = 0)
    (x y : ZMod p) :
    ((fun v : ZMod p × ZMod p => (v.2, v.1 + v.2))^[z]) (x, y) =
      (((Nat.fib (z - 1) : ℕ) : ZMod p) * x, ((Nat.fib (z - 1) : ℕ) : ZMod p) * y) := by
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  have h := T_iterate p z' x y
  rw [h, hF, zero_mul, add_zero, zero_mul, zero_add]
  have h2 : ((Nat.fib (z' + 2) : ℕ) : ZMod p) = ((Nat.fib z' : ℕ) : ZMod p) := by
    rw [Nat.fib_add_two, Nat.cast_add, hF, add_zero]
  rw [h2, Nat.add_sub_cancel]

/-! ### Lines of `(ZMod p)^2` -/

section Characterisation

variable {p : ℕ} [Fact p.Prime]

/-- Two nonzero vectors of `(ZMod p)^2` have the same normalised representative (`none` for the
line of `(0, 1)`, `some t` for the line of `(1, t)`) iff they are nonzero multiples. -/
private lemma norm_eq_iff (u v : ZMod p × ZMod p) (hu : u ≠ 0) (hv : v ≠ 0) :
    ((if u.1 = 0 then (none : Option (ZMod p)) else some (u.2 / u.1)) =
      (if v.1 = 0 then (none : Option (ZMod p)) else some (v.2 / v.1))) ↔
    ∃ c : ZMod p, c ≠ 0 ∧ u = (c * v.1, c * v.2) := by
  by_cases hu1 : u.1 = 0 <;> by_cases hv1 : v.1 = 0
  · have hu2 : u.2 ≠ 0 := fun h => hu (Prod.ext hu1 h)
    have hv2 : v.2 ≠ 0 := fun h => hv (Prod.ext hv1 h)
    simp only [hu1, hv1, if_true]
    constructor
    · intro _
      refine ⟨u.2 / v.2, div_ne_zero hu2 hv2, Prod.ext ?_ ?_⟩
      · dsimp only
        rw [mul_zero]
        exact hu1
      · dsimp only
        rw [div_mul_cancel₀ _ hv2]
    · intro _
      trivial
  · rw [if_pos hu1, if_neg hv1]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact absurd h (by simp)
    · exfalso
      obtain ⟨c, hc, h⟩ := h
      have h1 : u.1 = c * v.1 := congrArg Prod.fst h
      rw [hu1] at h1
      rcases mul_eq_zero.mp h1.symm with h' | h'
      · exact absurd h' hc
      · exact absurd h' hv1
  · rw [if_neg hu1, if_pos hv1]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact absurd h (by simp)
    · exfalso
      obtain ⟨c, hc, h⟩ := h
      have h1 : u.1 = c * v.1 := congrArg Prod.fst h
      rw [hv1, mul_zero] at h1
      exact hu1 h1
  · simp only [hu1, hv1, if_false, Option.some.injEq]
    constructor
    · intro heq
      refine ⟨u.1 / v.1, div_ne_zero hu1 hv1, Prod.ext ?_ ?_⟩
      · dsimp only
        rw [div_mul_cancel₀ _ hv1]
      · dsimp only
        rw [div_mul_eq_mul_div, eq_div_iff hv1, mul_comm u.1 v.2]
        exact (div_eq_div_iff hu1 hv1).mp heq
    · rintro ⟨c, hc, h⟩
      have h1 : u.1 = c * v.1 := congrArg Prod.fst h
      have h2 : u.2 = c * v.2 := congrArg Prod.snd h
      rw [h1, h2, mul_div_mul_left _ _ hc]

/-- In `(ZMod p)^2`, `u` is orthogonal to a nonzero `v` iff `u` is a nonzero multiple of
`(v.2, -v.1)`. -/
private lemma perp_iff (u v : ZMod p × ZMod p) (hu : u ≠ 0) (hv : v ≠ 0) :
    u.1 * v.1 + u.2 * v.2 = 0 ↔ ∃ c : ZMod p, c ≠ 0 ∧ u = (c * v.2, c * (-v.1)) := by
  constructor
  · intro h
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext hv1 h2)
      have hu2 : u.2 = 0 := by
        have h' : u.2 * v.2 = 0 := by rw [hv1, mul_zero, zero_add] at h; exact h
        exact (mul_eq_zero.mp h').resolve_right hv2
      have hu1 : u.1 ≠ 0 := fun h1 => hu (Prod.ext h1 hu2)
      refine ⟨u.1 / v.2, div_ne_zero hu1 hv2, Prod.ext ?_ ?_⟩
      · dsimp only
        rw [div_mul_cancel₀ _ hv2]
      · dsimp only
        rw [hv1, neg_zero, mul_zero]
        exact hu2
    · by_cases hv2 : v.2 = 0
      · have hu1 : u.1 = 0 := by
          have hh : u.1 * v.1 = 0 := by rw [hv2, mul_zero, add_zero] at h; exact h
          exact (mul_eq_zero.mp hh).resolve_right hv1
        have hu2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext hu1 h2)
        refine ⟨u.2 / (-v.1), div_ne_zero hu2 (neg_ne_zero.mpr hv1), Prod.ext ?_ ?_⟩
        · dsimp only
          rw [hv2, mul_zero]
          exact hu1
        · dsimp only
          rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hv1)]
      · have hu2 : u.2 ≠ 0 := by
          intro h0
          have hh : u.1 * v.1 = 0 := by rw [h0, zero_mul, add_zero] at h; exact h
          have hu1' : u.1 ≠ 0 := fun h1 => hu (Prod.ext h1 h0)
          exact hu1' ((mul_eq_zero.mp hh).resolve_right hv1)
        have hu1 : u.1 ≠ 0 := by
          intro h1
          have hh : u.2 * v.2 = 0 := by rw [h1, zero_mul, zero_add] at h; exact h
          exact hu2 ((mul_eq_zero.mp hh).resolve_right hv2)
        refine ⟨u.1 / v.2, div_ne_zero hu1 hv2, Prod.ext ?_ ?_⟩
        · dsimp only
          rw [div_mul_cancel₀ _ hv2]
        · dsimp only
          have hh : u.2 * v.2 = -(u.1 * v.1) := by linear_combination h
          rw [div_mul_eq_mul_div, eq_div_iff hv2, mul_neg]
          exact hh
  · rintro ⟨c, hc, rfl⟩
    ring

/-- The iterates of `T` are homogeneous. -/
private lemma T_mul (T : ZMod p × ZMod p → ZMod p × ZMod p)
    (hT : ∀ v, T v = (v.2, v.1 + v.2)) (m : ℕ) (c : ZMod p) (v : ZMod p × ZMod p) :
    (T^[m]) (c * v.1, c * v.2) = (c * ((T^[m]) v).1, c * ((T^[m]) v).2) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih v, Function.iterate_succ_apply', hT (T^[m] v), hT]
    simp only [mul_add]

end Characterisation

/-! ### Sequences versus the covering condition -/

/-- A Fibonacci-like integer sequence is a linear combination of `fib` and its shift. -/
private lemma seq_formula (s : ℕ → ℤ) (hs : ∀ k, s (k + 2) = s (k + 1) + s k) :
    ∀ k : ℕ, 1 ≤ k → s k = s 0 * (Nat.fib (k - 1) : ℤ) + s 1 * (Nat.fib k : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · have hk1 : k = 1 := by omega
      subst hk1
      simp [Nat.fib_zero, Nat.fib_one]
    · rcases Nat.lt_or_ge k 3 with hlt3 | hge3
      · have hk2 : k = 2 := by omega
        subst hk2
        rw [hs 0]
        simp [Nat.fib_one, Nat.fib_two]
        ring
      · have h1 := ih (k - 1) (by omega) (by omega)
        have h2 := ih (k - 2) (by omega) (by omega)
        have hsk : s k = s (k - 1) + s (k - 2) := by
          have h := hs (k - 2)
          have e1 : k - 2 + 2 = k := by omega
          have e2 : k - 2 + 1 = k - 1 := by omega
          rw [e1, e2] at h
          exact h
        rw [hsk, h1, h2]
        have e1 : k - 1 - 1 = k - 2 := by omega
        have e2 : k - 2 - 1 = k - 3 := by omega
        rw [e1, e2]
        have f1 : (Nat.fib (k - 1) : ℤ) = (Nat.fib (k - 3) : ℤ) + (Nat.fib (k - 2) : ℤ) := by
          have h := Nat.fib_add_two (n := k - 3)
          have e3 : k - 3 + 2 = k - 1 := by omega
          have e4 : k - 3 + 1 = k - 2 := by omega
          rw [e3, e4] at h
          rw [h]
          push_cast
          ring
        have f2 : (Nat.fib k : ℤ) = (Nat.fib (k - 2) : ℤ) + (Nat.fib (k - 1) : ℤ) := by
          have h := Nat.fib_add_two (n := k - 2)
          have e3 : k - 2 + 2 = k := by omega
          have e4 : k - 2 + 1 = k - 1 := by omega
          rw [e3, e4] at h
          rw [h]
          push_cast
          ring
        rw [f1, f2, f1]
        ring

/-- The covering condition for `p` and the sequence condition of `IsA000057`. -/
private lemma cover_iff_seq (p : ℕ) (hp : p.Prime) :
    (∀ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) → ∃ k : ℕ, 1 ≤ k ∧
      a * ((Nat.fib (k - 1) : ℕ) : ZMod p) + b * ((Nat.fib k : ℕ) : ZMod p) = 0) ↔
    (∀ s : ℕ → ℤ, (∀ k, s (k + 2) = s (k + 1) + s k) → ∃ k, (p : ℤ) ∣ s k) := by
  constructor
  · intro hcov s hs
    by_cases h0 : (p : ℤ) ∣ s 0
    · exact ⟨0, h0⟩
    · have hor : ((s 0 : ZMod p) ≠ 0 ∨ (s 1 : ZMod p) ≠ 0) := by
        by_contra h
        push_neg at h
        exact h0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (s 0) p).mp h.1)
      obtain ⟨k, hk1, hk⟩ := hcov (s 0 : ZMod p) (s 1 : ZMod p) hor
      refine ⟨k, (ZMod.intCast_zmod_eq_zero_iff_dvd (s k) p).mp ?_⟩
      have hsk := seq_formula s hs k hk1
      have hcast : ((s k : ℤ) : ZMod p) =
          ((s 0 : ℤ) : ZMod p) * ((Nat.fib (k - 1) : ℤ) : ZMod p) +
            ((s 1 : ℤ) : ZMod p) * ((Nat.fib k : ℤ) : ZMod p) := by
        rw [hsk]
        push_cast
        ring
      rw [hcast]
      have e1 : ((Nat.fib (k - 1) : ℤ) : ZMod p) = ((Nat.fib (k - 1) : ℕ) : ZMod p) := by
        push_cast; ring
      have e2 : ((Nat.fib k : ℤ) : ZMod p) = ((Nat.fib k : ℕ) : ZMod p) := by
        push_cast; ring
      rw [e1, e2]
      exact hk
  · intro hseq a b hab
    obtain ⟨A, hA⟩ := ZMod.intCast_surjective (n := p) a
    obtain ⟨B, hB⟩ := ZMod.intCast_surjective (n := p) b
    let TT : ℤ × ℤ → ℤ × ℤ := fun v => (v.2, v.1 + v.2)
    let s : ℕ → ℤ := fun k => ((TT^[k]) (B, A + B)).1
    have h2nd : ∀ k : ℕ, ((TT^[k]) (B, A + B)).2 = s (k + 1) := by
      intro k
      simp only [s]
      rw [Function.iterate_succ_apply']
    have hpair : ∀ k : ℕ, (TT^[k]) (B, A + B) = (s k, s (k + 1)) := by
      intro k
      refine Prod.ext rfl ?_
      exact h2nd k
    have hs : ∀ k, s (k + 2) = s (k + 1) + s k := by
      intro k
      have h := hpair (k + 1)
      rw [Function.iterate_succ_apply', hpair k] at h
      have hsec := congrArg Prod.snd h
      simp only [TT] at hsec
      linarith
    obtain ⟨k, hk⟩ := hseq s hs
    have hsk : ((s k : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (s k) p).mpr hk
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have hb0 : b = 0 := by
        have h1 : s 0 = B := by simp [s]
        rw [h1] at hsk
        rw [← hB]
        exact hsk
      refine ⟨1, le_refl 1, ?_⟩
      simp [hb0, Nat.fib_one]
    · have hform : s k = A * (Nat.fib k : ℤ) + B * (Nat.fib (k + 1) : ℤ) := by
        have h1 := seq_formula s hs k hkpos
        have hs0 : s 0 = B := by simp [s]
        have hs1 : s 1 = A + B := by simp [s, TT]
        rw [hs0, hs1] at h1
        rw [h1]
        have ef : (Nat.fib (k + 1) : ℤ) = (Nat.fib (k - 1) : ℤ) + (Nat.fib k : ℤ) := by
          have h := Nat.fib_add_two (n := k - 1)
          have e : k - 1 + 2 = k + 1 := by omega
          have e' : k - 1 + 1 = k := by omega
          rw [e, e'] at h
          rw [h]
          push_cast
          ring
        rw [ef]
        ring
      have hcast : ((s k : ℤ) : ZMod p) =
          a * ((Nat.fib k : ℕ) : ZMod p) + b * ((Nat.fib (k + 1) : ℕ) : ZMod p) := by
        rw [hform]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hA, hB]
      refine ⟨k + 1, by omega, ?_⟩
      rw [Nat.add_sub_cancel, ← hcast]
      exact hsk

/-! ### The covering condition versus the Fibonacci rank of apparition -/

/-- For `z >= 1` the least index with `p | fib z`: the lines of `T^[j] (0, 1)`, `j < z`, are `z`
distinct lines, `z <= p + 1`, and the covering condition holds iff they are all `p + 1` lines. -/
private lemma cover_structure (p : ℕ) [Fact p.Prime] (z : ℕ) (hz1 : 1 ≤ z)
    (hzF : ((Nat.fib z : ℕ) : ZMod p) = 0)
    (hzmin : ∀ j : ℕ, 1 ≤ j → j < z → ((Nat.fib j : ℕ) : ZMod p) ≠ 0) :
    let T : ZMod p × ZMod p → ZMod p × ZMod p := fun v => (v.2, v.1 + v.2)
    let nrm : ZMod p × ZMod p → Option (ZMod p) :=
      fun u => if u.1 = 0 then (none : Option (ZMod p)) else some (u.2 / u.1)
    let w : ℕ → ZMod p × ZMod p := fun j => (T^[j]) ((0 : ZMod p), (1 : ZMod p))
    ((Finset.range z).image (fun j => nrm (w j))).card = z ∧ z ≤ p + 1 ∧
      ((∀ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) → ∃ k : ℕ, 1 ≤ k ∧
        a * ((Nat.fib (k - 1) : ℕ) : ZMod p) + b * ((Nat.fib k : ℕ) : ZMod p) = 0) ↔
        ((Finset.range z).image (fun j => nrm (w j)) = Finset.univ)) := by
  have hp : p.Prime := Fact.out
  dsimp only
  let T : ZMod p × ZMod p → ZMod p × ZMod p := fun v => (v.2, v.1 + v.2)
  let nrm : ZMod p × ZMod p → Option (ZMod p) :=
    fun u => if u.1 = 0 then (none : Option (ZMod p)) else some (u.2 / u.1)
  let w : ℕ → ZMod p × ZMod p := fun j => (T^[j]) ((0 : ZMod p), (1 : ZMod p))
  change ((Finset.range z).image (fun j => nrm (w j))).card = z ∧ z ≤ p + 1 ∧
      ((∀ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) → ∃ k : ℕ, 1 ≤ k ∧
        a * ((Nat.fib (k - 1) : ℕ) : ZMod p) + b * ((Nat.fib k : ℕ) : ZMod p) = 0) ↔
        ((Finset.range z).image (fun j => nrm (w j)) = Finset.univ))
  have hT : ∀ v : ZMod p × ZMod p, T v = (v.2, v.1 + v.2) := fun v => rfl
  have hw : ∀ k : ℕ, w k = (((Nat.fib k : ℕ) : ZMod p), ((Nat.fib (k + 1) : ℕ) : ZMod p)) :=
    fun k => w_formula p k
  -- z >= 2
  have hz2 : 2 ≤ z := by
    by_contra h
    have hz1' : z = 1 := by omega
    subst hz1'
    rw [Nat.fib_one] at hzF
    simp at hzF
  have hmu : ((Nat.fib (z - 1) : ℕ) : ZMod p) ≠ 0 := hzmin (z - 1) (by omega) (by omega)
  -- no `w j` is zero
  have hwne : ∀ j : ℕ, w j ≠ 0 := by
    intro j hwj
    have hpair : (((Nat.fib j : ℕ) : ZMod p), ((Nat.fib (j + 1) : ℕ) : ZMod p)) = 0 := by
      rw [← hw j]; exact hwj
    have h1 : ((Nat.fib j : ℕ) : ZMod p) = 0 := congrArg Prod.fst hpair
    have h2 : ((Nat.fib (j + 1) : ℕ) : ZMod p) = 0 := congrArg Prod.snd hpair
    have hdj : p ∣ Nat.fib j := (dvd_fib_iff_zmod p j).mpr h1
    have hdj1 : p ∣ Nat.fib (j + 1) := (dvd_fib_iff_zmod p (j + 1)).mpr h2
    have hg : p ∣ Nat.gcd (Nat.fib j) (Nat.fib (j + 1)) := Nat.dvd_gcd hdj hdj1
    rw [← Nat.fib_gcd] at hg
    have hgc : Nat.gcd j (j + 1) = 1 := by
      rw [Nat.gcd_self_add_right, Nat.gcd_one_right]
    rw [hgc, Nat.fib_one] at hg
    exact hp.not_dvd_one hg
  -- the lines of w a are pairwise distinct
  have hdist : ∀ a b : ℕ, a < b → b < z → nrm (w a) ≠ nrm (w b) := by
    intro a b hab hbz heq
    obtain ⟨c, hc, hcb⟩ := (norm_eq_iff (u := w b) (v := w a) (hwne b) (hwne a)).mp heq.symm
    have hba : w b = (T^[b - a]) (w a) := by
      calc w b = (T^[b]) ((0 : ZMod p), (1 : ZMod p)) := rfl
        _ = (T^[(b - a) + a]) ((0 : ZMod p), (1 : ZMod p)) :=
              congrArg (fun n => (T^[n]) ((0 : ZMod p), (1 : ZMod p))) (by omega : b = (b - a) + a)
        _ = (T^[b - a]) ((T^[a]) ((0 : ZMod p), (1 : ZMod p))) :=
              Function.iterate_add_apply (f := T) (m := b - a) (n := a)
                (x := ((0 : ZMod p), (1 : ZMod p)))
        _ = (T^[b - a]) (w a) := rfl
    have hA : (T^[z - a]) (w a) =
        (((Nat.fib (z - 1) : ℕ) : ZMod p) * 0, ((Nat.fib (z - 1) : ℕ) : ZMod p) * 1) := by
      have h1 : (T^[z - a]) (w a) = (T^[z]) (0, 1) := by
        calc (T^[z - a]) (w a) = (T^[z - a]) ((T^[a]) ((0 : ZMod p), (1 : ZMod p))) := rfl
          _ = (T^[(z - a) + a]) ((0 : ZMod p), (1 : ZMod p)) :=
                (Function.iterate_add_apply (f := T) (m := z - a) (n := a)
                  (x := ((0 : ZMod p), (1 : ZMod p)))).symm
          _ = (T^[z]) ((0 : ZMod p), (1 : ZMod p)) :=
                congrArg (fun n => (T^[n]) ((0 : ZMod p), (1 : ZMod p)))
                  (by omega : z - a + a = z)
      rw [h1]
      exact T_scalar (p := p) z hz1 hzF 0 1
    have hR : (T^[z - a]) (w b) =
        (((Nat.fib (z - 1) : ℕ) : ZMod p) * (w (b - a)).1,
         ((Nat.fib (z - 1) : ℕ) : ZMod p) * (w (b - a)).2) := by
      rw [hba]
      have hstep : (T^[z - a]) ((T^[b - a]) (w a)) = (T^[b - a]) ((T^[z - a]) (w a)) := by
        rw [← Function.iterate_add_apply (f := T) (m := z - a) (n := b - a),
          ← Function.iterate_add_apply (f := T) (m := b - a) (n := z - a)]
        congr 1
        omega
      rw [hstep, hA]
      have hsc : (T^[b - a]) (((Nat.fib (z - 1) : ℕ) : ZMod p) * 0,
          ((Nat.fib (z - 1) : ℕ) : ZMod p) * 1) =
          (((Nat.fib (z - 1) : ℕ) : ZMod p) * (w (b - a)).1,
           ((Nat.fib (z - 1) : ℕ) : ZMod p) * (w (b - a)).2) := by
        have h := T_mul T hT (b - a) ((Nat.fib (z - 1) : ℕ) : ZMod p) ((0 : ZMod p), (1 : ZMod p))
        simpa [w] using h
      exact hsc
    have hR2 : (T^[z - a]) (w b) =
        (c * ((T^[z - a]) (w a)).1, c * ((T^[z - a]) (w a)).2) := by
      rw [hcb]
      exact T_mul T hT (z - a) c (w a)
    rw [hR] at hR2
    have hfirst := congrArg Prod.fst hR2
    rw [hA] at hfirst
    simp only [mul_zero] at hfirst
    have hFa : ((Nat.fib (b - a) : ℕ) : ZMod p) = 0 := by
      have h0 : (w (b - a)).1 = 0 := (mul_eq_zero.mp hfirst).resolve_left hmu
      rw [hw (b - a)] at h0
      exact h0
    exact hzmin (b - a) (by omega) (by omega) hFa
  have hinj : Set.InjOn (fun j => nrm (w j)) (Finset.range z : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdist a b hlt hb hab
    · exact hdist b a hgt ha hab.symm
  have hcard : ((Finset.range z).image (fun j => nrm (w j))).card = z := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hle : z ≤ p + 1 := by
    have h1 : ((Finset.range z).image (fun j => nrm (w j))).card ≤
        Fintype.card (Option (ZMod p)) := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    rw [hcard, Fintype.card_option, ZMod.card] at h1
    exact h1
  refine ⟨hcard, hle, ?_⟩
  constructor
  · -- covering condition gives all lines
    intro hcov
    apply Finset.eq_univ_of_forall
    intro o
    let u : ZMod p × ZMod p := match o with
      | none => ((1 : ZMod p), (0 : ZMod p))
      | some t => (t, (-1 : ZMod p))
    have hu : u ≠ 0 := by
      cases o with
      | none => simp [u]
      | some t => simp [u, neg_ne_zero]
    have hperp : nrm ((u.2, -u.1)) = o := by
      cases o with
      | none => simp [u, nrm]
      | some t =>
        have h1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        simp [u, nrm, h1, neg_div_neg_eq]
    have hor : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (Prod.ext h.1 h.2)
    obtain ⟨k, hk1, hk⟩ := hcov u.1 u.2 hor
    have hwk : w (k - 1) = (((Nat.fib (k - 1) : ℕ) : ZMod p), ((Nat.fib k : ℕ) : ZMod p)) := by
      rw [hw (k - 1), Nat.sub_add_cancel hk1]
    have hperpw : u.1 * (w (k - 1)).1 + u.2 * (w (k - 1)).2 = 0 := by
      rw [hwk]; exact hk
    obtain ⟨c, hc, huc⟩ := (perp_iff (u := u) (v := w (k - 1)) hu (hwne (k - 1))).mp hperpw
    have hperp2 : ((u.2, -u.1)) = ((-c) * (w (k - 1)).1, (-c) * (w (k - 1)).2) := by
      have e1 : u.1 = c * (w (k - 1)).2 := congrArg Prod.fst huc
      have e2 : u.2 = c * (-(w (k - 1)).1) := congrArg Prod.snd huc
      refine Prod.ext ?_ ?_
      · show u.2 = (-c) * (w (k - 1)).1
        rw [e2]; ring
      · show -u.1 = (-c) * (w (k - 1)).2
        rw [e1]; ring
    have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
    have hperpne : ((u.2, -u.1)) ≠ 0 := by
      intro h
      have hzero : ((-c) * (w (k - 1)).1, (-c) * (w (k - 1)).2) = 0 := by
        rw [← hperp2]; exact h
      have h1 : (-c) * (w (k - 1)).1 = 0 := congrArg Prod.fst hzero
      have h2 : (-c) * (w (k - 1)).2 = 0 := congrArg Prod.snd hzero
      have a1 : (w (k - 1)).1 = 0 := by
        rcases mul_eq_zero.mp h1 with h' | h'
        · exact absurd h' hnc
        · exact h'
      have a2 : (w (k - 1)).2 = 0 := by
        rcases mul_eq_zero.mp h2 with h' | h'
        · exact absurd h' hnc
        · exact h'
      exact hwne (k - 1) (Prod.ext a1 a2)
    have hnrm : nrm ((u.2, -u.1)) = nrm (w (k - 1)) :=
      (norm_eq_iff (u := (u.2, -u.1)) (v := w (k - 1)) hperpne (hwne (k - 1))).mpr
        ⟨-c, hnc, hperp2⟩
    have hjo : nrm (w (k - 1)) = o := by rw [← hnrm]; exact hperp
    -- reduce the index modulo z
    have hscale : ∀ q : ℕ, (T^[z * q]) ((0 : ZMod p), (1 : ZMod p)) =
        ((((Nat.fib (z - 1) : ℕ) : ZMod p) ^ q) * 0,
         (((Nat.fib (z - 1) : ℕ) : ZMod p) ^ q) * 1) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have h1 : z * (q + 1) = z + z * q := by ring
        rw [h1]
        rw [Function.iterate_add_apply (f := T) (m := z) (n := z * q)
          (x := ((0 : ZMod p), (1 : ZMod p)))]
        rw [ih]
        rw [T_scalar (p := p) z hz1 hzF]
        rw [pow_succ]
        ring
    have hmod : ∀ m : ℕ, nrm (w m) = nrm (w (m % z)) := by
      intro m
      have hm : z * (m / z) + m % z = m := Nat.div_add_mod m z
      have hw1 : w m = (T^[m % z]) (w (z * (m / z))) := by
        calc w m = (T^[m]) ((0 : ZMod p), (1 : ZMod p)) := rfl
          _ = (T^[m % z + z * (m / z)]) ((0 : ZMod p), (1 : ZMod p)) :=
                congrArg (fun n => (T^[n]) ((0 : ZMod p), (1 : ZMod p))) (by omega : m = m % z + z * (m / z))
          _ = (T^[m % z]) ((T^[z * (m / z)]) ((0 : ZMod p), (1 : ZMod p))) :=
                Function.iterate_add_apply (f := T) (m := m % z) (n := z * (m / z))
                  (x := ((0 : ZMod p), (1 : ZMod p)))
          _ = (T^[m % z]) (w (z * (m / z))) := rfl
      have hc' : ((Nat.fib (z - 1) : ℕ) : ZMod p) ^ (m / z) ≠ 0 := pow_ne_zero _ hmu
      refine (norm_eq_iff (u := w m) (v := w (m % z)) (hwne m) (hwne (m % z))).mpr
        ⟨((Nat.fib (z - 1) : ℕ) : ZMod p) ^ (m / z), hc', ?_⟩
      rw [hw1]
      rw [show w (z * (m / z)) = (T^[z * (m / z)]) (0, 1) from rfl, hscale (m / z)]
      have hh := T_mul T hT (m % z) (((Nat.fib (z - 1) : ℕ) : ZMod p) ^ (m / z))
        ((0 : ZMod p), (1 : ZMod p))
      simpa [w] using hh
    refine Finset.mem_image.mpr ⟨(k - 1) % z, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · rw [← hjo]; exact (hmod (k - 1)).symm
  · -- all lines give the covering condition
    intro huniv a b hab
    let u : ZMod p × ZMod p := (a, b)
    have hu : u ≠ 0 := by
      intro h
      rcases hab with h1 | h2
      · exact h1 (congrArg Prod.fst h)
      · exact h2 (congrArg Prod.snd h)
    have hmem : nrm ((u.2, -u.1)) ∈ (Finset.range z).image (fun j => nrm (w j)) := by
      rw [huniv]
      exact Finset.mem_univ _
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hmem
    have hjz : j < z := Finset.mem_range.mp hj
    have huperp : ((u.2, -u.1)) ≠ 0 := by
      intro h
      have e1 : u.2 = 0 := congrArg Prod.fst h
      have e2 : -u.1 = 0 := congrArg Prod.snd h
      exact hu (Prod.ext (by simpa using congrArg Neg.neg e2) e1)
    dsimp only [nrm] at hj'
    obtain ⟨c, hc, hwj⟩ := (norm_eq_iff (u := w j) (v := (u.2, -u.1)) (hwne j) huperp).mp hj'
    have e1 : (w j).1 = c * u.2 := congrArg Prod.fst hwj
    have e2 : (w j).2 = c * (-u.1) := congrArg Prod.snd hwj
    have hperpw : u.1 * (w j).1 + u.2 * (w j).2 = 0 := by
      apply (perp_iff (u := u) (v := w j) hu (hwne j)).mpr
      refine ⟨-(c⁻¹), neg_ne_zero.mpr (inv_ne_zero hc), Prod.ext ?_ ?_⟩
      · show u.1 = -(c⁻¹) * (w j).2
        rw [e2, neg_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, neg_neg]
      · show u.2 = -(c⁻¹) * (-(w j).1)
        rw [e1, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have hwk : w j = (((Nat.fib j : ℕ) : ZMod p), ((Nat.fib (j + 1) : ℕ) : ZMod p)) := hw j
    rw [hwk] at hperpw
    refine ⟨j + 1, by omega, ?_⟩
    rw [Nat.add_sub_cancel]
    exact hperpw

/-- The covering condition holds iff `p | fib (p + 1)` and no smaller `j >= 1` is a zero. -/
private lemma cover_iff_fib (p : ℕ) (hp : p.Prime) :
    (∀ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) → ∃ k : ℕ, 1 ≤ k ∧
      a * ((Nat.fib (k - 1) : ℕ) : ZMod p) + b * ((Nat.fib k : ℕ) : ZMod p) = 0) ↔
    p ∣ Nat.fib (p + 1) ∧ ∀ j : ℕ, 0 < j → j < p + 1 → ¬ p ∣ Nat.fib j := by
  haveI : Fact p.Prime := ⟨hp⟩
  let T : ZMod p × ZMod p → ZMod p × ZMod p := fun v => (v.2, v.1 + v.2)
  let nrm : ZMod p × ZMod p → Option (ZMod p) :=
    fun u => if u.1 = 0 then (none : Option (ZMod p)) else some (u.2 / u.1)
  let w : ℕ → ZMod p × ZMod p := fun j => (T^[j]) ((0 : ZMod p), (1 : ZMod p))
  constructor
  · intro hcov
    have hex : ∃ m : ℕ, 1 ≤ m ∧ ((Nat.fib m : ℕ) : ZMod p) = 0 := by
      obtain ⟨k, hk1, hk⟩ := hcov 0 1 (Or.inr one_ne_zero)
      exact ⟨k, hk1, by simpa using hk⟩
    have hz1 : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
    have hzF : ((Nat.fib (Nat.find hex) : ℕ) : ZMod p) = 0 := (Nat.find_spec hex).2
    have hzmin : ∀ j : ℕ, 1 ≤ j → j < Nat.find hex →
        ((Nat.fib j : ℕ) : ZMod p) ≠ 0 := fun j hj1 hjlt h => Nat.find_min hex hjlt ⟨hj1, h⟩
    obtain ⟨hcard, hle, hiff⟩ := cover_structure p (Nat.find hex) hz1 hzF hzmin
    have huniv : (Finset.range (Nat.find hex)).image (fun j => nrm (w j)) = Finset.univ :=
      hiff.mp hcov
    have hzeq : Nat.find hex = p + 1 := by
      have h1 : Nat.find hex = Fintype.card (Option (ZMod p)) := by
        rw [← hcard, huniv, Finset.card_univ]
      rw [h1, Fintype.card_option, ZMod.card]
    constructor
    · rw [← hzeq]; exact (dvd_fib_iff_zmod p (Nat.find hex)).mpr hzF
    · intro j hj0 hjlt hdvd
      have hFj : ((Nat.fib j : ℕ) : ZMod p) = 0 := (dvd_fib_iff_zmod p j).mp hdvd
      exact hzmin j (by omega) (by omega) hFj
  · rintro ⟨hFp, hmin⟩
    have hz1 : 1 ≤ p + 1 := by omega
    have hzF : ((Nat.fib (p + 1) : ℕ) : ZMod p) = 0 := (dvd_fib_iff_zmod p (p + 1)).mp hFp
    have hzmin : ∀ j : ℕ, 1 ≤ j → j < p + 1 → ((Nat.fib j : ℕ) : ZMod p) ≠ 0 :=
      fun j hj1 hjlt h => hmin j (by omega) hjlt ((dvd_fib_iff_zmod p j).mpr h)
    obtain ⟨hcard, hle, hiff⟩ := cover_structure p (p + 1) hz1 hzF hzmin
    have huniv : (Finset.range (p + 1)).image (fun j => nrm (w j)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [hcard, Finset.card_univ, Fintype.card_option, ZMod.card]
    exact hiff.mpr huniv

/-- The characterisation of A000057: the primes dividing some term of every Fibonacci-like
sequence are exactly the primes whose Fibonacci rank of apparition is `p + 1`. -/
private lemma isA000057_iff (p : ℕ) :
    IsA000057 p ↔ p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
      ∀ j : ℕ, 0 < j → j < p + 1 → ¬ p ∣ Nat.fib j := by
  constructor
  · rintro ⟨hp, hcov⟩
    exact ⟨hp, (cover_iff_fib p hp).mp ((cover_iff_seq p hp).mpr hcov)⟩
  · rintro ⟨hp, hfib, hmin⟩
    exact ⟨hp, (cover_iff_seq p hp).mp ((cover_iff_fib p hp).mpr ⟨hfib, hmin⟩)⟩

/-- A prime `p` dividing `fib (p + 1)` and some `fib j`, `0 < j < p + 1`, has a prime obstruction
`q | p + 1` through which `p` still divides `fib ((p + 1) / q)`. -/
private lemma prime_obstruction {p j : ℕ} (hj : 0 < j) (hj' : j < p + 1)
    (hp : p ∣ Nat.fib (p + 1)) (hpj : p ∣ Nat.fib j) :
    ∃ q : ℕ, q.Prime ∧ q ∣ p + 1 ∧ p ∣ Nat.fib ((p + 1) / q) := by
  have hgp : p ∣ Nat.fib (Nat.gcd j (p + 1)) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hpj hp
  have hgle : Nat.gcd j (p + 1) ≤ j := Nat.le_of_dvd hj (Nat.gcd_dvd_left j (p + 1))
  have hlt : Nat.gcd j (p + 1) < p + 1 := lt_of_le_of_lt hgle hj'
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right j (p + 1)
  have ht2 : 2 ≤ t := by
    by_contra h
    have h1 : t = 0 ∨ t = 1 := by omega
    rcases h1 with h0 | h1
    · rw [h0, mul_zero] at ht; omega
    · rw [h1, mul_one] at ht; omega
  obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  obtain ⟨u, hu⟩ := hqt
  have he : p + 1 = (Nat.gcd j (p + 1) * u) * q := by
    calc p + 1 = Nat.gcd j (p + 1) * t := ht
      _ = Nat.gcd j (p + 1) * (q * u) := by rw [hu]
      _ = (Nat.gcd j (p + 1) * u) * q := by ring
  have hqdvd : q ∣ p + 1 := by
    refine ⟨Nat.gcd j (p + 1) * u, ?_⟩
    calc p + 1 = (Nat.gcd j (p + 1) * u) * q := he
      _ = q * (Nat.gcd j (p + 1) * u) := by ring
  have hdiv : (p + 1) / q = Nat.gcd j (p + 1) * u := by
    conv_lhs => rw [he]
    exact Nat.mul_div_cancel _ hq.pos
  refine ⟨q, hq, hqdvd, ?_⟩
  rw [hdiv]
  exact dvd_trans hgp (Nat.fib_dvd _ _ ⟨u, rfl⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373774.main := by
  classical
  intro hDensity hTail
  obtain ⟨d, hd, hlim⟩ := hDensity
  let good : ℕ → Finset ℕ := fun n => (Finset.Icc 1 (10 ^ n)).filter IsA000057
  let sifted : ℕ → ℕ → Finset ℕ := fun K n => (Finset.Icc 1 (10 ^ n)).filter (fun p : ℕ =>
    p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
      ∀ q : ℕ, q.Prime → q ≤ K → q ∣ p + 1 → ¬ (p ∣ Nat.fib ((p + 1) / q)))
  let bad : ℕ → ℕ → Finset ℕ := fun K n => (Finset.Icc 1 (10 ^ n)).filter (fun p : ℕ =>
    p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
      ∃ q : ℕ, q.Prime ∧ K < q ∧ q ∣ p + 1 ∧ p ∣ Nat.fib ((p + 1) / q))
  have hsub : ∀ K n, good n ⊆ sifted K n := by
    intro K n p hpv
    obtain ⟨hpI, hpA⟩ := Finset.mem_filter.mp hpv
    obtain ⟨hprime, hfib, hmin⟩ := (isA000057_iff p).mp hpA
    refine Finset.mem_filter.mpr ⟨hpI, hprime, hfib, fun q hq _ hqdvd => ?_⟩
    have hpos : 0 < (p + 1) / q := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos p) hqdvd) hq.pos
    have hlt : (p + 1) / q < p + 1 := Nat.div_lt_self (Nat.succ_pos p) hq.one_lt
    exact hmin _ hpos hlt
  have hdiff : ∀ K n, sifted K n \ good n ⊆ bad K n := by
    intro K n p hpv
    obtain ⟨hs, hng⟩ := Finset.mem_sdiff.mp hpv
    obtain ⟨hpI, hprime, hfib, hsift⟩ := Finset.mem_filter.mp hs
    have hnotmin : ¬ ∀ j : ℕ, 0 < j → j < p + 1 → ¬ p ∣ Nat.fib j := by
      intro hmin
      exact hng (Finset.mem_filter.mpr ⟨hpI, (isA000057_iff p).mpr ⟨hprime, hfib, hmin⟩⟩)
    push_neg at hnotmin
    obtain ⟨j, hj0, hjlt, hpj⟩ := hnotmin
    obtain ⟨q, hq, hqdvd, hqfib⟩ := prime_obstruction hj0 hjlt hfib hpj
    have hKq : K < q := by
      by_contra h
      push_neg at h
      exact hsift q hq h hqdvd hqfib
    exact Finset.mem_filter.mpr ⟨hpI, hprime, hfib, q, hq, hKq, hqdvd, hqfib⟩
  have hlower : ∀ K n, ((good n).card : ℝ) / (piPow n : ℝ) ≤
      ((sifted K n).card : ℝ) / (piPow n : ℝ) := by
    intro K n
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (hsub K n))
      (Nat.cast_nonneg _)
  have hupper : ∀ K n, ((sifted K n).card : ℝ) / (piPow n : ℝ) ≤
      ((good n).card : ℝ) / (piPow n : ℝ) + ((bad K n).card : ℝ) / (piPow n : ℝ) := by
    intro K n
    have hcard : (sifted K n).card ≤ (good n).card + (bad K n).card := by
      calc (sifted K n).card ≤ (sifted K n \ good n).card + (good n).card :=
            Finset.card_le_card_sdiff_add_card
        _ ≤ (bad K n).card + (good n).card :=
            Nat.add_le_add_right (Finset.card_le_card (hdiff K n)) _
        _ = (good n).card + (bad K n).card := Nat.add_comm _ _
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  have htarget : Filter.Tendsto (fun n : ℕ => ((good n).card : ℝ) / (piPow n : ℝ))
      Filter.atTop (nhds ((10 / 19 : ℝ) * artin)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h3 : 0 < ε / 3 := by positivity
    have hK1 : ∀ᶠ K : ℕ in Filter.atTop, dist (d K) ((10 / 19 : ℝ) * artin) < ε / 3 :=
      Metric.tendsto_nhds.mp hlim _ h3
    have hK2 : ∀ᶠ K : ℕ in Filter.atTop, ∀ᶠ n : ℕ in Filter.atTop,
        ((((bad K n).card : ℕ)) : ℝ) / (piPow n : ℝ) < ε / 3 := hTail _ h3
    obtain ⟨K, hKd, hKt⟩ := (hK1.and hK2).exists
    have hdn : ∀ᶠ n : ℕ in Filter.atTop,
        dist ((((sifted K n).card : ℕ) : ℝ) / (piPow n : ℝ)) (d K) < ε / 3 :=
      Metric.tendsto_nhds.mp (hd K) _ h3
    filter_upwards [hdn, hKt] with n hnd hnt
    rw [Real.dist_eq] at hKd hnd ⊢
    have hlo := hlower K n
    have hhi := hupper K n
    obtain ⟨ha1, ha2⟩ := abs_lt.mp hKd
    obtain ⟨hn1, hn2⟩ := abs_lt.mp hnd
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have ha : ∀ n : ℕ, a n = (good n).card := by
    intro n
    simp only [a, good]
  have hfun : (fun n : ℕ => (a n : ℝ) / (piPow n : ℝ)) =
      (fun n : ℕ => ((good n).card : ℝ) / (piPow n : ℝ)) := by
    funext n
    rw [ha n]
  rw [hfun]
  exact htarget

end OMA.R_oeis_a373774_R2
