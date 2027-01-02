-- Credit: @azmiozgen for the sequence statement and @josephabickel for the earlier reduction.
-- Credit: @austinfm for the modular obstruction argument and helpers in #430474.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/430474
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9590144ec8b69a46d05f49cc28f737c2ab7c2225/reductions/oeis-a281622.R1.H3.R1.H1.R1.H1.R1.H1.R1.lean
-- Source: https://oeis.org/A281622
-- Adaptation and new residue certificates by GPT-6.

import OMAReductions.R_oeis_a281622_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open ArithmeticFunction

namespace Aux281622

lemma pow_mod_period {q M L k : ℕ} (hM : 1 < M) (hL : q ^ L % M = 1) :
    q ^ k % M = q ^ (k % L) % M := by
  have hpow : ∀ n : ℕ, (q ^ L) ^ n % M = 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact Nat.mod_eq_of_lt hM
    | succ n ih =>
        rw [pow_succ, Nat.mul_mod, ih, hL, one_mul]
        exact Nat.mod_eq_of_lt hM
  conv_lhs => rw [← Nat.div_add_mod' k L]
  rw [pow_add, Nat.mul_comm (k / L) L, pow_mul, Nat.mul_mod, hpow, one_mul]
  exact Nat.mod_mod _ _

lemma geom_nat (q r : ℕ) :
    (q - 1) * (∑ i ∈ Finset.range r, q ^ i) = q ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hq
        rcases r with _ | r <;> simp
      · have h1 : 1 ≤ q ^ r := Nat.one_le_pow r q hq
        have hmul : (q - 1) * q ^ r + q ^ r = q ^ r * q := by
          calc (q - 1) * q ^ r + q ^ r = ((q - 1) + 1) * q ^ r := by ring
            _ = q * q ^ r := by rw [Nat.sub_add_cancel hq]
            _ = q ^ r * q := by ring
        omega

def okP (q M Lr Ls : ℕ) : Bool :=
  (List.range Lr).all (fun r0 =>
    (List.range Ls).all (fun s0 =>
      !(decide (r0 % 4 = 3)) || !(decide (s0 % 2 = 1)) ||
        !(decide (((q - 1) * (2 ^ s0 - 1)) % M = (q ^ r0 - 1) % M))))

lemma okP_spec {q M Lr Ls r0 s0 : ℕ} (h : okP q M Lr Ls = true)
    (hr : r0 < Lr) (hs : s0 < Ls) (hr4 : r0 % 4 = 3) (hs2 : s0 % 2 = 1) :
    ((q - 1) * (2 ^ s0 - 1)) % M ≠ (q ^ r0 - 1) % M := by
  simp only [okP, List.all_eq_true, List.mem_range] at h
  have h1 := h r0 hr s0 hs
  simpa [hr4, hs2] using h1

lemma residue_cong {q M Lr Ls r s A : ℕ} (hM : 1 < M) (hq : 0 < q)
    (hqL : q ^ Lr % M = 1) (h2L : 2 ^ Ls % M = 1)
    (hid : (q - 1) * A = q ^ r - 1) (hA : A = 2 ^ s - 1) :
    ((q - 1) * (2 ^ (s % Ls) - 1)) % M = (q ^ (r % Lr) - 1) % M := by
  have hp2 : 2 ^ s % M = 2 ^ (s % Ls) % M := pow_mod_period hM h2L
  have hpq : q ^ r % M = q ^ (r % Lr) % M := pow_mod_period hM hqL
  have h2s1 : 2 ^ s - 1 ≡ 2 ^ (s % Ls) - 1 [MOD M] := by
    refine Nat.ModEq.sub (Nat.one_le_pow s 2 (by decide)) (Nat.one_le_pow (s % Ls) 2 (by decide)) ?_ (Nat.ModEq.refl 1)
    exact hp2
  have hmul : (q - 1) * (2 ^ s - 1) ≡ (q - 1) * (2 ^ (s % Ls) - 1) [MOD M] :=
    Nat.ModEq.mul (Nat.ModEq.refl (q - 1)) h2s1
  have hqr : q ^ r - 1 ≡ q ^ (r % Lr) - 1 [MOD M] := by
    refine Nat.ModEq.sub (Nat.one_le_pow r q hq) (Nat.one_le_pow (r % Lr) q hq) ?_ (Nat.ModEq.refl 1)
    exact hpq
  have heq : (q - 1) * (2 ^ s - 1) = q ^ r - 1 := by rw [← hA]; exact hid
  have hEqMod : (q - 1) * (2 ^ s - 1) ≡ q ^ r - 1 [MOD M] := by rw [heq]
  exact (hmul.symm.trans (hEqMod.trans hqr))

lemma mod_kill {q M Lr Ls r s A : ℕ} (hM : 1 < M) (hq : 0 < q) (hLrpos : 0 < Lr) (hLspos : 0 < Ls)
    (h4 : 4 ∣ Lr) (h2 : 2 ∣ Ls)
    (hqL : q ^ Lr % M = 1) (h2L : 2 ^ Ls % M = 1)
    (hok : okP q M Lr Ls = true)
    (hr4 : r % 4 = 3) (hs2 : s % 2 = 1)
    (hid : (q - 1) * A = q ^ r - 1) (hA : A = 2 ^ s - 1) : False := by
  have hr0lt : r % Lr < Lr := Nat.mod_lt _ hLrpos
  have hs0lt : s % Ls < Ls := Nat.mod_lt _ hLspos
  have hr04 : (r % Lr) % 4 = 3 := by rw [Nat.mod_mod_of_dvd r h4]; exact hr4
  have hs02 : (s % Ls) % 2 = 1 := by rw [Nat.mod_mod_of_dvd s h2]; exact hs2
  exact okP_spec hok hr0lt hs0lt hr04 hs02 (residue_cong hM hq hqL h2L hid hA)

lemma alt_sum_zmod4 : ∀ k : ℕ,
    ∑ i ∈ Finset.range (2 * k + 1), (3 : ZMod 4) ^ i = 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have h9 : (3 : ZMod 4) ^ 2 = 1 := by decide
      have h2 : (3 : ZMod 4) ^ (2 * k) = 1 := by
        rw [pow_mul, h9, one_pow]
      have h21 : (3 : ZMod 4) ^ (2 * k + 1) = 3 := by
        rw [pow_succ', h2, mul_one]
      have h22 : (3 : ZMod 4) ^ (2 * k + 2) = 1 := by
        rw [pow_succ', h21]
        decide
      have hk : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
      rw [hk, Finset.sum_range_succ, Finset.sum_range_succ, ih, h21, h22]
      decide

lemma mod4_analysis {q r A : ℕ} (hqodd : q % 2 = 1) (hrodd : r % 2 = 1)
    (hsum : A = ∑ i ∈ Finset.range r, q ^ i) (hA4 : A % 4 = 3) :
    q % 4 = 1 ∧ r % 4 = 3 := by
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hAc : (A : ZMod 4) = 3 := by
    have := (ZMod.natCast_eq_natCast_iff' A 3 4).mpr hA4
    simpa using this
  have hcastsum : (A : ZMod 4) = ∑ i ∈ Finset.range r, (q : ZMod 4) ^ i := by
    rw [hsum]
    simp
  rcases hq4 with hq41 | hq43
  · refine ⟨hq41, ?_⟩
    have hqZ : (q : ZMod 4) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' q 1 4).mpr (by simp [hq41])
      simpa using this
    have hsum1 : ∑ i ∈ Finset.range r, (q : ZMod 4) ^ i = (r : ZMod 4) := by
      simp [hqZ]
    have hrZ : (r : ZMod 4) = (3 : ZMod 4) := by
      rw [← hsum1, ← hcastsum, hAc]
    have := (ZMod.natCast_eq_natCast_iff' r 3 4).mp hrZ
    simpa using this
  · exfalso
    have hqZ : (q : ZMod 4) = 3 := by
      have := (ZMod.natCast_eq_natCast_iff' q 3 4).mpr (by simp [hq43])
      simpa using this
    have hrform : r = 2 * ((r - 1) / 2) + 1 := by omega
    have hsum1 : ∑ i ∈ Finset.range r, (q : ZMod 4) ^ i = 1 := by
      rw [hqZ, hrform]
      exact alt_sum_zmod4 ((r - 1) / 2)
    have : (A : ZMod 4) = 1 := by rw [hcastsum, hsum1]
    rw [hAc] at this
    exact absurd this (by decide)

end Aux281622

open Aux281622

theorem OMA.solution : OMA.R_oeis_a281622_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro q a b hqlo hqhi hqprime hq2 ha2 hrp hqmod hb1 hsp hApr hEq
  have hq3 : 3 ≤ q := by omega
  have hs_le : 2 ≤ b + 1 := by omega
  have hSigQ : sigma 1 (q ^ a) = ∑ i ∈ Finset.range (a + 1), q ^ i :=
    sigma_one_apply_prime_pow hqprime
  have hSig2 : sigma 1 (2 ^ b) = ∑ i ∈ Finset.range (b + 1), 2 ^ i :=
    sigma_one_apply_prime_pow Nat.prime_two
  have hgeom2 : ∑ i ∈ Finset.range (b + 1), 2 ^ i + 1 = 2 ^ (b + 1) :=
    OMA.R_oeis_a281622_R1.geom2 b
  have hA : sigma 1 (q ^ a) = 2 ^ (b + 1) - 1 := by omega
  have hA_lower : 1 + q + q ^ 2 ≤ sigma 1 (q ^ a) := by
    rw [hSigQ]
    have h1 : ∑ i ∈ Finset.range 3, q ^ i ≤ ∑ i ∈ Finset.range (a + 1), q ^ i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      · intro i _ _; exact Nat.zero_le _
    have h2 : ∑ i ∈ Finset.range 3, q ^ i = 1 + q + q ^ 2 := by
      simp [Finset.sum_range_succ]
    rw [← h2]
    exact h1
  have hs3 : 3 ≤ b + 1 := by
    by_contra h
    have hbeq : b + 1 = 2 := by omega
    have hb_eq : b = 1 := by omega
    have hsig2_val : sigma 1 (2 ^ b) = 3 := by
      rw [hb_eq, sigma_one_apply_prime_pow Nat.prime_two]
      simp [Finset.sum_range_succ]
    have h3 : sigma 1 (q ^ a) = 3 := by rw [hEq, hsig2_val]
    have h13 : 13 ≤ 1 + q + q ^ 2 := by nlinarith
    omega
  have hA4 : sigma 1 (q ^ a) % 4 = 3 := by
    have hdiv : 4 ∣ 2 ^ (b + 1) := by
      have hb : b + 1 = (b - 1) + 2 := by omega
      rw [hb, pow_add]
      exact ⟨2 ^ (b - 1), by ring⟩
    obtain ⟨t, ht⟩ := hdiv
    have ht1 : 1 ≤ t := by
      have hp : 0 < 2 ^ (b + 1) := Nat.pow_pos (by decide : 0 < 2)
      omega
    rw [hA, ht]
    omega
  have hqodd : q % 2 = 1 := by
    rcases hqprime.eq_two_or_odd with h | h
    · omega
    · exact h
  have hrodd : (a + 1) % 2 = 1 := by
    rcases hrp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hmod4 := mod4_analysis (q := q) (r := a + 1) (A := sigma 1 (q ^ a))
    hqodd hrodd hSigQ hA4
  obtain ⟨hq4, hr4⟩ := hmod4
  have hsodd : (b + 1) % 2 = 1 := by
    rcases hsp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hid : (q - 1) * sigma 1 (q ^ a) = q ^ (a + 1) - 1 := by
    rw [hSigQ, geom_nat]
  have hAeq : sigma 1 (q ^ a) = 2 ^ (b + 1) - 1 := hA
  have hqmem : q ∈ [89, 97, 101, 109, 113, 137, 149] := by
    have hcheck : (List.range 151).all (fun m =>
        decide ((76 ≤ m ∧ m ≤ 150) → Nat.Prime m → m % 4 = 1 →
          m ∈ [89, 97, 101, 109, 113, 137, 149])) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hcheck q (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at h1
    exact h1 (by omega) hqprime hq4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    exact mod_kill (q := 89) (M := 17) (Lr := 4) (Ls := 8) (r := a + 1) (s := b + 1)
      (A := sigma 1 (89 ^ a)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hr4 hsodd hid hAeq
  · exfalso
    exact mod_kill (q := 97) (M := 37) (Lr := 12) (Ls := 36) (r := a + 1) (s := b + 1)
      (A := sigma 1 (97 ^ a)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hr4 hsodd hid hAeq
  · exfalso
    exact mod_kill (q := 101) (M := 89) (Lr := 8) (Ls := 22) (r := a + 1) (s := b + 1)
      (A := sigma 1 (101 ^ a)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hr4 hsodd hid hAeq
  · exfalso
    exact mod_kill (q := 109) (M := 17) (Lr := 16) (Ls := 8) (r := a + 1) (s := b + 1)
      (A := sigma 1 (109 ^ a)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hr4 hsodd hid hAeq
  · exfalso
    exact mod_kill (q := 113) (M := 5) (Lr := 4) (Ls := 4) (r := a + 1) (s := b + 1)
      (A := sigma 1 (113 ^ a)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hr4 hsodd hid hAeq
  · exfalso
    exact mod_kill (q := 137) (M := 65) (Lr := 12) (Ls := 12) (r := a + 1) (s := b + 1)
      (A := sigma 1 (137 ^ a)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hr4 hsodd hid hAeq
  · exfalso
    exact mod_kill (q := 149) (M := 17) (Lr := 4) (Ls := 8) (r := a + 1) (s := b + 1)
      (A := sigma 1 (149 ^ a)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hr4 hsodd hid hAeq

