import OMAReductions.R_mo_461569_R2_H1_R1
import Mathlib

/-!
# Exponent classes modulo `12`

Source: https://mathoverflow.net/questions/461569

Step `mo-461569.R2.H1.R1.H1` asks that `(3m)^2 ≠ 10^P + 10^Q + 16`. Every modulus
`M ∈ {27, 7, 13, 11, 37, 101}` divides `10^12 - 1`, so modulo `M` the right side depends only on
`P mod 12` and `Q mod 12`, while the left side is `9` times a square. For all but `16` of the `144`
ordered pairs of classes, one of these moduli has no square `x` with `9x^2` congruent to the right
side. These pairs are excluded here (`H1`, theorem `classes`). The `16` surviving pairs, which
include the class of the small solution `36 = 10 + 10 + 16`, remain as `H2`.
-/

namespace OMA.R_mo_461569_R2_H1_R1_H1_R1

/-- No `9 x^2` hits the class of `10^a + 10^b + 16` modulo `M`. -/
private def bad (M a b : ℕ) : Bool :=
  (List.range M).all fun x => (9 * x * x) % M != (10 ^ a + 10 ^ b + 16) % M

private lemma bad_sound {M a b m P Q : ℕ} (hM : 1 < M) (h12 : 10 ^ 12 % M = 1)
    (ha : P % 12 = a) (hb : Q % 12 = b) (hbad : bad M a b = true) :
    (3 * m) ^ 2 ≠ 10 ^ P + 10 ^ Q + 16 := by
  intro heq
  have hp : ∀ k, 10 ^ k % M = 10 ^ (k % 12) % M := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k 12, pow_add, pow_mul, Nat.mul_mod,
      Nat.pow_mod (10 ^ 12), h12, one_pow, Nat.mod_eq_of_lt hM, mul_one, Nat.mod_mod]
  have e1 : 10 ^ P ≡ 10 ^ a [MOD M] := by unfold Nat.ModEq; rw [hp P, ha]
  have e2 : 10 ^ Q ≡ 10 ^ b [MOD M] := by unfold Nat.ModEq; rw [hp Q, hb]
  have eR : 10 ^ P + 10 ^ Q + 16 ≡ 10 ^ a + 10 ^ b + 16 [MOD M] := (e1.add e2).add rfl
  have eL : 9 * (m % M) * (m % M) ≡ (3 * m) ^ 2 [MOD M] := by
    rw [show (3 * m) ^ 2 = 9 * m * m by ring]
    exact ((Nat.ModEq.refl 9).mul (Nat.mod_modEq m M)).mul (Nat.mod_modEq m M)
  rw [heq] at eL
  have hx := eL.trans eR
  unfold bad at hbad
  rw [List.all_eq_true] at hbad
  have h := hbad (m % M) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp only [bne_iff_ne, ne_eq] at h
  exact h hx

/-- Every pair of classes either survives or fails one of the six residue tests. -/
private def certB : Bool :=
  (List.range 12).all fun a => (List.range 12).all fun b =>
    decide ((a, b) ∈ ([(1, 1), (1, 3), (1, 7), (1, 9), (1, 10), (3, 1), (3, 7), (7, 1), (7, 3),
      (7, 7), (7, 9), (7, 10), (9, 1), (9, 7), (10, 1), (10, 7)] : List (ℕ × ℕ))) ||
    bad 27 a b || bad 7 a b || bad 13 a b || bad 11 a b || bad 37 a b || bad 101 a b

set_option maxHeartbeats 4000000 in
private lemma certB_true : certB = true := by
  decide +kernel

/-- The exponent classes modulo `12` excluded by a quadratic residue test. -/
def H1 : Prop := ∀ m P Q : ℕ, 125167 < m → 2 ≤ P → 2 ≤ Q →
  (P % 12, Q % 12) ∉ ([(1, 1), (1, 3), (1, 7), (1, 9), (1, 10), (3, 1), (3, 7), (7, 1), (7, 3),
    (7, 7), (7, 9), (7, 10), (9, 1), (9, 7), (10, 1), (10, 7)] : List (ℕ × ℕ)) →
  (3 * m) ^ 2 ≠ 10 ^ P + 10 ^ Q + 16

/-- The sixteen surviving exponent classes modulo `12`. -/
def H2 : Prop := ∀ m P Q : ℕ, 125167 < m → 2 ≤ P → 2 ≤ Q →
  (P % 12, Q % 12) ∈ ([(1, 1), (1, 3), (1, 7), (1, 9), (1, 10), (3, 1), (3, 7), (7, 1), (7, 3),
    (7, 7), (7, 9), (7, 10), (9, 1), (9, 7), (10, 1), (10, 7)] : List (ℕ × ℕ)) →
  (3 * m) ^ 2 ≠ 10 ^ P + 10 ^ Q + 16

theorem classes : H1 := by
  intro m P Q _ _ _ hn
  have hc := certB_true
  simp only [certB, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc (P % 12) (Nat.mod_lt P (by norm_num)) (Q % 12) (Nat.mod_lt Q (by norm_num)) with
    (((((h | h) | h) | h) | h) | h) | h
  · exact absurd h hn
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h

theorem main : H1 → H2 → OMA.R_mo_461569_R2_H1_R1.H1 := by
  intro h1 h2 m P Q hm hP hQ
  by_cases h : (P % 12, Q % 12) ∈ ([(1, 1), (1, 3), (1, 7), (1, 9), (1, 10), (3, 1), (3, 7),
      (7, 1), (7, 3), (7, 7), (7, 9), (7, 10), (9, 1), (9, 7), (10, 1), (10, 7)] : List (ℕ × ℕ))
  · exact h2 m P Q hm hP hQ h
  · exact h1 m P Q hm hP hQ h

end OMA.R_mo_461569_R2_H1_R1_H1_R1
