import OMAReductions.R_mo_461569_R1
import Mathlib

/-!
# Exponent classes modulo `12`

Source: https://mathoverflow.net/questions/461569

Step `mo-461569.R1.H2` asks that `n^2 ≠ 100 * (10^a + 10^b) + 16`. Every modulus
`M ∈ {27, 7, 13, 11, 37, 101}` divides `10^12 - 1`, so modulo `M` the right side depends only on
`a mod 12` and `b mod 12`. For all but `16` of the `144` ordered pairs of classes, one of these
moduli has no square congruent to the right side. These pairs are excluded here (`H1`, theorem
`classes`). The `16` surviving pairs remain as `H2`.
-/

namespace OMA.R_mo_461569_R1_H2_R1

/-- No square hits the class of `100 * (10^a + 10^b) + 16` modulo `M`. -/
private def bad (M a b : ℕ) : Bool :=
  (List.range M).all fun x => (x * x) % M != (100 * (10 ^ a + 10 ^ b) + 16) % M

private lemma bad_sound {M a b n A B : ℕ} (hM : 1 < M) (h12 : 10 ^ 12 % M = 1)
    (ha : A % 12 = a) (hb : B % 12 = b) (hbad : bad M a b = true) :
    n ^ 2 ≠ 100 * (10 ^ A + 10 ^ B) + 16 := by
  intro heq
  have hp : ∀ k, 10 ^ k % M = 10 ^ (k % 12) % M := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k 12, pow_add, pow_mul, Nat.mul_mod,
      Nat.pow_mod (10 ^ 12), h12, one_pow, Nat.mod_eq_of_lt hM, mul_one, Nat.mod_mod]
  have e1 : 10 ^ A ≡ 10 ^ a [MOD M] := by unfold Nat.ModEq; rw [hp A, ha]
  have e2 : 10 ^ B ≡ 10 ^ b [MOD M] := by unfold Nat.ModEq; rw [hp B, hb]
  have eR : 100 * (10 ^ A + 10 ^ B) + 16 ≡ 100 * (10 ^ a + 10 ^ b) + 16 [MOD M] :=
    ((Nat.ModEq.refl 100).mul (e1.add e2)).add rfl
  have eL : (n % M) * (n % M) ≡ n ^ 2 [MOD M] := by
    rw [sq]
    exact (Nat.mod_modEq n M).mul (Nat.mod_modEq n M)
  rw [heq] at eL
  have hx := eL.trans eR
  unfold bad at hbad
  rw [List.all_eq_true] at hbad
  have h := hbad (n % M) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp only [bne_iff_ne, ne_eq] at h
  exact h hx

/-- Every pair of classes either survives or fails one of the six residue tests. -/
private def certB : Bool :=
  (List.range 12).all fun a => (List.range 12).all fun b =>
    decide ((a, b) ∈ ([(1, 5), (1, 11), (5, 1), (5, 5), (5, 7), (5, 8), (5, 11), (7, 5), (7, 11),
      (8, 5), (8, 11), (11, 1), (11, 5), (11, 7), (11, 8), (11, 11)] : List (ℕ × ℕ))) ||
    bad 27 a b || bad 7 a b || bad 13 a b || bad 11 a b || bad 37 a b || bad 101 a b

set_option maxHeartbeats 4000000 in
private lemma certB_true : certB = true := by
  decide +kernel

/-- The exponent classes modulo `12` excluded by a quadratic residue test. -/
def H1 : Prop := ∀ n a b : ℕ, 375501 < n → b ≤ a →
  (a % 12, b % 12) ∉ ([(1, 5), (1, 11), (5, 1), (5, 5), (5, 7), (5, 8), (5, 11), (7, 5), (7, 11),
    (8, 5), (8, 11), (11, 1), (11, 5), (11, 7), (11, 8), (11, 11)] : List (ℕ × ℕ)) →
  n^2 ≠ 100*(10^a + 10^b) + 16

/-- The sixteen surviving exponent classes modulo `12`. -/
def H2 : Prop := ∀ n a b : ℕ, 375501 < n → b ≤ a →
  (a % 12, b % 12) ∈ ([(1, 5), (1, 11), (5, 1), (5, 5), (5, 7), (5, 8), (5, 11), (7, 5), (7, 11),
    (8, 5), (8, 11), (11, 1), (11, 5), (11, 7), (11, 8), (11, 11)] : List (ℕ × ℕ)) →
  n^2 ≠ 100*(10^a + 10^b) + 16

theorem classes : H1 := by
  intro n a b _ _ hn
  have hc := certB_true
  simp only [certB, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc (a % 12) (Nat.mod_lt a (by norm_num)) (b % 12) (Nat.mod_lt b (by norm_num)) with
    (((((h | h) | h) | h) | h) | h) | h
  · exact absurd h hn
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h

theorem main : H1 → H2 → OMA.R_mo_461569_R1.H2 := by
  intro h1 h2 n a b hn hab
  by_cases h : (a % 12, b % 12) ∈ ([(1, 5), (1, 11), (5, 1), (5, 5), (5, 7), (5, 8), (5, 11),
      (7, 5), (7, 11), (8, 5), (8, 11), (11, 1), (11, 5), (11, 7), (11, 8), (11, 11)] :
      List (ℕ × ℕ))
  · exact h2 n a b hn hab h
  · exact h1 n a b hn hab h

end OMA.R_mo_461569_R1_H2_R1
