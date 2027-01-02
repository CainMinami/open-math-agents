import OMAReductions.R_oeis_a372891_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a372891.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

For each prime `p % 24 = 13` in the window satisfying the condition modulo `17`, `F 3` or `F 4`
is not a square modulo `p`, by the Euler criterion.
-/

namespace P_oeis_a372891_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

/-- `f` holds on `lo, ..., lo + c - 1`; recursion on `c` keeps the arguments small for the kernel. -/
def up (f : ℕ → Bool) (lo c : ℕ) : Bool := Nat.rec true (fun i r => f (lo + i) && r) c

lemma up_sound {f : ℕ → Bool} {lo c : ℕ} (h : up f lo c = true) :
    ∀ n ∈ List.range' lo c, f n = true := by
  induction c with
  | zero => intro n hn; simp at hn
  | succ c ih =>
    intro n hn
    have h' : (f (lo + c) && up f lo c) = true := h
    rw [Bool.and_eq_true] at h'
    have hn' := List.mem_range'_1.1 hn
    rcases Nat.lt_or_ge n (lo + c) with h1 | h1
    · exact ih h'.2 n (List.mem_range'_1.2 ⟨hn'.1, h1⟩)
    · have : n = lo + c := by omega
      rw [this]; exact h'.1

/-- `n` has a proper divisor among the primes up to 61. -/
def hs (n : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].any
    (fun d => Nat.blt d n && Nat.beq (n % d) 0)

lemma hs_sound {n : ℕ} (h : hs n = true) : ¬ n.Prime := by
  intro hp
  obtain ⟨d, hd, hd2⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hd2
  have h2 : 2 ≤ d := (by decide : ∀ d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61], 2 ≤ d) d hd
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hd2.2) with h | h <;> omega

lemma not_sq (q r x : ℕ) (hq : q.Prime) (hqr : q = 2 * r + 1) (h0 : x ^ r % q ≠ 0)
    (h1 : x ^ r % q ≠ 1) : ¬ IsSquare ((x : ℕ) : ZMod q) := by
  rintro ⟨y, hy⟩
  haveI := Fact.mk hq
  have h2 : ((x ^ r : ℕ) : ZMod q) = (y ^ (q - 1)) := by
    rw [Nat.cast_pow, hy, ← sq, ← pow_mul]; congr 1; omega
  by_cases hz : y = 0
  · apply h0
    rw [hz, zero_pow (by have := hq.two_le; omega)] at h2
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  · apply h1
    rw [ZMod.pow_card_sub_one_eq_one hz] at h2
    have h3 : x ^ r ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [h2, Nat.cast_one])
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] at h3


set_option maxRecDepth 20000 in
lemma all : ∀ p ∈ List.range' 601 600, (hs p || !(Nat.beq (p % 24) 13) ||
    !([1, 2, 4, 8, 9, 13, 15, 16].contains (p % 17)) ||
    [3, 4].any (fun i => !(Nat.beq ((2 ^ 2 ^ i + 1) ^ (p / 2) % p) 0) &&
      !(Nat.beq ((2 ^ 2 ^ i + 1) ^ (p / 2) % p) 1))) = true :=
  up_sound (f := fun p => (hs p || !(Nat.beq (p % 24) 13) ||
    !([1, 2, 4, 8, 9, 13, 15, 16].contains (p % 17)) ||
    [3, 4].any (fun i => !(Nat.beq ((2 ^ 2 ^ i + 1) ^ (p / 2) % p) 0) &&
      !(Nat.beq ((2 ^ 2 ^ i + 1) ^ (p / 2) % p) 1)))) (by decide +kernel)

end P_oeis_a372891_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a372891_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p h1 h2 hp _ h3 h4 _ _ _ h5
  have h := P_oeis_a372891_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.all p (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact absurd hp (P_oeis_a372891_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.hs_sound h)
  · simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq] at h
    exact h h3
  · have e : [1, 2, 4, 8, 9, 13, 15, 16].contains (p % 17) = true := by
      rcases h4 with h4 | h4 | h4 | h4 <;> rw [h4] <;> rfl
    rw [e] at h
    exact absurd h (by decide)
  · obtain ⟨i, hi, hg⟩ := List.any_eq_true.1 h
    have hi2 : 2 ≤ i := (by decide : ∀ i ∈ [3, 4], 2 ≤ i) i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq] at hg
    exact P_oeis_a372891_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.not_sq p (p / 2) _ hp (by omega) hg.1 hg.2 (h5 i hi2)
