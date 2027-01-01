import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1_H2_R1

/-!
# Pollock tetrahedral R3.H2.R1.H2.R1.H1

Bit-mask certificate for five tetrahedral terms on the interval
39483 <= n <= 78964 using adjacent-center witnesses.
-/

-- Credit: @Qwert-ly

section
open Classical
open PollocksConjecture

namespace PollockBits

-- A bit at n records a representation of n. A shift adds a term to every
-- representation at once, and a union preserves either choice of witness.
theorem unshift {s t n : ℕ} (h : (s <<< t).testBit n = true) :
    ∃ m : ℕ, s.testBit m = true ∧ n = t + m := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff] at h
  exact ⟨n - t, h.2, (Nat.add_sub_of_le (of_decide_eq_true h.1)).symm⟩

def squares (s r : ℕ) : ℕ → ℕ
  | 0 => s
  | i + 1 => squares s r i ||| (s <<< (r * ((i + 1) * (i + 1))))

theorem fromSquares {s r b n : ℕ} (h : (squares s r b).testBit n = true) :
    ∃ x : ℕ, x ≤ b ∧ ∃ m : ℕ, s.testBit m = true ∧ n = r * x ^ 2 + m := by
  induction b with
  | zero => exact ⟨0, Nat.le_refl _, n, h, by simp⟩
  | succ i ih =>
    rw [squares, Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · obtain ⟨x, hx, hm⟩ := ih h
      exact ⟨x, Nat.le_succ_of_le hx, hm⟩
    · obtain ⟨m, hm, he⟩ := unshift h
      exact ⟨i + 1, Nat.le_refl _, m, hm, by rw [pow_two]; exact he⟩

-- Balanced union. Repeated leaves when the width is not a power of two
-- are harmless. Only the implication from membership to a witness is needed.
def tree (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => f a
  | d + 1, a, b =>
    tree f d a ((a + b) / 2) ||| tree f d ((a + b) / 2) b

theorem fromTree {f : ℕ → ℕ} {d a b n : ℕ} (h : (tree f d a b).testBit n = true) :
    ∃ i : ℕ, (f i).testBit n = true := by
  induction d generalizing a b with
  | zero => exact ⟨a, h⟩
  | succ d ih =>
    rw [tree, Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact @ih _ _ h
    · exact @ih _ _ h

def center (c : ℕ) : ℕ :=
  squares (squares 1 (c + 1) c) (c + 2) (c + 1) <<<
    (2 * tetrahedral c + 2 * tetrahedral (c + 1))

def pairs : ℕ := tree center 6 0 48

def sums : ℕ := tree (fun k => pairs <<< tetrahedral k) 7 0 77

theorem extract {n : ℕ} (h : sums.testBit n = true) :
    ∃ k c x y : ℕ, x ≤ c ∧ y ≤ c + 1 ∧
      n = tetrahedral k + 2 * tetrahedral c + 2 * tetrahedral (c + 1) +
        ((c + 1) * x ^ 2 + (c + 2) * y ^ 2) := by
  unfold sums at h
  obtain ⟨k, hk⟩ := fromTree h
  obtain ⟨m, hm, hn⟩ := unshift hk
  unfold pairs at hm
  obtain ⟨c, hc⟩ := fromTree hm
  unfold center at hc
  obtain ⟨p, hp, em⟩ := unshift hc
  obtain ⟨y, hy, q, hq, ep⟩ := fromSquares hp
  obtain ⟨x, hx, z, hz, eqn⟩ := fromSquares hq
  refine ⟨k, c, x, y, hx, hy, ?_⟩
  rw [hn, em, ep, eqn, Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz]
  ring

def mask (w : ℕ) : ℕ := (1 <<< w) - 1

-- Check half-open intervals by comparing all bits of each chunk at once.
def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, a, b => ((sums >>> a) &&& mask (b - a)) == mask (b - a)
  | d + 1, a, b =>
    checkRange d a ((a + b) / 2) && checkRange d ((a + b) / 2) b

theorem readRange {d a b n : ℕ} (h : checkRange d a b = true)
    (ha : a ≤ n) (hb : n < b) : sums.testBit n = true := by
  induction d generalizing a b with
  | zero =>
    rw [checkRange, Nat.beq_eq_true_eq] at h
    have bit : ((sums >>> a) &&& mask (b - a)).testBit (n - a) = true := by
      rw [h, mask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (Nat.sub_lt_sub_right ha hb)
    rw [Nat.testBit_and, Bool.and_eq_true_iff, Nat.testBit_shiftRight,
      Nat.add_sub_of_le ha] at bit
    exact bit.1
  | succ d ih =>
    rw [checkRange, Bool.and_eq_true_iff] at h
    rcases Nat.lt_or_ge n ((a + b) / 2) with hl | hr
    · exact @ih _ _ h.1 ha hl
    · exact @ih _ _ h.2 hr hb

theorem covered : checkRange 3 39483 78965 = true := by
  decide +kernel

end PollockBits
end

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hit := PollockBits.readRange (n := n) PollockBits.covered hlo (Nat.lt_succ_of_le hhi)
  obtain ⟨k, c, x, y, hx, hy, he⟩ := PollockBits.extract hit
  refine ⟨k, c, (c + 1) * x ^ 2 + (c + 2) * y ^ 2, x, y, hx, hy, he, ?_, ?_, rfl⟩
  · rw [show (c + 1) * x ^ 2 + (c + 2) * y ^ 2 =
        y ^ 2 + (c + 1) * (x ^ 2 + y ^ 2) by ring, Nat.add_mul_mod_self_left]
  · rw [show (c + 1) * x ^ 2 + (c + 2) * y ^ 2 + x ^ 2 =
        (c + 2) * (x ^ 2 + y ^ 2) by ring, Nat.mul_mod_right]
