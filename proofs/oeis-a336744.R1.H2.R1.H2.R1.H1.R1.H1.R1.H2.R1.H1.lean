import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Finite band `157 ≤ b ≤ 306` with `4 ∣ b`. Every such base (not only those meeting the hypotheses)
has a periodic point `m ≠ 1` of the digit-square-sum map. A table lists one `(m, t)` per base, and a
structurally recursive copy of `Ssq` checks each cycle in one kernel decision.
-/

namespace A336744Band4

open OMA.S_oeis_a336744

/-- Digit-square sum with structural fuel. -/
def dsq (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if x = 0 then 0 else (x % b) ^ 2 + dsq b k (x / b)

theorem dsq_eq {b : ℕ} (hb : 2 ≤ b) : ∀ k x, x < 2 ^ k → dsq b k x = Ssq b x := by
  intro k
  induction k with
  | zero => intro x hx; simp at hx; subst hx; simp [dsq, Ssq]
  | succ k ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp [dsq, Ssq]
    · have hdiv : x / b < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [pow_succ] at hx
        calc x < 2 ^ k * 2 := hx
          _ ≤ 2 ^ k * b := Nat.mul_le_mul_left _ hb
      simp only [dsq, if_neg h0, ih (x / b) hdiv, Ssq]
      rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero h0)]
      simp

/-- Computable copy of `Ssq b`. -/
def ssqC (b x : ℕ) : ℕ := dsq b (x + 1) x

theorem lt_pow2 : ∀ x : ℕ, x < 2 ^ (x + 1) := by
  intro x
  induction x with
  | zero => norm_num
  | succ x ih => rw [pow_succ]; omega

theorem ssqC_eq {b : ℕ} (hb : 2 ≤ b) : ssqC b = Ssq b := by
  funext x
  exact dsq_eq hb (x + 1) x (lt_pow2 x)

/-- Check the cycle table for bases `b, b + 4, b + 8, ...`. -/
def chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | b, (m, t) :: rest =>
    (decide (2 ≤ m) && decide (1 ≤ t) && (ssqC b)^[t] m == m) && chk (b + 4) rest

theorem chk_spec : ∀ (L : List (ℕ × ℕ)) (b : ℕ), 2 ≤ b → chk b L = true →
    ∀ i < L.length, ∃ m : ℕ, m ≠ 1 ∧ PerPt (b + 4 * i) m := by
  intro L
  induction L with
  | nil => intro b _ _ i hi; simp at hi
  | cons e rest ih =>
    obtain ⟨m, t⟩ := e
    intro b hb h i hi
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hm, ht⟩, hc⟩, hr⟩ := h
    rcases i with _ | i
    · refine ⟨m, by omega, by omega, t, ht, ?_⟩
      rw [Nat.mul_zero, Nat.add_zero, ← ssqC_eq hb]
      exact hc
    · have hi' : i < rest.length := by simpa using hi
      obtain ⟨m', hm', hp⟩ := ih (b + 4) (by omega) hr i hi'
      exact ⟨m', hm', by rwa [show b + 4 * (i + 1) = b + 4 + 4 * i by ring]⟩

/-- One `(m, t)` per base `160, 164, ..., 304`. -/
def table : List (ℕ × ℕ) :=
  [(386, 10), (2249, 4), (18225, 1), (12125, 1), (4357, 5), (11273, 2), (16498, 6), (1602, 5),
  (36500, 1), (2665, 8), (22100, 1), (1018, 10), (4505, 3), (25000, 4), (32500, 1), (45385, 2),
  (2368, 15), (47489, 1), (19600, 1), (2098, 6), (38070, 3), (8212, 3), (1810, 3), (1040, 1),
  (7312, 2), (5317, 2), (656, 3), (67600, 1), (59405, 1), (71825, 1), (3700, 3), (51005, 3),
  (22313, 4), (27428, 17), (53425, 1), (39481, 3), (6, 8)]

theorem table_len : table.length = 37 := by decide +kernel

theorem table_ok : chk 160 table = true := by decide +kernel

end A336744Band4

open A336744Band4 in
theorem OMA.solution : OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro b _ _ _ h4 _ _ _ _ _ _
  obtain ⟨c, rfl⟩ := h4
  obtain ⟨m, hm, hp⟩ :=
    chk_spec table 160 (by norm_num) table_ok (c - 40) (by rw [table_len]; omega)
  exact ⟨m, hm, by rwa [show 160 + 4 * (c - 40) = 4 * c by omega] at hp⟩
