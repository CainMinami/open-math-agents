import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Finite band `612 < b ≤ 1224` with `4 ∣ b`. Every such base (not only those meeting the hypotheses) has a
periodic point `m ≠ 1` of the digit-square-sum map. A table lists one `(m, t)` per base, and a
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

/-- One `(m, t)` per base `616, 620, ..., 1224`. -/
def table : List (ℕ × ℕ) :=
  [(5746, 4), (157, 20), (302293, 2), (47345, 3), (30725, 3), (1445, 103), (43210, 2), (244493, 2),
  (61851, 15), (12932, 37), (102050, 2), (191845, 3), (229450, 2), (109840, 1), (199300, 2),
  (68833, 4), (11540, 23), (35989, 3), (140066, 6), (142985, 2), (82493, 3), (3562, 106),
  (78682, 11), (432125, 1), (409690, 3), (850, 97), (8250, 31), (333485, 4), (16946, 80), (201, 189),
  (375700, 1), (21136, 6), (80189, 7), (31700, 2), (125, 32), (17552, 7), (580, 202), (545, 453),
  (89525, 2), (582205, 1), (16498, 2), (36531, 8), (70138, 2), (184925, 2), (3006, 47), (673, 349),
  (336400, 1), (1566, 365), (250, 194), (41, 3), (382325, 2), (10946, 5), (585325, 1), (1125, 655),
  (250000, 1), (623125, 2), (1445, 17), (636637, 1), (143821, 2), (128125, 1), (166457, 2),
  (3041, 118), (3338, 182), (8020, 52), (7421, 15), (261677, 3), (634, 58), (11987, 46), (585650, 2),
  (269165, 3), (21425, 8), (215547, 6), (93893, 30), (5946, 111), (2000, 36), (64490, 28),
  (19777, 26), (110449, 3), (650000, 1), (28125, 1), (424, 240), (122525, 1), (179140, 3),
  (63002, 3), (404260, 2), (267325, 2), (26565, 163), (32491, 62), (855985, 1), (350, 151),
  (589077, 2), (7738, 87), (92941, 2), (9040, 8), (23125, 34), (615130, 2), (100, 2), (53050, 13),
  (26962, 23), (204829, 1), (503540, 3), (101, 2), (16, 4), (324490, 2), (603200, 1), (17348, 105),
  (323194, 14), (9122, 255), (666185, 3), (386920, 4), (39665, 3), (669701, 3), (10613, 78),
  (528125, 1), (20530, 50), (6757, 3), (14845, 54), (1048645, 2), (819026, 2), (1020340, 2),
  (363301, 2), (549874, 7), (111962, 2), (275665, 3), (26889, 10), (759425, 1), (13856, 6),
  (253940, 7), (1185850, 2), (35706, 23), (350701, 3), (5780, 19), (718002, 2), (884500, 1),
  (1177709, 1), (6148, 45), (183685, 17), (1074035, 2), (272845, 2), (1364305, 1), (1229306, 2),
  (188603, 4), (152164, 2), (289250, 2), (87741, 47), (499525, 2), (625, 49), (754, 36),
  (1367845, 4), (552245, 2), (31981, 2), (126, 187), (26826, 23)]

theorem table_len : table.length = 153 := by decide +kernel

theorem table_ok : chk 616 table = true := by decide +kernel

end A336744Band4

open A336744Band4 in
theorem OMA.solution : OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro b h1 h2 h4 _ _ _ _ _ _
  obtain ⟨c, rfl⟩ := h4
  obtain ⟨m, hm, hp⟩ :=
    chk_spec table 616 (by norm_num) table_ok (c - 154) (by rw [table_len]; omega)
  exact ⟨m, hm, by rwa [show 616 + 4 * (c - 154) = 4 * c by omega] at hp⟩
