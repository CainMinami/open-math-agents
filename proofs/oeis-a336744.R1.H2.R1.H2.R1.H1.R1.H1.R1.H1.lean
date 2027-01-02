import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-
oeis-a336744.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1 (9 step pts). GLUE step assembly at main pin
fe395e8b05589ed496d57217d107deeb863bb22d: the step's own reduction
reductions/oeis-a336744.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean (1,562 B, md5 bc3969e6aa8772e210a2d5568bdcf6e9)
and its two children proofs/oeis-a336744.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean and ...R1.H2.lean
(3,304 B md5 3c10ba8ad66cd28aefd8a4ed36cb7fff and 3,330 B md5
1609c5adfb31ed302f78f1c8e84a1378). Every piece is included verbatim apart
from its import lines.

Governance, and why this is the minimal form: the two children both
re-declare the same top-level namespace `A336744Band4` (same helper names
`dsq` / `ssqC` / `chk` / `table`, different `table` values) and both end in
the reserved final `OMA.solution`, so a bare concatenation would collide on
full declaration paths. Each child therefore sits in one enclosing namespace
of its own and its final is renamed; nothing else in any piece is touched, so
every declaration and every internal unqualified reference resolves exactly
as in its own module.

Hard rule 1 (shadow namespaces): clear. The only namespaces any piece
declares are `OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1` and `A336744Band4` - file-local, neither a
Mathlib namespace, and no declaration in any piece carries a dotted name
(the single dotted declaration per child is its own reserved final). The
wrappers can therefore not shadow anything, and no `_root_` pin is needed
anywhere.

Hard rule 2 (heartbeats): there is no `set_option` line in any of the three
pieces - nothing to copy, nothing to raise or drop. The children's kernel
checks are plain `decide +kernel`, verbatim as on main.

End of line: all three pieces are LF on main and the draft is LF.

The step's reduction is inlined rather than imported: a step file's mandated
first import is the parent reduction module, and lint allows only Mathlib
imports after it, so the child modules cannot also be imported. Inlining the
reduction body reproduces the environment the two children were compiled in,
since their only non-Mathlib import is exactly that module.

The assembly theorem at the end applies the reduction's `main` to the two
renamed finals.
-/

/-! #### 1. The step's own reduction, verbatim -/

/-!
Bisect H1 band [6, 156] at b = 81.
-/

namespace OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset OMA.S_oeis_a336744

def H1 : Prop :=
  ∀ b : ℕ, 6 ≤ b → b ≤ 81 → 4 ∣ b → (b ^ 2 + 1).Prime →
    b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →
    ((∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨
      ∃ k U V C : ℕ, 0 < k ∧ 0 < U ∧ 0 < V ∧ 0 < C ∧ b = k * C ∧
        Nat.Coprime U V ∧ U ^ 2 + V ^ 2 = C ^ 2 ∧
        (∃ u v : ℕ, (k * U) * (k * C) + k * V = u ^ 2 + v ^ 2) ∧
        ∀ p : ℕ, p.Prime → p % 4 = 3 → Odd (b.factorization p) → p ∣ k ∧ p ∣ V) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

def H2 : Prop :=
  ∀ b : ℕ, 81 < b → b ≤ 156 → 4 ∣ b → (b ^ 2 + 1).Prime →
    b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →
    ((∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨
      ∃ k U V C : ℕ, 0 < k ∧ 0 < U ∧ 0 < V ∧ 0 < C ∧ b = k * C ∧
        Nat.Coprime U V ∧ U ^ 2 + V ^ 2 = C ^ 2 ∧
        (∃ u v : ℕ, (k * U) * (k * C) + k * V = u ^ 2 + v ^ 2) ∧
        ∀ p : ℕ, p.Prime → p % 4 = 3 → Odd (b.factorization p) → p ∣ k ∧ p ∣ V) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

theorem main : H1 → H2 → OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 b hlo hhi
  by_cases h : b ≤ 81
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! #### child H1 of the step's reduction (final renamed to `m_oeis_a336744_band4_H1`) -/

namespace OMAMergeOeisA336744.H1
/-!
Finite band `6 ≤ b ≤ 81` with `4 ∣ b`. Every such base (not only those meeting the hypotheses)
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

/-- One `(m, t)` per base `8, 12, ..., 80`. -/
def table : List (ℕ × ℕ) :=
  [(20, 1), (29, 1), (13, 6), (10, 26), (160, 2), (180, 1), (400, 1), (89, 2), (145, 8), (294, 10),
  (500, 1), (185, 3), (1156, 2), (1256, 5), (272, 1), (3700, 1), (1037, 1), (5341, 1), (6253, 1)]

theorem table_len : table.length = 19 := by decide +kernel

theorem table_ok : chk 8 table = true := by decide +kernel

end A336744Band4

open A336744Band4 in
theorem m_oeis_a336744_band4_H1 : OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro b _ _ h4 _ _ _ _ _ _
  obtain ⟨c, rfl⟩ := h4
  obtain ⟨m, hm, hp⟩ :=
    chk_spec table 8 (by norm_num) table_ok (c - 2) (by rw [table_len]; omega)
  exact ⟨m, hm, by rwa [show 8 + 4 * (c - 2) = 4 * c by omega] at hp⟩

end OMAMergeOeisA336744.H1

/-! #### child H2 of the step's reduction (final renamed to `m_oeis_a336744_band4_H2`) -/

namespace OMAMergeOeisA336744.H2
/-!
Finite band `82 ≤ b ≤ 156` with `4 ∣ b`. Every such base (not only those meeting the hypotheses)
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

/-- One `(m, t)` per base `84, 88, ..., 156`. -/
def table : List (ℕ × ℕ) :=
  [(6085, 2), (680, 3), (6845, 1), (4394, 3), (5965, 2), (4432, 2), (40, 11), (2770, 3), (509, 6),
  (1901, 8), (5661, 2), (14125, 1), (10625, 1), (1818, 23), (1153, 1), (233, 5), (3770, 2),
  (13000, 3), (232, 7)]

theorem table_len : table.length = 19 := by decide +kernel

theorem table_ok : chk 84 table = true := by decide +kernel

end A336744Band4

open A336744Band4 in
theorem m_oeis_a336744_band4_H2 : OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro b _ _ h4 _ _ _ _ _ _
  obtain ⟨c, rfl⟩ := h4
  obtain ⟨m, hm, hp⟩ :=
    chk_spec table 84 (by norm_num) table_ok (c - 21) (by rw [table_len]; omega)
  exact ⟨m, hm, by rwa [show 84 + 4 * (c - 21) = 4 * c by omega] at hp⟩

end OMAMergeOeisA336744.H2

/-! #### 4. Glue: the reduction's `main` applied to the two children -/

theorem OMA.solution : OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.main OMAMergeOeisA336744.H1.m_oeis_a336744_band4_H1 OMAMergeOeisA336744.H2.m_oeis_a336744_band4_H2
