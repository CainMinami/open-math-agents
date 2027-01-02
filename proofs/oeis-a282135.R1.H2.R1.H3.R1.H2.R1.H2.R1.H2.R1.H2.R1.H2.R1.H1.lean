import OMAReductions.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The reduction by @josephabickel includes H1_holds.
   Give two choices for every index without the compositeness filters. -/

private def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (p % (d + 2) != 0) && trial p d

private theorem trial_sound {p k : ℕ} (h : trial p k = true) :
    ∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → ¬ d ∣ p := by
  induction k with
  | zero => intro d lo hi; omega
  | succ k ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne] at h
    intro d lo hi
    by_cases e : d = k + 2
    · subst d
      exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    exact ih h.2 d lo (by omega)

private def passed (p : ℕ) : Bool :=
  decide (2 ≤ p) && trial p (p.sqrt - 1)

private theorem certified {p : ℕ} (h : passed p = true) : p.Prime := by
  simp only [passed, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d lo hi
  exact trial_sound h.2 d lo (by omega)

private def primeOffsets : List (ℕ × ℕ) :=
  [(2, 6), (3, 7), (1, 4), (1, 2), (2, 3), (3, 4),
   (4, 8), (1, 6), (2, 6), (3, 7), (4, 8), (9, 13),
   (6, 11), (7, 11), (1, 8), (2, 9), (3, 14), (1, 4),
   (1, 2), (1, 2), (2, 3), (3, 4), (4, 6), (6, 7),
   (1, 6), (1, 2), (2, 3), (1, 3), (1, 2), (2, 3),
   (1, 3), (2, 4), (3, 6), (1, 4), (1, 2), (2, 3),
   (3, 4), (4, 8), (1, 6), (2, 6), (1, 3), (2, 4),
   (3, 9), (4, 6), (7, 11), (6, 8), (7, 9), (1, 8),
   (1, 2), (2, 3), (3, 4), (4, 14), (1, 6), (2, 6),
   (3, 7), (1, 4), (2, 9), (3, 6), (1, 4), (1, 2),
   (2, 3), (3, 4), (4, 8), (6, 9), (6, 7), (1, 7),
   (2, 8), (1, 3), (2, 4), (1, 3), (2, 4), (3, 7),
   (1, 4), (2, 7), (1, 3), (2, 4), (3, 8), (4, 6),
   (7, 14), (1, 6), (2, 7), (3, 8), (4, 9), (1, 17),
   (1, 2), (2, 3), (3, 4), (1, 4), (2, 6), (3, 6),
   (4, 7), (8, 9), (6, 9), (1, 7), (1, 2), (1, 2),
   (2, 3), (3, 4), (1, 4), (2, 6), (1, 3), (2, 4),
   (1, 3), (1, 2), (1, 2), (1, 2), (2, 3), (3, 4),
   (4, 6), (1, 6), (1, 2), (2, 3), (3, 4), (4, 9),
   (6, 11), (1, 6), (2, 7), (3, 8), (4, 9), (11, 16),
   (6, 11), (7, 13), (8, 13), (9, 14), (16, 21), (1, 11),
   (2, 17), (3, 13), (4, 14), (1, 21), (2, 6), (3, 7),
   (1, 4), (2, 9), (3, 6), (4, 7), (8, 22), (1, 6),
   (2, 7), (3, 8), (4, 9), (13, 17), (1, 6), (2, 7),
   (1, 3), (1, 2), (2, 3), (1, 3), (2, 4), (3, 6)]

private def represents (n : ℕ) (v : ℕ × ℕ) : Prop :=
  let a := v.1
  let b := v.2
  a < b ∧ b ≤ 22 ∧ passed (6 * a + 5) = true ∧ passed (6 * (n - a - 1) + 5) = true ∧
    passed (6 * b + 5) = true ∧ passed (6 * (n - b - 1) + 5) = true ∧ 951 ≤ n

private instance (n : ℕ) (v : ℕ × ℕ) : Decidable (represents n v) := by
  rcases v with ⟨a, b⟩
  unfold represents
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 150,
    represents (951 + i.val) (primeOffsets.getD i.val (0,0)) := by
  decide +kernel

private theorem project (n : ℕ) (v : ℕ × ℕ) (h : represents n v) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = n := by
  rcases v with ⟨a, b⟩
  have hab := h.1
  have hbound := h.2.1
  have hlow := h.2.2.2.2.2.2
  exact ⟨a, n - a - 1, certified h.2.2.1, certified h.2.2.2.1, by omega, by omega⟩

set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _
  let i : Fin 150 := ⟨(n - 951), by omega⟩
  have e : 951 + i.val = n := by dsimp [i]; omega
  rw [← e]
  exact project (951 + i.val) (primeOffsets.getD i.val (0,0)) (table i)
