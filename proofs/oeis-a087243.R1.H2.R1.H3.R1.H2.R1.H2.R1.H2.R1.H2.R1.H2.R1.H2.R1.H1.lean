import OMAReductions.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  [(7, 21), (3, 6), (2, 5), (1, 18), (3, 17), (2, 16),
   (1, 18), (17, 18), (13, 16), (12, 16), (11, 25), (10, 13),
   (12, 13), (11, 12), (7, 10), (6, 10), (5, 13), (7, 12),
   (3, 6), (2, 5), (1, 5), (3, 11), (2, 3), (1, 2),
   (1, 5), (5, 7), (3, 6), (2, 3), (1, 2), (1, 3),
   (2, 5), (1, 5), (3, 5), (2, 3), (1, 2), (1, 2),
   (1, 3), (2, 3), (1, 2), (1, 3), (2, 5), (1, 5),
   (3, 5), (2, 3), (1, 2), (1, 2), (1, 10), (3, 10),
   (2, 13), (1, 7), (6, 7), (5, 6), (5, 12), (3, 11),
   (2, 3), (1, 2), (1, 5), (7, 13), (3, 6), (2, 5),
   (1, 6), (3, 5), (2, 13), (1, 3), (2, 6), (1, 5),
   (21, 23), (3, 18), (2, 7), (1, 6), (5, 11), (10, 16),
   (3, 13), (2, 12), (1, 7), (6, 10), (5, 10), (10, 12),
   (3, 7), (2, 6), (1, 5), (5, 6), (3, 5), (2, 3),
   (1, 2), (1, 2), (1, 3), (2, 12), (1, 3), (2, 6),
   (1, 5), (5, 11), (3, 7), (2, 3), (1, 2), (1, 5),
   (3, 6), (2, 3), (1, 2), (1, 3), (2, 5), (1, 6),
   (3, 5), (2, 26), (1, 3), (2, 12), (1, 11), (10, 23),
   (21, 23), (13, 18), (7, 12), (6, 11), (5, 10), (16, 17),
   (3, 13), (2, 7), (1, 6), (5, 10), (11, 12), (3, 10),
   (2, 7), (1, 6), (5, 7), (6, 7), (3, 5), (2, 5),
   (1, 3), (2, 3), (1, 2), (1, 2), (1, 5), (3, 5),
   (2, 3), (1, 2), (1, 2), (1, 5), (16, 18), (3, 7),
   (2, 6), (1, 5), (12, 16), (3, 11), (2, 10), (1, 11),
   (10, 11), (7, 10), (6, 10), (5, 7), (6, 7), (3, 5)]

private def represents (n : ℕ) (v : ℕ × ℕ) : Prop :=
  let a := v.1
  let b := v.2
  a < b ∧ b ≤ 26 ∧ passed (6 * a + 1) = true ∧ passed (6 * (a + n) + 5) = true ∧
    passed (6 * b + 1) = true ∧ passed (6 * (b + n) + 5) = true

private instance (n : ℕ) (v : ℕ × ℕ) : Decidable (represents n v) := by
  rcases v with ⟨a, b⟩
  unfold represents
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 150,
    represents (1217 + i.val) (primeOffsets.getD i.val (0,0)) := by
  decide +kernel

private theorem project (n : ℕ) (v : ℕ × ℕ) (h : represents n v) :
    ∃ a : ℕ, (6 * a + 1).Prime ∧ (6 * (a + n) + 5).Prime := by
  rcases v with ⟨a, b⟩
  exact ⟨a, certified h.2.2.1, certified h.2.2.2.1⟩

set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  let i : Fin 150 := ⟨(n - 1217), by omega⟩
  have e : 1217 + i.val = n := by dsimp [i]; omega
  rw [← e]
  exact project (1217 + i.val) (primeOffsets.getD i.val (0,0)) (table i)
