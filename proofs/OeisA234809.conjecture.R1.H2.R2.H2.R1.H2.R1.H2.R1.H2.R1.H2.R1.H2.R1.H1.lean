import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The reduction by @josephabickel includes H1_holds. Here each input
   has two distinct representations with a bounded smaller prime. -/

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

private def choices : List (ℕ × ℕ) :=
  [(5, 19), (3, 7), (5, 23), (7, 11), (3, 13), (3, 5), (5, 7), (3, 7),
   (5, 11), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (3, 11), (5, 11),
   (7, 13), (17, 23), (11, 17), (3, 13), (5, 23), (7, 17), (19, 37), (11, 29),
   (13, 23), (31, 43), (17, 41), (19, 29), (31, 37), (3, 23), (5, 41), (7, 37),
   (3, 29), (5, 11), (3, 7), (3, 5), (5, 7), (7, 13), (11, 41), (11, 13),
   (13, 19), (17, 47), (17, 19), (19, 31), (23, 53), (23, 29), (31, 37), (3, 29),
   (5, 29), (3, 7), (3, 5), (5, 7), (7, 13), (11, 41), (11, 13), (3, 13),
   (5, 17), (7, 17), (19, 61), (11, 23), (13, 23), (3, 31), (3, 5), (5, 7),
   (7, 31), (11, 23), (11, 13), (3, 13), (5, 17), (7, 17), (19, 43), (3, 11),
   (5, 13), (7, 79), (3, 17), (5, 11), (7, 13), (3, 23), (5, 11), (7, 13),
   (3, 29), (5, 11), (7, 13), (47, 59), (11, 17), (13, 19), (41, 53), (17, 23),
   (19, 31), (3, 47), (5, 23), (7, 31), (3, 53), (5, 11), (3, 7), (3, 5),
   (5, 7), (7, 13), (11, 89), (11, 13), (13, 19), (3, 17), (5, 17), (7, 19),
   (23, 89), (11, 23), (3, 13), (5, 29), (7, 17), (19, 31), (11, 89), (13, 23),
   (3, 37), (5, 17), (7, 19), (31, 43), (3, 11), (5, 13), (7, 37), (17, 29),
   (11, 19), (13, 43), (23, 59), (17, 37), (3, 19), (5, 29), (7, 23), (67, 73),
   (11, 47), (13, 29), (31, 61), (3, 17), (5, 19), (7, 37), (3, 23), (5, 11),
   (3, 7), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (7, 13), (11, 17),
   (11, 13), (3, 13), (5, 17), (7, 17), (19, 31), (11, 23)]

private def good (n p : ℕ) : Prop :=
  let q := 2 * n - p
  passed p = true ∧ passed q = true ∧ p < q ∧ p + q = 2 * n ∧ p * q < max 4001 (n ^ 2 / 2)

private instance (n p : ℕ) : Decidable (good n p) := by
  unfold good
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 150,
    let n := 801 + 1 * i.val
    let t := choices.getD i.val (0, 0)
    t.1 < t.2 ∧ t.2 ≤ 89 ∧ good n t.1 ∧ good n t.2 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lower upper _
  let i : Fin 150 := ⟨(n - 801) / 1, by omega⟩
  have e : 801 + 1 * i.val = n := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [e] at h
  obtain ⟨hlt, hbound, ha, _⟩ := h
  obtain ⟨hp, hq, lt, eq, hm⟩ := ha
  exact ⟨_, _, certified hp, certified hq, lt, eq, hm⟩
