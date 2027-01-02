import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
  [(11, 19), (13, 73), (3, 23), (5, 17), (3, 7), (5, 29), (7, 11), (13, 37),
   (11, 41), (13, 17), (3, 19), (5, 17), (7, 19), (37, 97), (3, 11), (5, 13),
   (7, 31), (3, 17), (5, 11), (7, 13), (23, 59), (11, 17), (13, 19), (29, 41),
   (17, 23), (3, 19), (5, 47), (7, 23), (31, 67), (11, 41), (13, 29), (31, 37),
   (17, 47), (19, 41), (37, 43), (23, 53), (41, 47), (43, 73), (29, 59), (31, 47),
   (79, 103), (3, 101), (5, 37), (7, 61), (41, 71), (11, 43), (13, 61), (47, 89),
   (17, 71), (3, 19), (3, 5), (5, 7), (7, 73), (11, 59), (11, 13), (13, 31),
   (17, 107), (17, 19), (19, 37), (3, 23), (5, 23), (7, 43), (3, 29), (5, 11),
   (7, 13), (83, 113), (11, 17), (3, 13), (5, 41), (7, 17), (19, 43), (3, 11),
   (5, 13), (7, 31), (17, 53)]

private def good (n p : ℕ) : Prop :=
  let q := n - p
  passed p = true ∧ passed q = true ∧ p < q ∧ p + q = n

private instance (n p : ℕ) : Decidable (good n p) := by
  unfold good
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 75,
    let n := 156702 + 2 * i.val
    let t := choices.getD i.val (0, 0)
    t.1 < t.2 ∧ t.2 ≤ 113 ∧ good n t.1 ∧ good n t.2 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n lower upper _ he _
  obtain ⟨a, ha⟩ := he
  let i : Fin 75 := ⟨(n - 156702) / 2, by omega⟩
  have e : 156702 + 2 * i.val = n := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [e] at h
  obtain ⟨hlt, hbound, ha, _⟩ := h
  obtain ⟨hp, hq, lt, eq⟩ := ha
  exact ⟨_, _, certified hp, certified hq, eq, by omega⟩
