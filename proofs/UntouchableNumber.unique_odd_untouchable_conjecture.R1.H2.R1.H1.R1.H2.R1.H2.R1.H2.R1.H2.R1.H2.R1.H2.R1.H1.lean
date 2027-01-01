import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  [(13, 19), (23, 41), (17, 23), (19, 37), (29, 41), (13, 23), (13, 31), (17, 47),
   (17, 19), (19, 31), (23, 41), (13, 23), (13, 37), (17, 29), (17, 19), (13, 19),
   (23, 53), (17, 23), (19, 37), (29, 41), (23, 29), (31, 43), (47, 83), (29, 37),
   (13, 31), (41, 53), (13, 17), (13, 19), (17, 47), (13, 17), (19, 43), (17, 23),
   (13, 19), (31, 67), (17, 23), (13, 19), (31, 37), (17, 23), (19, 31), (13, 37),
   (23, 29), (17, 31), (13, 19), (29, 41), (17, 23), (13, 19), (41, 47), (17, 23),
   (19, 31), (41, 47), (23, 29), (31, 37), (47, 53), (29, 41), (31, 37), (53, 59),
   (13, 41), (13, 37), (17, 59), (17, 19), (19, 43), (23, 71), (13, 23), (61, 109),
   (17, 29), (19, 29), (13, 31), (23, 83), (17, 37), (19, 37), (29, 41), (13, 23),
   (43, 67), (17, 47), (13, 19)]

private def good (n p : ℕ) : Prop :=
  let q := n - p
  passed p = true ∧ passed q = true ∧ p < q ∧ p + q = n ∧ 13 ≤ p

private instance (n p : ℕ) : Decidable (good n p) := by
  unfold good
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 75,
    let n := 1052 + 2 * i.val
    let t := choices.getD i.val (0, 0)
    t.1 < t.2 ∧ t.2 ≤ 109 ∧ good n t.1 ∧ good n t.2 := by
  decide +kernel

theorem OMA.solution : OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lower upper he _ _ _ _
  let i : Fin 75 := ⟨(n - 1052) / 2, by omega⟩
  have e : 1052 + 2 * i.val = n := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [e] at h
  obtain ⟨hlt, hbound, ha, _⟩ := h
  obtain ⟨hp, hq, lt, eq, hl⟩ := ha
  exact ⟨_, _, certified hp, certified hq, hl, lt, eq⟩
