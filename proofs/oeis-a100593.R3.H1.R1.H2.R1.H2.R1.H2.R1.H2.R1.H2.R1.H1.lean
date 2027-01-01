import OMAReductions.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  [(7, 11), (13, 37), (3, 11), (5, 13), (7, 19), (17, 41), (11, 19), (3, 13),
   (5, 23), (7, 17), (19, 31), (3, 11), (5, 13), (3, 7), (5, 17), (7, 11),
   (3, 13), (5, 11), (7, 13), (3, 19), (5, 11), (7, 13), (43, 79), (11, 17),
   (13, 19), (31, 61), (3, 17), (5, 19), (3, 7), (5, 23), (7, 11), (3, 13),
   (5, 11), (7, 13), (3, 19), (5, 11), (7, 13), (73, 109), (3, 11), (5, 13),
   (7, 31), (3, 17), (5, 11), (7, 13), (23, 29), (11, 17), (13, 19), (3, 29),
   (5, 17), (3, 7), (5, 41), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19),
   (11, 17), (11, 13), (3, 13), (3, 5), (5, 7), (7, 19), (3, 11), (5, 11),
   (7, 13), (17, 29), (11, 17), (3, 13), (3, 5), (5, 7), (7, 19), (11, 29),
   (11, 13), (3, 13), (3, 5)]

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
    let n := 918 + 2 * i.val
    let t := choices.getD i.val (0, 0)
    t.1 < t.2 ∧ t.2 ≤ 109 ∧ good n t.1 ∧ good n t.2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lower upper he
  obtain ⟨a, ha⟩ := he
  let i : Fin 75 := ⟨(n - 918) / 2, by omega⟩
  have e : 918 + 2 * i.val = n := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [e] at h
  obtain ⟨hlt, hbound, ha, _⟩ := h
  obtain ⟨hp, hq, lt, eq⟩ := ha
  exact ⟨_, _, certified hp, certified hq, lt.le, eq⟩
