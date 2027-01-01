import OMAReductions.R_oeis_a078496_R1_H1_R1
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
  [(61, 103), (11, 17), (13, 19), (67, 97), (3, 17), (5, 19), (7, 61), (3, 23),
   (5, 11), (7, 13), (3, 29), (5, 11), (7, 13), (41, 47), (11, 17), (13, 19),
   (41, 47), (17, 23), (19, 31), (47, 53), (23, 29), (31, 37), (53, 59), (29, 41),
   (31, 37), (59, 71), (41, 47), (37, 43), (71, 89), (41, 47), (43, 109), (71, 83),
   (47, 53), (61, 127), (83, 89), (53, 59), (3, 61), (5, 83), (7, 59), (61, 67),
   (11, 89), (13, 71), (67, 73), (17, 101), (19, 71), (73, 79), (3, 23), (5, 83),
   (7, 79), (3, 29), (5, 11), (7, 13), (113, 137), (11, 17), (3, 13), (3, 5),
   (5, 7), (7, 19), (11, 47), (11, 13), (3, 13), (5, 17), (7, 17), (19, 31),
   (3, 11), (5, 13), (7, 37), (17, 29), (11, 19), (3, 13), (5, 23), (7, 17),
   (19, 37), (11, 29), (13, 23), (3, 43), (5, 17), (7, 19), (31, 61), (11, 23),
   (13, 43), (3, 37), (3, 5), (5, 7), (7, 43), (3, 11), (5, 11), (3, 7),
   (5, 17), (7, 11), (13, 19), (11, 23), (13, 17), (19, 61), (3, 17), (5, 19),
   (7, 31), (23, 47), (11, 29), (13, 31), (29, 41), (17, 31), (3, 19), (5, 47),
   (7, 23), (43, 103), (3, 11), (5, 13), (7, 31), (17, 47), (11, 19), (13, 37),
   (3, 23), (5, 17), (7, 19), (3, 29), (5, 11), (7, 13), (89, 101), (11, 17),
   (13, 19), (41, 71), (17, 23), (19, 37), (47, 89), (23, 29), (3, 31), (3, 5),
   (5, 7), (7, 31), (11, 59), (11, 13), (3, 13), (5, 17), (7, 17), (19, 43),
   (3, 11), (5, 13), (7, 67), (3, 17), (5, 11), (7, 13), (23, 83), (11, 17),
   (13, 19), (29, 41), (17, 23), (19, 43), (47, 137), (23, 29)]

private def good (n p : ℕ) : Prop :=
  let q := 2 * n - p
  passed p = true ∧ passed q = true ∧ p < q ∧ p + q = 2 * n

private instance (n p : ℕ) : Decidable (good n p) := by
  unfold good
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 150,
    let n := 9796 + 1 * i.val
    let t := choices.getD i.val (0, 0)
    t.1 < t.2 ∧ t.2 ≤ 137 ∧ good n t.1 ∧ good n t.2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a078496_R1_H1_R1.H1 := by
  intro n lower upper _
  let i : Fin 150 := ⟨(n - 9796) / 1, by omega⟩
  have e : 9796 + 1 * i.val = n := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [e] at h
  obtain ⟨hlt, hbound, ha, _⟩ := h
  obtain ⟨hp, hq, lt, eq⟩ := ha
  exact ⟨_, _, certified hp, certified hq, eq.symm⟩
