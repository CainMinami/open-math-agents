import OMAReductions.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  [(23, 89), (5, 29), (11, 89), (5, 17), (11, 23), (17, 29), (23, 59), (5, 29),
   (11, 47), (17, 41), (23, 47), (5, 29), (5, 11), (11, 17), (5, 17), (11, 23),
   (5, 17), (5, 11), (5, 11), (11, 17), (17, 23), (5, 23), (11, 29), (17, 41),
   (5, 23), (11, 29), (17, 53), (23, 41), (5, 29), (5, 11), (11, 17), (17, 23),
   (5, 23), (5, 11), (11, 17), (17, 23), (23, 29), (5, 29), (11, 41), (5, 17),
   (11, 23), (17, 29), (23, 59), (5, 29), (5, 11), (11, 17), (5, 17), (5, 11),
   (11, 17), (5, 17)]

private def good (n p : ℕ) : Prop :=
  let q := 2 * n - p
  passed p = true ∧ passed q = true ∧ p < q ∧ p + q = 2 * n ∧ p % 6 = 5 ∧ q % 6 = 5

private instance (n p : ℕ) : Decidable (good n p) := by
  unfold good
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 50,
    let n := 905 + 3 * i.val
    let t := choices.getD i.val (0, 0)
    t.1 < t.2 ∧ t.2 ≤ 89 ∧ good n t.1 ∧ good n t.2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lower upper he _ _
  let i : Fin 50 := ⟨(n - 905) / 3, by omega⟩
  have e : 905 + 3 * i.val = n := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [e] at h
  obtain ⟨hlt, hbound, ha, _⟩ := h
  obtain ⟨hp, hq, lt, eq, rp, rq⟩ := ha
  exact ⟨_, _, certified hp, certified hq, rp, rq, eq⟩
