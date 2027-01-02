import OMAReductions.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  [(7, 31), (13, 37), (7, 19), (13, 103), (19, 31), (37, 61), (7, 31), (13, 37),
   (19, 43), (61, 139), (7, 31), (7, 13), (13, 19), (7, 19), (13, 31), (7, 19),
   (7, 13), (7, 13), (13, 19), (19, 31), (7, 31), (13, 31), (19, 37), (7, 43),
   (13, 31), (19, 37), (43, 61), (7, 31), (7, 13), (13, 19), (19, 67), (7, 31),
   (7, 13), (13, 19), (19, 43), (31, 79), (7, 31), (13, 37), (7, 19), (13, 73),
   (19, 31), (37, 61), (7, 31), (7, 13), (13, 19), (7, 19), (7, 13), (13, 19),
   (7, 19), (13, 31)]

private def good (n p : ℕ) : Prop :=
  let q := 2 * n - p
  passed p = true ∧ passed q = true ∧ p < q ∧ p + q = 2 * n ∧ p % 6 = 1 ∧ q % 6 = 5

private instance (n p : ℕ) : Decidable (good n p) := by
  unfold good
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 50,
    let n := 909 + 3 * i.val
    let t := choices.getD i.val (0, 0)
    t.1 < t.2 ∧ t.2 ≤ 139 ∧ good n t.1 ∧ good n t.2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lower upper he
  let i : Fin 50 := ⟨(n - 909) / 3, by omega⟩
  have e : 909 + 3 * i.val = n := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [e] at h
  obtain ⟨hlt, hbound, ha, _⟩ := h
  obtain ⟨hp, hq, lt, eq, rp, rq⟩ := ha
  exact ⟨_, _, certified hp, certified hq, rp, rq, eq⟩
