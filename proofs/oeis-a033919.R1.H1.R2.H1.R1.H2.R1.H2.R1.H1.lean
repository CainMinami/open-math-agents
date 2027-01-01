import OMAReductions.R_oeis_a033919_R1_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The reduction by @josephabickel proves H1_holds for k ≡ 1 mod 4.
   This separate calculation covers both odd classes with 1 ≤ m ≤ 19. -/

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

private def exponents : List ℕ :=
  [4, 2, 1, 8, 2, 1, 2, 1, 1, 6, 5, 3, 4, 2, 1, 4, 3, 3, 2, 1, 1, 2, 1, 13, 2,
   1, 3, 2, 1, 1, 4, 6, 3, 4, 2, 1, 2, 1, 5, 2, 1, 3, 4, 2, 1, 8, 3, 5, 2, 1,
   3, 4, 2, 1, 6, 3, 19, 2, 1, 3, 8, 2, 1, 4, 2, 1, 6, 2, 1, 2, 1, 3, 4, 2, 1]

set_option maxRecDepth 4000 in
private theorem table : ∀ i : Fin 75,
    let m := exponents.getD i.val 0
    1 ≤ m ∧ m ≤ 19 ∧ passed (601 + 2 * i.val + 2 ^ m) = true := by
  decide +kernel

private theorem bothClasses (k : ℕ) (lo : 600 < k) (hi : k ≤ 750) (ho : k % 2 = 1) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 19 ∧ (k + 2 ^ m).Prime := by
  let i : Fin 75 := ⟨(k - 601) / 2, by omega⟩
  have e : 601 + 2 * i.val = k := by dsimp [i]; omega
  have h := table i
  dsimp only at h
  rw [e] at h
  exact ⟨_, h.1, h.2.1, certified h.2.2⟩

theorem OMA.solution : OMA.R_oeis_a033919_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi h _
  obtain ⟨m, _, _, hp⟩ := bothClasses k lo hi (by omega)
  exact ⟨m, hp⟩
