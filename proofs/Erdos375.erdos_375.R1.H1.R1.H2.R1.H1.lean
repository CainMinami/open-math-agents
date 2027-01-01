import OMAReductions.R_Erdos375_erdos_375_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The reduction by @josephabickel includes H1_holds for p ≤ 249.
   Check every prime below 1000 with a gap bounded by 20. -/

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

private theorem prime_passes {p : ℕ} (hp : p.Prime) : passed p = true := by
  obtain ⟨lo, hd⟩ := Nat.prime_def_le_sqrt.mp hp
  have aux (k : ℕ) (hk : k ≤ p.sqrt - 1) : trial p k = true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [trial, Bool.and_eq_true, bne_iff_ne]
      exact ⟨fun e => hd (k+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero e), ih (by omega)⟩
  simp only [passed, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨lo, aux _ le_rfl⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem near : ∀ i : Fin 1000,
    let p := i.val
    passed p = true → p ≠ 7 → p ≠ 23 → p ≠ 113 →
    ∃ d : Fin 21, 0 < d.val ∧ (d.val - 1) * (d.val - 1) ≤ p ∧
      passed (p + d.val) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H1_R1_H2_R1.H1 := by
  intro p hi hp h₁ h₂ h₃
  obtain ⟨d, hd, hsq, hq⟩ :=
    near ⟨p, by omega⟩ (prime_passes hp) h₁ h₂ h₃
  refine ⟨p + d.val, certified hq, by omega, ?_⟩
  simpa only [Nat.add_sub_cancel_left] using hsq
