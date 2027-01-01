import OMAReductions.R_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Idea.  For n in (2000, 4000] the only position that can be a new record of the first
differences `diff n = a n - a (n-1)` is n = 2661.  Indeed `diff 1323 = 1321`, and a
finite scan of `a` from 2 to 4000 shows `diff m ≤ 1321` for every 2000 < m ≤ 4000 with
m ≠ 2661; so a record in that range must have m = 2661.  Then m = 2658 + 3,
6 ∣ 2658 and a 2658 = 2 * 2658, checked directly.
-/

namespace Aux

open OMA.S_oeis_a166945

/-- One recurrence step of `a`: gives `a (n+1)` from `a n` (n ≥ 1). -/
def stepA (n ac : Nat) : Nat :=
  ac + Nat.gcd (if (n + 1) % 2 = 0 then n + 1 else n - 1) ac

def stepD (n ac : Nat) : Nat := stepA n ac - ac

/-- Scan m = n+1, ..., n+fuel: every m in (2000,4000] different from 2661 has diff ≤ 1321. -/
def go : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, n, ac =>
      (decide (stepD n ac ≤ 1321) || decide (n + 1 ≤ 2000) || decide (n + 1 = 2661)) &&
        go fuel (n + 1) (stepA n ac)

theorem a_succ {n : Nat} (hn : 1 ≤ n) :
    a (n + 1) =
      a n + Nat.gcd (if (n + 1) % 2 = 0 then n + 1 else n - 1) (a n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [a]
  rw [show k + 1 - 1 = k from by omega]
  simp only [Nat.even_iff]

theorem stepA_eq {n ac : Nat} (hn : 1 ≤ n) (hac : ac = a n) :
    stepA n ac = a (n + 1) := by
  unfold stepA
  rw [hac, a_succ hn]

theorem stepD_eq {n ac : Nat} (hn : 1 ≤ n) (hac : ac = a n) :
    stepD n ac = diff (n + 1) := by
  unfold stepD diff
  rw [stepA_eq hn hac, hac]
  rw [show n + 1 - 1 = n from by omega]

theorem go_sound : ∀ fuel n ac,
    go fuel n ac = true → 1 ≤ n → ac = a n →
    ∀ N, n < N → N ≤ n + fuel → 2000 < N → N ≤ 4000 → N ≠ 2661 →
      diff N ≤ 1321 := by
  intro fuel
  induction fuel with
  | zero =>
      intro n ac h hn hac N hlt hle h2000 h4000 hne
      omega
  | succ fuel ih =>
      intro n ac h hn hac N hlt hle h2000 h4000 hne
      have hgo : go (fuel + 1) n ac =
          ((decide (stepD n ac ≤ 1321) || decide (n + 1 ≤ 2000) || decide (n + 1 = 2661)) &&
            go fuel (n + 1) (stepA n ac)) := rfl
      rw [hgo, Bool.and_eq_true] at h
      obtain ⟨hcond, hnext⟩ := h
      by_cases hN : N = n + 1
      · have hd := stepD_eq hn hac
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with (h1 | h2) | h3
        · rw [hN, ← hd]; exact h1
        · omega
        · exact absurd (by omega : N = 2661) hne
      · have hlt' : n + 1 < N := by omega
        exact ih (n + 1) (stepA n ac) hnext (by omega) (stepA_eq hn hac)
          N hlt' (by omega) h2000 h4000 hne

end Aux

open OMA.S_oeis_a166945

set_option maxRecDepth 100000 in
theorem OMA.solution :
    OMA.R_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h2000 h4000 hrec h5
  have hscan : Aux.go 3999 1 2 = true := by decide +kernel
  by_cases hn : n = 2661
  · subst hn
    refine ⟨2658, by decide, ?_, by omega⟩
    decide +kernel
  · exfalso
    have hb := Aux.go_sound 3999 1 2 hscan (by omega) rfl n (by omega) (by omega)
      h2000 h4000 hn
    have h313 : diff 1323 = 1321 := by decide +kernel
    have hrec' : diff 1323 < diff n := hrec 1323 (by omega) (by omega)
    omega
