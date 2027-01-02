import OMAStatements.S_mo_47078_c2
import Mathlib.Init

open OMA.S_mo_47078_c2

private theorem spread {g : Int → Int} (hg : Convex g) (x : Int) (a b : Nat)
    (hab : a ≤ b) : g (x + a) + g (x - a) ≤ g (x + b) + g (x - b) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Int.le_refl _
  | succ b ih =>
    by_cases he : a = b + 1
    · subst a
      exact Int.le_refl _
    have h := hg (x - (b+1 : Nat)) (x + b) (by omega)
    rw [show x - (b+1 : Nat) + 1 = x - b by omega,
        show x + (b : Int) + 1 = x + (b+1 : Nat) by omega] at h
    have := ih (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_mo_47078_c2.main := by
  intro g K n hg
  induction n with
  | zero => exact ⟨hg, fun _ _ => rfl, fun _ _ _ _ => Int.le_refl _⟩
  | succ n ih =>
    obtain ⟨hc, he, hm⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have h₁ := hc (i + K) (j + K) (by omega)
      have h₂ := hc (i - K) (j - K) (by omega)
      simp only [value]
      rw [show i + 1 + K = i + K + 1 by omega, show j + 1 + K = j + K + 1 by omega,
          show i + 1 - K = i - K + 1 by omega, show j + 1 - K = j - K + 1 by omega]
      omega
    · intro h x
      rw [score, value, he, he]
    · intro u hu h x
      rw [score, value]
      have h₁ := hm u hu (true :: h) (x + u h)
      have h₂ := hm u hu (false :: h) (x - u h)
      have h₃ := spread hc x _ K (hu h)
      omega
