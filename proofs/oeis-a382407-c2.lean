import OMAStatements.S_oeis_a382407_c2
import Mathlib.Init

open OMA.S_oeis_a382407_c2

private def q (x y r : Nat) :=
  (((x*x%9 + x*y%9)%9 + y*y%9)%9 + r*r%9)%9

private theorem residues : ∀ a b c : Fin 9, q a.val b.val c.val = 0 →
    a.val % 3 = 0 ∧ b.val % 3 = 0 ∧ c.val % 3 = 0 := by
  decide +kernel

private theorem descend (n x y z r : Nat) (h : triple (9*n) x y z r) :
    3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z ∧ 3 ∣ r := by
  obtain ⟨_,_,_,hs,hq⟩ := h
  have he : x*x+x*y+y*y+r*r = 9*((x+y)*n) := by
    rw [← hq, show 9*((x+y)*n) = (x+y)*(9*n) by grind, ← hs]
    grind
  have hc : q (x%9) (y%9) (r%9) = 0 := by
    simp only [q, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
    rw [he, Nat.mul_mod_right]
  have hv := residues ⟨x%9,by omega⟩ ⟨y%9,by omega⟩ ⟨r%9,by omega⟩ hc
  dsimp only at hv
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a382407_c2.main := by
  refine ⟨descend, ?_⟩
  intro k
  induction k with
  | zero =>
    intro x y z r h
    obtain ⟨_,_,_,hs,_⟩ := h
    omega
  | succ k ih =>
    intro x y z r h
    obtain ⟨hx,hy,hz,hs,hq⟩ := h
    cases k with
    | zero =>
      change x+y+z = 3 at hs
      rw [show x = 1 by omega, show y = 1 by omega, show z = 1 by omega] at hq
      by_cases hr : 2 ≤ r
      · have := Nat.mul_le_mul hr hr
        omega
      · have hr' : r = 0 ∨ r = 1 := by omega
        rcases hr' with h|h <;> subst r <;> omega
    | succ j =>
      have hs' : x+y+z = 9*3^j := by rw [hs, Nat.pow_succ, Nat.pow_succ]; omega
      obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ :=
        descend (3^j) x y z r ⟨hx,hy,hz,hs',hq⟩
      apply ih a b c d
      refine ⟨by omega,by omega,by omega,?_,?_⟩
      · rw [Nat.pow_succ]
        omega
      · have he : 9*(a*b+b*c+a*c) = 9*(d*d) := by grind
        omega
