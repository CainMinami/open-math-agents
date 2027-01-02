import OMAStatements.S_mo_194034_c2
import Mathlib.Init

open OMA.S_mo_194034_c2

private theorem telescope (B : Rat) (m d F : Nat → Rat) (n : Nat)
    (h : ∀ i < n, d i = F (i+1) - F i - 4*B*m i) :
    total d n = F n - F 0 - 4*B*total m n := by
  induction n with
  | zero =>
    rw [total, total]
    grind
  | succ n ih =>
    have hn := ih (fun i hi => h i (by omega))
    rw [total, total, hn, h n (Nat.lt_succ_self n)]
    grind

theorem OMA.solution : type_of% @OMA.S_mo_194034_c2.main := by
  intro k s _ _ n _ m d F h0 hn h
  have hh := telescope (k*s-1) m d F n h
  rw [hn, h0] at hh
  have he : total d n = 2*(k*s-1)*(1-2*total m n) := by grind
  refine ⟨he, ?_⟩
  constructor
  · intro hz
    have hp : (k*s-1)*(1-2*total m n) = 0 := by grind
    rcases Rat.mul_eq_zero.mp hp with hb | hm
    · left
      grind
    · right
      grind
  · rintro (hb | hm) <;> grind
