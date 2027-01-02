import OMAReductions.R_oeis_a398130_c2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a398130_c2

private theorem prime_class (p : ℕ) (h : p.Prime) :
    p = 2 ∨ p = 3 ∨ p%6 = 1 ∨ p%6 = 5 := by
  by_cases h2 : 2 ∣ p
  · exact Or.inl ((Nat.dvd_prime h).mp h2 |>.resolve_left (by decide)).symm
  by_cases h3 : 3 ∣ p
  · exact Or.inr (Or.inl ((Nat.dvd_prime h).mp h3 |>.resolve_left (by decide)).symm)
  omega

private theorem nearest (n a b : ℕ) (remn : n%6 = 1)
    (ha : a.Prime) (hb : b.Prime) (lt : a < n) (eq : a+b = 2*n) :
    a ≤ parent n ∧ parent n < n ∧
      (parent n = 3 ∨ (parent n).Prime ∧ parent n%6 = 1) := by
  let D : Set ℕ := {d | 0 < d ∧ d < n ∧ (n-d).Prime ∧ (n+d).Prime}
  have ap := ha.pos
  have mem : n-a ∈ D :=
    ⟨by omega,by omega,by rwa [show n-(n-a) = a by omega],
      by rwa [show n+(n-a) = b by omega]⟩
  have le : sInf D ≤ n-a := Nat.sInf_le mem
  obtain ⟨pos,small,p,q⟩ := (show 0 < sInf D ∧ sInf D < n ∧
    (n-sInf D).Prime ∧ (n+sInf D).Prime from Nat.sInf_mem ⟨_,mem⟩)
  have hp := prime_class _ p
  have hq := prime_class _ q
  change a ≤ n-sInf D ∧ n-sInf D < n ∧
    (n-sInf D = 3 ∨ (n-sInf D).Prime ∧ (n-sInf D)%6 = 1)
  refine ⟨by omega,by omega,?_⟩
  by_cases three : n-sInf D = 3
  · exact Or.inl three
  right
  refine ⟨p,?_⟩
  rcases hp with h|h|h|h <;> rcases hq with k|k|k|k <;> omega

theorem OMA.solution : OMA.R_oeis_a398130_c2_R1_H1_R1.H2 := nearest
