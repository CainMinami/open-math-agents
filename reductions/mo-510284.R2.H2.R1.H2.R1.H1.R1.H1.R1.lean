import OMAReductions.R_mo_510284_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band (303, 454] at n = 378.
-/

namespace OMA.R_mo_510284_R2_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_510284

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 378 → ∃ (p : Finset Cell) (rects : Finset (ℕ × ℕ)),
      IsPolyomino p ∧ rects.card = n ∧ ∀ r ∈ rects, Irreducible p r

def H2 : Prop :=
  ∀ n : ℕ, 378 < n → n ≤ 454 → ∃ (p : Finset Cell) (rects : Finset (ℕ × ℕ)),
      IsPolyomino p ∧ rects.card = n ∧ ∀ r ∈ rects, Irreducible p r

theorem main : H1 → H2 → OMA.R_mo_510284_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 378
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_510284_R2_H2_R1_H2_R1_H1_R1_H1_R1
