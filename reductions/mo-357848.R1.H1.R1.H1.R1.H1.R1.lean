import OMAReductions.R_mo_357848_R1_H1_R1_H1_R1
import Mathlib

/-!
# Integral cubic criterion for the bounded diagonal cubic implication

A rational sum of cubes yields a point on a Mordell curve. Its reduced
denominators are a square and a cube of the same integer. The resulting
coprime numerator of the first coordinate must be one modulo six.
Separate direct rational witnesses before imposing this criterion.
-/

namespace OMA.R_mo_357848_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_357848 (Rep)

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → 5 ≤ p → p % 3 = 2 →
    p ∈ ([11,17,23,29,53,59,71,89,101,107,113,137,149] : List ℕ) ∨ Rep 1 6 p ∨ Rep 2 3 p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → Rep 1 1 (6*p) →
    ∃ a b c : ℕ, 0 < c ∧ a.Coprime c ∧ a % 6 = 1 ∧ b^2 + 243*p^2*c^6 = a^3

def H3 : Prop :=
  ∀ p ∈ ([11,17,23,29,53,59,71,89,101,107,113,137,149] : List ℕ), ∀ a b c : ℕ, 0 < c → a.Coprime c →
    a % 6 = 1 → b^2 + 243*p^2*c^6 = a^3 → Rep 1 6 p ∨ Rep 2 3 p

theorem main : H1 → H2 → H3 → OMA.R_mo_357848_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 p hi hp hl hm hx
  obtain hr | known := h1 p hi hp hl hm
  · obtain ⟨a,b,c,pc,co,ha,e⟩ := h2 p hp hl hx
    exact h3 p hr a b c pc co ha e
  · exact known

end OMA.R_mo_357848_R1_H1_R1_H1_R1_H1_R1
