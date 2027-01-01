import OMAReductions.R_mo_357848_R1_H1_R1_H1_R1
import Mathlib

/-!
# Integral cubic criterion for the diagonal cubic and restrictions on prime factors

A rational sum of cubes yields a point on a Mordell curve. Its reduced
denominators are a square and a cube of the same integer. The resulting
coprime numerator of the first coordinate must be one modulo six.
Even more, every prime dividing that numerator is one modulo three.
The prime equal to the parameter requires a second division argument.
-/

namespace OMA.R_mo_357848_R1_H1_R1_H1_R1_H2_R1

open OMA.S_mo_357848 (Rep)

def H1 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → 5 ≤ p → p % 3 = 2 →
    p ∈ ([167,179,191,197,233,239,251,257,263,269,281,293] : List ℕ) ∨ Rep 1 6 p ∨ Rep 2 3 p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → Rep 1 1 (6*p) →
    ∃ a b c : ℕ, 0 < c ∧ a.Coprime c ∧ a % 6 = 1 ∧
      (∀ q : ℕ, q.Prime → q ∣ a → q%3 = 1) ∧ b^2 + 243*p^2*c^6 = a^3

def H3 : Prop :=
  ∀ p ∈ ([167,179,191,197,233,239,251,257,263,269,281,293] : List ℕ), ∀ a b c : ℕ, 0 < c → a.Coprime c →
    a % 6 = 1 → (∀ q : ℕ, q.Prime → q ∣ a → q%3 = 1) →
    b^2 + 243*p^2*c^6 = a^3 → Rep 1 6 p ∨ Rep 2 3 p

theorem main : H1 → H2 → H3 → OMA.R_mo_357848_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 p lo hi hp hl hm hx
  obtain hr | known := h1 p lo hi hp hl hm
  · obtain ⟨a,b,c,pc,co,ha,pr,e⟩ := h2 p hp hl hx
    exact h3 p hr a b c pc co ha pr e
  · exact known

end OMA.R_mo_357848_R1_H1_R1_H1_R1_H2_R1
