import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1

/-!
Cyclotomic descent for the twice-prime case. Modulo 25 the only
possible base is -1 modulo 5. Separate p+1 from the cyclotomic
factor, removing their common factor 5. There are then only two
possible allocations of 11, one of which fails modulo 31.
-/

namespace OMA.R_oeis_a297844_R1_H1_R1_H1_R1_H3_R1

/-- The tenth cyclotomic polynomial at 5k+4, divided by five. -/
def H1 : Prop := ∀ p r : ℕ, 33*(1+p^5) = r^5 →
    ∃ k : ℕ, p = 5*k+4 ∧ (75*(k+1)).Coprime ((125*k^4 + 375*k^3 + 425*k^2 + 215*k + 41)) ∧ 825*(k+1)*(125*k^4 + 375*k^3 + 425*k^2 + 215*k + 41) = r^5

def H2 : Prop := ∀ k r : ℕ, (75*(k+1)).Coprime ((125*k^4 + 375*k^3 + 425*k^2 + 215*k + 41)) → 825*(k+1)*(125*k^4 + 375*k^3 + 425*k^2 + 215*k + 41) = r^5 →
    ∃ t b : ℕ, 5*(k+1) = 165^4*t^5 ∧ (125*k^4 + 375*k^3 + 425*k^2 + 215*k + 41) = b^5

/-- Only the cyclotomic equation on a sparse progression remains. -/
def H3 : Prop := ∀ p t b : ℕ, p.Prime → Odd p → p+1 = 165^4*t^5 →
    p^4 + p^2 + 1 ≠ 5*b^5 + p^3 + p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a297844_R1_H1_R1_H1_R1.H3 := by
  intro h₁ h₂ h₃ p r hp ho _ he
  obtain ⟨k,rfl,hc,hr⟩ := h₁ p r he
  obtain ⟨t,b,ht,hb⟩ := h₂ k r hc hr
  apply h₃ (5*k+4) t b hp ho (by omega)
  rw [← hb]
  ring

end OMA.R_oeis_a297844_R1_H1_R1_H1_R1_H3_R1
