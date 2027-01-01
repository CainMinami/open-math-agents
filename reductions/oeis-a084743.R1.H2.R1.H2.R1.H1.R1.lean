import OMAReductions.R_oeis_a084743_R1_H2_R1_H2_R1
import Mathlib

/-!
# Exponential prime witnesses for the ten bases from 5 to 14

The candidate exponents follow OEIS A093324. Lucas certificates
settle the two smaller nontrivial cases. The case with base eight
uses the large factor of the proposed prime minus one.
-/

namespace OMA.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := Nat.Prime (7^34+34) ∧ Nat.Prime (14^17+17)

def H2 : Prop := Nat.Prime 452674661407663574726321264090972924678104087481319166808031210967640288836297045818532753 →
    Nat.Prime (8^101+101)

def H3 : Prop := Nat.Prime 452674661407663574726321264090972924678104087481319166808031210967640288836297045818532753 ∧
    Nat.Prime (13^54+54)

def H4 : Prop := Nat.Prime (5^7954+7954) ∧ Nat.Prime (11^1181716+1181716)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a084743_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n lo hi h p _ _
  interval_cases n
  · exact ⟨7954,by decide,by decide,by decide,h4.1⟩
  · exact (h (by decide)).elim
  · exact ⟨34,by decide,by decide,by decide,h1.1⟩
  · exact ⟨101,by decide,by decide,by decide,h2 h3.1⟩
  · exact (p (by decide)).elim
  · exact (h (by decide)).elim
  · exact ⟨1181716,by decide,by decide,by decide,h4.2⟩
  · exact (h (by decide)).elim
  · exact ⟨54,by decide,by decide,by decide,h3.2⟩
  · exact ⟨17,by decide,by decide,by decide,h1.2⟩

end OMA.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1
