import OMAReductions.R_oeis_a372457_R2_H1_R1_H2_R1

/-!
Refine H2 at e = 1624.
-/

namespace OMA.R_oeis_a372457_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ e : ℕ, 812 < e → e ≤ 1624 → sInf {k : ℕ | 7^e ∣ k^2+k+1} ≤
    sInf {k : ℕ | 19^e ∣ k^2+k+1}

def H2 : Prop :=
  ∀ e : ℕ, 1624 < e → sInf {k : ℕ | 7^e ∣ k^2+k+1} ≤
    sInf {k : ℕ | 19^e ∣ k^2+k+1}

theorem main : H1 → H2 → OMA.R_oeis_a372457_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 e hlo
  by_cases h : e ≤ 1624
  · exact h1 e hlo h
  · exact h2 e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a372457_R2_H1_R1_H2_R1_H2_R1
