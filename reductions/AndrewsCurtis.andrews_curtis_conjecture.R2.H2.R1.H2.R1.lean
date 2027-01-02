import OMAReductions.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H2_R1

/-!
Split H2 at n = 303.
-/

namespace OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H2_R1_H2_R1

open AndrewsCurtis Relation Function

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → ∀ r : RelatorTuple n, NormallyGenerates r →
    (∀ (e : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (w : RelatorTuple n),
      ∑ i, (r i).norm ≤ ∑ i, (w i * e (r i) * (w i)⁻¹).norm) →
    Equivalent r (standardRelators n)

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → ∀ r : RelatorTuple n, NormallyGenerates r →
    (∀ (e : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (w : RelatorTuple n),
      ∑ i, (r i).norm ≤ ∑ i, (w i * e (r i) * (w i)⁻¹).norm) →
    Equivalent r (standardRelators n)

theorem main : H1 → H2 → OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 303
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H2_R1_H2_R1
