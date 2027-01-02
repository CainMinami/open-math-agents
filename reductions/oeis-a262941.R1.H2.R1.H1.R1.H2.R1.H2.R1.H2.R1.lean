import OMAReductions.R_oeis_a262941_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Splitting the triangular summand into two norm forms. -/

namespace OMA.R_oeis_a262941_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ q ∈ (8*m+1).primeFactors, q % 4 = 3 → Even (padicValNat q (8*m+1))) →
    (Nat.Prime (8*m+1) → ¬ IsSquare (8*m)) →
    ∃ a b : ℕ, 8*m+1 = a^2+b^2 ∧ a%2 = 1 ∧ a ≠ 1

def H2 : Prop :=
  ∀ m a b : ℕ, a ≠ 1 →
    ((8*m+1 = a^2+b^2 ∧ a%2 = 1) ∨
     (8*m+1 = a^2+2*b^2 ∧ a^2 % 16 = (8*m+1) % 16)) →
    ∃ k y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ m = 2^k * y^2 + z*(z+1)/2

def H3 : Prop :=
  ∀ n : ℕ, 800 < n → Even n → ∃ x : ℕ, x^4 < n ∧
    let m := n - x^4
    ((∀ q ∈ (8*m+1).primeFactors, q % 4 = 3 → Even (padicValNat q (8*m+1))) ∧
      (Nat.Prime (8*m+1) → ¬ IsSquare (8*m))) ∨
    (∃ a b : ℕ, a ≠ 1 ∧ 8*m+1 = a^2+2*b^2 ∧ a^2 % 16 = (8*m+1) % 16)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262941_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro gauss lift cover n hn _ he
  obtain ⟨x,hx,hr⟩ := cover n hn he
  have hc : ∃ k y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧
      n - x^4 = 2^k * y^2 + z*(z+1)/2 := by
    rcases hr with ⟨hv,hgood⟩ | ⟨a,b,ha,hab⟩
    · obtain ⟨a,b,hab,ho,ha⟩ := gauss _ (Nat.sub_pos_of_lt hx) hv hgood
      exact lift _ a b ha (Or.inl ⟨hab,ho⟩)
    · exact lift _ a b ha (Or.inr hab)
  obtain ⟨k,y,z,hk,hz,h⟩ := hc
  exact ⟨k,x,y,z,hk,hz,by omega⟩

end OMA.R_oeis_a262941_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
