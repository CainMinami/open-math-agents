import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Reduction ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R2.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R2.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh

open Finset

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n], n % 2 = 0 → n ∈ ({35,38,44,46,47,50} : Finset ℕ) →
    ∃ a b c d p q r t : Fin n → ℤ,
      let D := fun x y : Fin n → ℤ =>
        (∑ i, x i * 512^i.val) * (∑ j, y j * 512^(n-j.val))
      let R := fun x y : Fin n → ℤ => D x x + D y y
      let J := fun x y : Fin n → ℤ => D y x - D x y
      let T := fun s : Fin n => if s = 0 then 2*(n:ℤ)-1 else -2
      (∀ j, |a j| + |p j| = 1 ∧ |b j| + |q j| = 1 ∧
        |c j| + |r j| = 1 ∧ |d j| + |t j| = 1) ∧
      (∑ j, a j) = 0 ∧ (∑ j, b j) = 0 ∧ (∑ j, c j) = 1 ∧ (∑ j, d j) = 0 ∧
      (R a b + R c d ≡ ∑ s, T s * 512^s.val [ZMOD 512^n-1]) ∧
      (J a b + J c d ≡ 0 [ZMOD 512^n-1]) ∧
      (-(R p q + R r t) ≡ 2*(n:ℤ)+1 [ZMOD 512^n+1]) ∧
      (-(J p q + J r t) ≡ 0 [ZMOD 512^n+1])

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n], n % 2 ≠ 0 → n ∈ ({35,38,44,46,47,50} : Finset ℕ) →
    ∃ a b c d p q r t : Fin n → ℤ,
      let D := fun x y : Fin n → ℤ =>
        (∑ i, x i * 512^i.val) * (∑ j, y j * 512^(n-j.val))
      let R := fun x y : Fin n → ℤ => D x x + D y y
      let J := fun x y : Fin n → ℤ => D y x - D x y
      let T := fun s : Fin n => if s = 0 then 2*(n:ℤ)-1 else -2
      (∀ j, |a j| + |p j| = 1 ∧ |b j| + |q j| = 1 ∧
        |c j| + |r j| = 1 ∧ |d j| + |t j| = 1) ∧
      (∑ j, a j) = 0 ∧ (∑ j, b j) = 0 ∧ (∑ j, c j) = 1 ∧ (∑ j, d j) = 0 ∧
      (R a b + R c d ≡ ∑ s, T s * 512^s.val [ZMOD 512^n-1]) ∧
      (J a b + J c d ≡ 0 [ZMOD 512^n-1]) ∧
      (-(R p q + R r t) ≡ 2*(n:ℤ)+1 [ZMOD 512^n+1]) ∧
      (-(J p q + J r t) ≡ 0 [ZMOD 512^n+1])

theorem main : H1 → H2 →
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n _inst1
  by_cases hc : n % 2 = 0
  · exact @h1 n _inst1 hc
  · exact @h2 n _inst1 hc

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
