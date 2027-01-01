import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Two-digit cycles for the base-b digit-square map. Write the digits as
vectors A and B and put W = (b,1). Then B-A is perpendicular to A+B+W.
The remaining equation is a circle, parametrized here by an integral
solution t²+s²=q²-3p². The construction gives sixteen progressions of
bases beyond the earlier moduli 17 and 53.
-/

namespace OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a336744

/-- Sufficiency of the linear digit constraints and one small norm equation. -/
def H1 : Prop := ∀ b : ℕ, 2 ≤ b →
    (∃ a x c y : ℕ, 0 < a ∧ a < b ∧ x < b ∧ c < b ∧ y < b ∧
    ∃ p q t s : ℤ, 0 < q ∧ 0 < p ∧ t^2+s^2+3*p^2=q^2 ∧
      q*((c:ℤ)-a) = p*(x+y+1) ∧ q*((x:ℤ)-y) = p*(a+c+b) ∧
      (q^2+p^2)*(a+c) = (q^2-p^2)*b+q*(t*b+s) ∧
      (q^2+p^2)*(x+y) = q^2-p^2+q*(s*b-t)) → ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-- Explicit families of integral points on these circles. -/
def H2 : Prop := ∀ b : ℕ, 2 ≤ b →
    (b % 65 = 50 ∨
    b % 101 = 31 ∨
    b % 101 = 88 ∨
    b % 125 = 85 ∨
    b % 137 = 14 ∨
    b % 173 = 138 ∨
    b % 173 = 84 ∨
    b % 197 = 135 ∨
    b % 197 = 54 ∨
    b % 205 = 115 ∨
    b % 205 = 124 ∨
    b % 221 = 118 ∨
    b % 265 = 210 ∨
    b % 281 = 89 ∨
    b % 293 = 269 ∨
    b % 293 = 61) →
    (∃ a x c y : ℕ, 0 < a ∧ a < b ∧ x < b ∧ c < b ∧ y < b ∧
    ∃ p q t s : ℤ, 0 < q ∧ 0 < p ∧ t^2+s^2+3*p^2=q^2 ∧
      q*((c:ℤ)-a) = p*(x+y+1) ∧ q*((x:ℤ)-y) = p*(a+c+b) ∧
      (q^2+p^2)*(a+c) = (q^2-p^2)*b+q*(t*b+s) ∧
      (q^2+p^2)*(x+y) = q^2-p^2+q*(s*b-t))

/-- Bases remaining after excluding the entire parametrized family. -/
def H3 : Prop := ∀ b : ℕ, 612 < b → b % 4 = 2 → (b ^ 2 + 1).Prime →
    b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →
    ((∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨
      (∃ u v : ℕ, b = u ^ 2 + v ^ 2 + 1) ∨
      ∃ x y : ℕ, 0 < x ∧ x < b ∧ 0 < y ∧ y < b ∧ x ^ 2 + y ^ 2 = b ^ 2 ∧
        ((∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2) ∨
          ∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2 + 1)) →
    ¬ (b % 65 = 50 ∨
    b % 101 = 31 ∨
    b % 101 = 88 ∨
    b % 125 = 85 ∨
    b % 137 = 14 ∨
    b % 173 = 138 ∨
    b % 173 = 84 ∨
    b % 197 = 135 ∨
    b % 197 = 54 ∨
    b % 205 = 115 ∨
    b % 205 = 124 ∨
    b % 221 = 118 ∨
    b % 265 = 210 ∨
    b % 281 = 89 ∨
    b % 293 = 269 ∨
    b % 293 = 61) →
    ¬ (∃ a x c y : ℕ, 0 < a ∧ a < b ∧ x < b ∧ c < b ∧ y < b ∧
    ∃ p q t s : ℤ, 0 < q ∧ 0 < p ∧ t^2+s^2+3*p^2=q^2 ∧
      q*((c:ℤ)-a) = p*(x+y+1) ∧ q*((x:ℤ)-y) = p*(a+c+b) ∧
      (q^2+p^2)*(a+c) = (q^2-p^2)*b+q*(t*b+s) ∧
      (q^2+p^2)*(x+y) = q^2-p^2+q*(s*b-t)) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ b hb h4 hp h17 h17' h53 h53' he
  by_cases h : (∃ a x c y : ℕ, 0 < a ∧ a < b ∧ x < b ∧ c < b ∧ y < b ∧
    ∃ p q t s : ℤ, 0 < q ∧ 0 < p ∧ t^2+s^2+3*p^2=q^2 ∧
      q*((c:ℤ)-a) = p*(x+y+1) ∧ q*((x:ℤ)-y) = p*(a+c+b) ∧
      (q^2+p^2)*(a+c) = (q^2-p^2)*b+q*(t*b+s) ∧
      (q^2+p^2)*(x+y) = q^2-p^2+q*(s*b-t))
  · exact h₁ b (by omega) h
  exact h₃ b hb h4 hp h17 h17' h53 h53' he (fun hr => h (h₂ b (by omega) hr)) h

end OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
