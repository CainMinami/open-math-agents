import OMAReductions.R_oeis_a358339_c2_R2_H2_R1_H3_R1

-- Credit: @knewberg
-- Black to move in A358339. A sharper count for the central files
-- gives uniform growth above the two remaining finite ranges.
namespace OMA.R_oeis_a358339_c2_R2_H2_R1_H3_R1_H2_R1
open OMA.S_oeis_a358339_c2

/-- The two uniform bounds cover 265 even and 302 odd comparisons. -/
def H1 : Prop :=
  ∀ n k : ℕ, ((n%2 = 0 ∧ k = n+2 ∧ 56 ≤ n) ∨ (n%2 = 1 ∧ k = n+3 ∧ 555 ≤ n)) →
    A n k < A (n+1) k

/-- The 16 remaining even starting sizes. -/
def H2 : Prop :=
  ∀ n : ℕ, 24 ≤ n → n%2 = 0 → n < 56 →
    A (n+1) (n+2) ≠ 0 → A n (n+2) < A (n+1) (n+2)

/-- The 265 remaining odd starting sizes. -/
def H3 : Prop :=
  ∀ n : ℕ, 24 ≤ n → n%2 = 1 → n < 555 →
    A (n+1) (n+3) ≠ 0 → A n (n+3) < A (n+1) (n+3)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a358339_c2_R2_H2_R1_H3_R1.H2 := by
  intro geometry smallEven smallOdd n k lo cases nz
  rcases cases with ⟨e,rfl,_⟩|⟨e,rfl,_⟩
  · rcases lt_or_ge n 56 with l|l
    · exact smallEven n lo e l nz
    exact geometry _ _ (.inl ⟨e,rfl,l⟩)
  · rcases lt_or_ge n 555 with l|l
    · exact smallOdd n lo e l nz
    exact geometry _ _ (.inr ⟨e,rfl,l⟩)

end OMA.R_oeis_a358339_c2_R2_H2_R1_H3_R1_H2_R1
