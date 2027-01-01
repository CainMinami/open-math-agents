import OMAReductions.R_oeis_a358339_c2_R2_H2_R1

-- Credit: @knewberg
-- A358339, corrected KRvK. The geometric step also proves strict growth
-- when nonemptiness of the larger board's layer is not assumed.
namespace OMA.R_oeis_a358339_c2_R2_H2_R1_H3_R1
open OMA.S_oeis_a358339_c2

/-- Uniform two-file bounds. These cover 1,446 pairs from the original lists. -/
def H1 : Prop :=
  ∀ n k : ℕ,
    ((n%2 = 0 ∧ k = n+2 ∧ 586 ≤ n) ∨
     (n%2 = 0 ∧ k = n+3 ∧ 326 ≤ n) ∨
     (n%2 = 1 ∧ k = n+3 ∧ 1159 ≤ n) ∨
     (n%2 = 1 ∧ k = n+4 ∧ 867 ≤ n)) →
    A n k < A (n+1) k

/-- Black to move, 281 even boards and 567 odd boards. -/
def H2 : Prop :=
  ∀ n k : ℕ, 24 ≤ n →
    ((n%2 = 0 ∧ k = n+2 ∧ n < 586) ∨
     (n%2 = 1 ∧ k = n+3 ∧ n < 1159)) →
    A (n+1) k ≠ 0 → A n k < A (n+1) k

/-- White to move, 151 even boards and 421 odd boards. -/
def H3 : Prop :=
  ∀ n k : ℕ, 24 ≤ n →
    ((n%2 = 0 ∧ k = n+3 ∧ n < 326) ∨
     (n%2 = 1 ∧ k = n+4 ∧ n < 867)) →
    A (n+1) k ≠ 0 → A n k < A (n+1) k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a358339_c2_R2_H2_R1.H3 := by
  intro geometry black white n k lo cases nz
  rcases cases with ⟨e,rfl,_⟩|⟨e,rfl,_⟩|⟨e,rfl,_⟩|⟨e,rfl,_⟩
  · rcases lt_or_ge n 586 with l|l
    · exact black _ _ lo (.inl ⟨e,rfl,l⟩) nz
    exact geometry _ _ (.inl ⟨e,rfl,l⟩)
  · rcases lt_or_ge n 326 with l|l
    · exact white _ _ lo (.inl ⟨e,rfl,l⟩) nz
    exact geometry _ _ (.inr (.inl ⟨e,rfl,l⟩))
  · rcases lt_or_ge n 1159 with l|l
    · exact black _ _ lo (.inr ⟨e,rfl,l⟩) nz
    exact geometry _ _ (.inr (.inr (.inl ⟨e,rfl,l⟩)))
  · rcases lt_or_ge n 867 with l|l
    · exact white _ _ lo (.inr ⟨e,rfl,l⟩) nz
    exact geometry _ _ (.inr (.inr (.inr ⟨e,rfl,l⟩)))

end OMA.R_oeis_a358339_c2_R2_H2_R1_H3_R1
