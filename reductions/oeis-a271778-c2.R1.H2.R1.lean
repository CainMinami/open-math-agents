import OMAReductions.R_oeis_a271778_c2_R1

/-!
Scale by 2 in all four coordinates to remove factors of 4 from n,
stopping as soon as the verified table in the parent applies.
For the remaining norms write t for the extra square root. Then
(3x+t)(3x-t) = 8n-11y²-13z². Thus, given y and z, a signed factor pair
determines x from its sum and leaves just one square test for w.
-/

namespace OMA.R_oeis_a271778_c2_R1_H2_R1
open OMA.S_oeis_a271778_c2

/-- Doubling representations preserves the required conclusion beyond the small exceptions. -/
def H1 : Prop :=
  ∀ m : ℕ, 3750 < m →
    ((∃ v, Represents m v) ∧ ((∃! v, Represents m v) → Listed m)) →
    (∃ v, Represents (4*m) v) ∧ ((∃! v, Represents (4*m) v) → Listed (4*m))

/-- Exact elimination of w and the auxiliary square root. -/
def H2 : Prop :=
  ∀ n x y z : ℕ, (∃ w : ℕ, Represents n (x,y,z,w)) ↔
    IsSquare ((n:ℤ)-x^2-y^2-z^2) ∧
    ∃ u v : ℤ, u+v = 6*x ∧ u*v = 8*n-11*y^2-13*z^2

/-- Two distinct triples from the factor test on norms not divisible by four. -/
def H3 : Prop :=
  ∀ n : ℕ, 15000 < n → ¬ 4 ∣ n →
    let F := fun x y z : ℕ =>
      IsSquare ((n:ℤ)-x^2-y^2-z^2) ∧
      ∃ u v : ℤ, u+v = 6*x ∧ u*v = 8*n-11*y^2-13*z^2
    ∃ x y z X Y Z : ℕ, F x y z ∧ F X Y Z ∧ (x,y,z) ≠ (X,Y,Z)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a271778_c2_R1.H2 := by
  intro scale fac pair n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : 4 ∣ n
    · obtain ⟨m,rfl⟩ := h
      apply scale m (by omega)
      by_cases sm : m ≤ 15000
      · exact OMA.R_oeis_a271778_c2_R1.H1_holds m sm
      · exact ih m (by omega) (by omega)
    obtain ⟨x,y,z,X,Y,Z,h1,h2,hne⟩ := pair n hn h
    obtain ⟨w,hw⟩ := (fac n x y z).mpr h1
    obtain ⟨W,hW⟩ := (fac n X Y Z).mpr h2
    refine ⟨⟨_,hw⟩, ?_⟩
    intro hu
    have e := hu.unique hw hW
    exact (hne (congrArg (fun v : ℕ × ℕ × ℕ × ℕ => (v.1,v.2.1,v.2.2.1)) e)).elim

end OMA.R_oeis_a271778_c2_R1_H2_R1
