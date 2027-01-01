import OMAReductions.R_mo_143135_R1

/-!
Credit: @EHRobinson

# Star-shaped Følner sequences for finite lamps

This is only a case split. It proves neither case on its own.
The coordinates (f,z) identify G bijectively with the finitely supported
A-configurations and an integer, with exactly the shift semidirect product law.
Thus the class is the restricted wreath products of finite groups by ℤ.
In the converse direction take A to be the subgroup at site zero.
-/

namespace OMA.R_mo_143135_R1_H2_R1

/-- The finite-lamp case of R1.H2, for every generating set. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
    (∃ F : ℕ → Finset G, OMA.S_mo_143135.IsFolnerSeq S F) →
    ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (({g : G | (OMA.S_mo_143135.cayley S).dist 1 g ≤ n + 1}.ncard : ℕ) : ℝ) ≤
        (1 + ε) * (({g : G | (OMA.S_mo_143135.cayley S).dist 1 g ≤ n}.ncard : ℕ) : ℝ)) →
    (∃ (A : Subgroup G) (z : G →* Multiplicative ℤ) (f : G → ℤ → A),
      Finite A ∧
      (∀ x y i, f (x * y) i = f x i * f y (i - (z x).toAdd)) ∧
      (∀ x, {i | f x i ≠ 1}.Finite) ∧
      (∀ (k : ℤ) (u : ℤ → A), {i | u i ≠ 1}.Finite →
        ∃! x, (z x).toAdd = k ∧ f x = u)) →
    ∃ F : ℕ → Finset G, OMA.S_mo_143135.IsFolnerSeq S F ∧
      ∀ n, ∃ x, OMA.S_mo_143135.IsStarCenter S (F n) x

/-- The remainder of R1.H2 outside this class. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
    (∃ F : ℕ → Finset G, OMA.S_mo_143135.IsFolnerSeq S F) →
    ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (({g : G | (OMA.S_mo_143135.cayley S).dist 1 g ≤ n + 1}.ncard : ℕ) : ℝ) ≤
        (1 + ε) * (({g : G | (OMA.S_mo_143135.cayley S).dist 1 g ≤ n}.ncard : ℕ) : ℝ)) →
    ¬ (∃ (A : Subgroup G) (z : G →* Multiplicative ℤ) (f : G → ℤ → A),
      Finite A ∧
      (∀ x y i, f (x * y) i = f x i * f y (i - (z x).toAdd)) ∧
      (∀ x, {i | f x i ≠ 1}.Finite) ∧
      (∀ (k : ℤ) (u : ℤ → A), {i | u i ≠ 1}.Finite →
        ∃! x, (z x).toAdd = k ∧ f x = u)) →
    ∃ F : ℕ → Finset G, OMA.S_mo_143135.IsFolnerSeq S F ∧
      ∀ n, ∃ x, OMA.S_mo_143135.IsStarCenter S (F n) x

theorem main : H1 → H2 → OMA.R_mo_143135_R1.H2 := by
  intro h1 h2 G _ S hS hF hB
  exact (Classical.em _).elim (h1 G S hS hF hB) (h2 G S hS hF hB)

end OMA.R_mo_143135_R1_H2_R1
