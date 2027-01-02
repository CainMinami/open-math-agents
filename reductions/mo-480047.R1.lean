import OMAStatements.S_mo_480047

-- Reduction mo-480047.R1 of Is there a closed aspherical manifold with infinitely many symmetries and without essential immersed tori?
-- Credit: @adavidzh

namespace OMA.R_mo_480047_R1
open OMA.S_mo_480047

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ 3 ≤ n ∧
      ∃ (M : Type) (t : TopologicalSpace M),
        letI : TopologicalSpace M := t
        ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M,
          T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧ PathConnectedSpace M ∧
          ∃ x : M,
            (∀ k : ℕ, 2 ≤ k → Subsingleton (HomotopyGroup.Pi k M x)) ∧
            Infinite (OuterAutomorphismClasses (FundamentalGroup M x)) ∧
            ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Function.Injective f

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ 3 ≤ n ∧
      ∃ (M : Type) (t : TopologicalSpace M),
        letI : TopologicalSpace M := t
        ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M,
          T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧ PathConnectedSpace M ∧
          ∃ x : M,
            (∀ k : ℕ, 2 ≤ k → Subsingleton (HomotopyGroup.Pi k M x)) ∧
            Infinite (OuterAutomorphismClasses (FundamentalGroup M x)) ∧
            ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Function.Injective f

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_480047.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_480047_R1
