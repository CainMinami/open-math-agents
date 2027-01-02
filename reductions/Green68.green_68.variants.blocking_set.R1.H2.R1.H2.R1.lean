import OMAReductions.R_Green68_green_68_variants_blocking_set_R1_H2_R1

/-!
Refine H2 at d = 600.
-/

namespace OMA.R_Green68_green_68_variants_blocking_set_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 600 → ∃ δ : ℝ, 0 < δ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (F : MvPolynomial (Fin 3) (ZMod p)) (e : ℕ),
      F ≠ 0 → e ≤ d → F.IsHomogeneous e →
      (∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 →
        ∃ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
          x.submodule ≤ W ∧ MvPolynomial.eval x.rep F ≠ 0) →
      δ * (p : ℝ) ^ 2 ≤
        (Set.ncard {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
          Module.finrank (ZMod p) W = 2 ∧
          ∀ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
            x.submodule ≤ W → MvPolynomial.eval x.rep F ≠ 0} : ℝ)

def H2 : Prop :=
  ∀ d : ℕ, 600 < d → ∃ δ : ℝ, 0 < δ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (F : MvPolynomial (Fin 3) (ZMod p)) (e : ℕ),
      F ≠ 0 → e ≤ d → F.IsHomogeneous e →
      (∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 →
        ∃ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
          x.submodule ≤ W ∧ MvPolynomial.eval x.rep F ≠ 0) →
      δ * (p : ℝ) ^ 2 ≤
        (Set.ncard {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
          Module.finrank (ZMod p) W = 2 ∧
          ∀ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
            x.submodule ≤ W → MvPolynomial.eval x.rep F ≠ 0} : ℝ)

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_blocking_set_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 600
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_Green68_green_68_variants_blocking_set_R1_H2_R1_H2_R1
