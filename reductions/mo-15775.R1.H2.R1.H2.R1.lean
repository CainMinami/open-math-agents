import OMAReductions.R_mo_15775_R1_H2_R1

-- Reduction mo-15775.R1.H2.R1.H2.R1 of step mo-15775.R1.H2.R1.H2
-- Credit: @adavidzh

universe u


namespace OMA.R_mo_15775_R1_H2_R1_H2_R1

open OMA.S_mo_15775
open scoped BigOperators ENNReal NNReal
open OMA.R_mo_15775_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (B : Type) [CStarAlgebra B] (C : StarSubalgebra ℂ B), Nonempty B → ¬ Nonempty B → IsClosed (C : Set B) →
    letI : PartialOrder B := CStarAlgebra.spectralOrder B
    letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    ∀ (v z : B) (k : ℝ), star v * v = 1 → v * star v = 1 → 0 ≤ z → z ≠ 0 → 0 ≤ k → k < 2 →
      (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
        let w := ((x : B) + (y : B) * v) * z
        star w * w ≤ k • (star z * z)) →
      (∀ (n : ℕ) (b : Fin n → B) (ρ : C →⋆ₐ[ℂ] CStarMatrix (Fin (n+n)) (Fin (n+n)) C),
        (∀ R : ℝ, ∀ i j, ∃ K : Set C, IsCompact K ∧ ∀ c : C, ‖c‖ ≤ R → ρ c i j ∈ K) →
        let l := Fin.append (fun i => z * b i) (fun i => v * (z * b i))
        (∀ c : C, ∀ i, ∑ j, (ρ c i j : B) * l j = l i * (c : B)) → ∀ i, z * b i = 0) →
      ∃ (A : Type) (_ : CStarAlgebra A) (ι : C →⋆ₐ[ℂ] A) (φ : A →ₗ[ℂ] B),
        (∀ c, ‖ι c‖ = ‖c‖) ∧ (∀ a, ‖φ a‖ ≤ ‖a‖) ∧
        (∀ (c d : C) (a : A), φ (ι c * a * ι d) = (c : B) * φ a * (d : B)) ∧
        (∃ (n : ℕ) (a : Fin n → A), ‖∑ i, star (a i) * a i‖ ≤ 1 ∧
          1 < ‖∑ i, star (φ (a i)) * φ (a i)‖) ∧
        ∀ (J : Type) (W : (J → C) → A),
          W ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
            Set.range (fun j (c : J → C) => ι (c j))) →
          ∀ (R : J → ℝ) (ε : ℝ), 0 < ε →
            ∃ (s : Finset ((J → C) → B)), (∀ p ∈ s, p ∈ StarAlgebra.adjoin ℂ
              (Set.range (fun b _ => b) ∪ Set.range (fun j (c : J → C) => (c j : B)))) ∧
              ∀ c, (∀ j, ‖c j‖ ≤ R j) → ∃ p ∈ s, ‖φ (W c) - p c‖ < ε

/-- Second half. -/
def H2 : Prop :=
  ∀ (B : Type) [CStarAlgebra B] (C : StarSubalgebra ℂ B), ¬ Nonempty B → ¬ Nonempty B → IsClosed (C : Set B) →
    letI : PartialOrder B := CStarAlgebra.spectralOrder B
    letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    ∀ (v z : B) (k : ℝ), star v * v = 1 → v * star v = 1 → 0 ≤ z → z ≠ 0 → 0 ≤ k → k < 2 →
      (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
        let w := ((x : B) + (y : B) * v) * z
        star w * w ≤ k • (star z * z)) →
      (∀ (n : ℕ) (b : Fin n → B) (ρ : C →⋆ₐ[ℂ] CStarMatrix (Fin (n+n)) (Fin (n+n)) C),
        (∀ R : ℝ, ∀ i j, ∃ K : Set C, IsCompact K ∧ ∀ c : C, ‖c‖ ≤ R → ρ c i j ∈ K) →
        let l := Fin.append (fun i => z * b i) (fun i => v * (z * b i))
        (∀ c : C, ∀ i, ∑ j, (ρ c i j : B) * l j = l i * (c : B)) → ∀ i, z * b i = 0) →
      ∃ (A : Type) (_ : CStarAlgebra A) (ι : C →⋆ₐ[ℂ] A) (φ : A →ₗ[ℂ] B),
        (∀ c, ‖ι c‖ = ‖c‖) ∧ (∀ a, ‖φ a‖ ≤ ‖a‖) ∧
        (∀ (c d : C) (a : A), φ (ι c * a * ι d) = (c : B) * φ a * (d : B)) ∧
        (∃ (n : ℕ) (a : Fin n → A), ‖∑ i, star (a i) * a i‖ ≤ 1 ∧
          1 < ‖∑ i, star (φ (a i)) * φ (a i)‖) ∧
        ∀ (J : Type) (W : (J → C) → A),
          W ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
            Set.range (fun j (c : J → C) => ι (c j))) →
          ∀ (R : J → ℝ) (ε : ℝ), 0 < ε →
            ∃ (s : Finset ((J → C) → B)), (∀ p ∈ s, p ∈ StarAlgebra.adjoin ℂ
              (Set.range (fun b _ => b) ∪ Set.range (fun j (c : J → C) => (c j : B)))) ∧
              ∀ c, (∀ j, ‖c j‖ ≤ R j) → ∃ p ∈ s, ‖φ (W c) - p c‖ < ε

theorem main : H1 → H2 →
    OMA.R_mo_15775_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro B _inst1 C
  by_cases hc : Nonempty B
  · exact @h1 B _inst1 C hc
  · exact @h2 B _inst1 C hc

end OMA.R_mo_15775_R1_H2_R1_H2_R1
