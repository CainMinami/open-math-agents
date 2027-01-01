-- corrects: mo-333916
import Mathlib

/-!
MathOverflow 333916.  用有理表示的整交换子环刻画约化后的全部不可约子表示。
ρ 是选定稳定格的基后得到的整矩阵表示。有理自同构只要求保格，
其逆可以有分母。约化后的像按包含关系取极小元，不假定各分量同构。
-/
namespace OMA.S_mo_333916_c2

open Matrix
variable {G : Type} [Group G] {n : ℕ}

abbrev Mat (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

def change (K : Type) [Field K] : Mat n ℤ →+* Mat n K :=
  (Int.castRingHom K).mapMatrix

def Stable {K : Type} [Field K] (ρ : G →* Mat n ℤ)
    (W : Submodule K (Fin n → K)) : Prop :=
  ∀ g : G, ∀ x ∈ W, (change K (ρ g)).mulVec x ∈ W

def SimplePart {K : Type} [Field K] (ρ : G →* Mat n ℤ)
    (W : Submodule K (Fin n → K)) : Prop :=
  W ≠ ⊥ ∧ Stable ρ W ∧
    ∀ U ≤ W, Stable ρ U → U = ⊥ ∨ U = W

def IntegralAut (ρ : G →* Mat n ℤ) (A : Mat n ℤ) : Prop :=
  (∀ g, ρ g * A = A * ρ g) ∧ Function.Bijective (change ℚ A).mulVecLin

def ImageMod (ρ : G →* Mat n ℤ) {p : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  ∃ A, IntegralAut ρ A ∧ LinearMap.range (change (ZMod p) A).mulVecLin = W

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (n p : ℕ) [Fact p.Prime],
    ¬ p ∣ Fintype.card G → ∀ ρ : G →* Mat n ℤ,
    SimplePart ρ (⊤ : Submodule ℚ (Fin n → ℚ)) →
    ∀ W : Submodule (ZMod p) (Fin n → ZMod p),
    (W ≠ ⊥ → Stable ρ W →
      ∃ A, IntegralAut ρ A ∧ LinearMap.range (change (ZMod p) A).mulVecLin = W ∧
        ∀ x ∈ W, (change (ZMod p) A).mulVec x = x) ∧
    (SimplePart ρ W ↔ W ≠ ⊥ ∧ ImageMod ρ W ∧
      ∀ U ≤ W, U ≠ ⊥ → ImageMod ρ U → U = W) := by
  sorry

end OMA.S_mo_333916_c2
