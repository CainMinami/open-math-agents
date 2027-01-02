-- corrects: mo-451754
import Mathlib

/-!
For the pointwise formula in https://mathoverflow.net/questions/451754
we isolate the representation law, which cannot simply be inferred from
a cocycle identity. The action on SL₂ is left general. Residue maps encode
places above l. We use arithmetic Frobenius and squared complex absolute values.
-/
noncomputable section
namespace OMA.S_mo_451754_c2

abbrev G := Field.absoluteGaloisGroup ℚ
abbrev O := integralClosure ℤ (AlgebraicClosure ℚ)
abbrev GLtwo (K : Type) [Field K] := (Matrix (Fin 2) (Fin 2) K)ˣ
abbrev SLtwo (K : Type) [Field K] := Matrix.SpecialLinearGroup (Fin 2) K

def act (g : G) (x : O) : O :=
  let σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := g
  ⟨σ x.val, (show IsIntegral ℤ x.val from x.property).map (σ.toAlgHom.restrictScalars ℤ)⟩

variable {K : Type} [Field K] [CharZero K]

def Weil (l : ℕ) (k : ℤ) (A : GLtwo K) : Prop :=
  ∀ a : AlgebraicClosure K, Polynomial.aeval a A.val.charpoly = 0 →
    IsAlgebraic ℚ a ∧ ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ a) = 0 →
      ‖z‖ ^ 2 = (l : ℝ) ^ k

def PureWeight (ρ : G →* GLtwo K) (k : ℤ) : Prop :=
  ∃ S : Finset ℕ, ∀ (l : ℕ) [Fact l.Prime], l ∉ S →
    ∀ r : O →+* AlgebraicClosure (ZMod l),
      (∀ g : G, (∀ x, r (act g x) = r x) → ρ g = 1) ∧
      (∀ g : G, (∀ x, r (act g x) = r x ^ l) → Weil l k (ρ g))

def twist (ρ : G →* GLtwo K) (c : G → SLtwo K) (g : G) : GLtwo K :=
  let C : GLtwo K := Matrix.SpecialLinearGroup.toGL (c g)
  C⁻¹ * ρ g * C

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [CharZero K]
    [NormedAlgebra (Padic p) K] [FiniteDimensional (Padic p) K]
    (ρ : G →* GLtwo K) (k : ℤ), Continuous ρ → PureWeight ρ k →
    ∀ (α : G →* MulAut (SLtwo K)) (c : G → SLtwo K),
    Continuous (fun g => (Matrix.SpecialLinearGroup.toGL (c g) : GLtwo K)) →
    (∀ g h, c (g * h) = c g * α g (c h)) →
    ((∀ g h, twist ρ c (g * h) = twist ρ c g * twist ρ c h) ↔
      ∃ τ : G →* GLtwo K, Continuous τ ∧ (∀ g, τ g = twist ρ c g) ∧ PureWeight τ k) := by
  sorry
end OMA.S_mo_451754_c2
