-- corrects: mo-152726
import Mathlib

/-!
MathOverflow 152726. We give the decomposition by specifying the multiplicity
of every complex irreducible in terms of its character and fixed-space dimensions.
The ordered independent frames form a transitive GL-set with standard frame
stabilizer Γ, so their permutation module is Ind Γ ↑ GL 1.
By Maschke and Schur, the dimension of Hom_GL from an irreducible is its multiplicity.
-/

namespace OMA.S_mo_152726_c2

noncomputable section
open Module Representation
variable (p n m : ℕ) [Fact p.Prime]

abbrev Space := Fin n → ZMod p
abbrev GroupGL := Space p n ≃ₗ[ZMod p] Space p n
abbrev Frame := {v : Fin m → Space p n // LinearIndependent (ZMod p) v}

instance frameAction : MulAction (GroupGL p n) (Frame p n m) where
  smul g v := ⟨g ∘ v.val, v.property.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def standard (h : m ≤ n) : Frame p n m :=
  ⟨(Pi.basisFun (ZMod p) (Fin n)) ∘ Fin.castLE h,
   (Pi.basisFun (ZMod p) (Fin n)).linearIndependent.comp _ (Fin.castLE_injective h)⟩

def V := ofMulAction ℂ (GroupGL p n) (Frame p n m)

def fixedSpace (g : GroupGL p n) := LinearMap.ker (g.toLinearMap - LinearMap.id)

def weight (g : GroupGL p n) : ℕ :=
  let d := finrank (ZMod p) (fixedSpace p n g)
  if m ≤ d then ∏ i : Fin m, (p ^ d - p ^ i.val) else 0

instance finiteGL : Finite (GroupGL p n) :=
  Finite.of_injective (fun g : GroupGL p n => (g : Space p n → Space p n))
    (fun _ _ h => LinearEquiv.ext (congrFun h))

instance fintypeGL : Fintype (GroupGL p n) := Fintype.ofFinite _

theorem main : ∀ (p n m : ℕ) [Fact p.Prime], 1 ≤ m → ∀ h : m ≤ n,
    (∀ x : Frame p n m, ∃ g : GroupGL p n, g • standard p n m h = x) ∧
    (∀ g : GroupGL p n, g • standard p n m h = standard p n m h ↔
      ∀ i : Fin m, g (Pi.single (Fin.castLE h i) 1) = Pi.single (Fin.castLE h i) 1) ∧
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρ : Representation ℂ (GroupGL p n) W) [IsIrreducible ρ],
      (finrank ℂ (IntertwiningMap ρ (V p n m)) : ℂ) =
        (Nat.card (GroupGL p n) : ℂ)⁻¹ *
          ∑ g : GroupGL p n, (weight p n m g : ℂ) * ρ.character g⁻¹ := by
  sorry

end
end OMA.S_mo_152726_c2
