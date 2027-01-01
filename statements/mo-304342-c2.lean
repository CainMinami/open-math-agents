-- corrects: mo-304342
import Mathlib

/-!
For MathOverflow 304342 we take isomorphisms to be real linear isometries
carrying the integral kernel onto the integral kernel. Metrics come from
positive definite symmetric forms. The set of Gram matrices over all
lattice bases is a complete invariant, and even uniform rescaling can
change the class. Row independence expresses rank four.
-/
noncomputable section
namespace OMA.S_mo_304342_c2

abbrev E := Fin 6 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 6) ℚ
def V (A : Mat) := LinearMap.ker (A.map (algebraMap ℚ ℝ)).mulVecLin
def L (A : Mat) : Set (V A) := {x | ∃ z : Fin 6 → ℤ, ∀ i, (x.val i) = z i}

abbrev Form := E →ₗ[ℝ] E →ₗ[ℝ] ℝ
def positive (g : Form) : Prop :=
  (∀ x y, g x y = g y x) ∧ ∀ x, x ≠ 0 → 0 < g x x
def euclid : Form := dotProductBilin ℝ ℝ

def Iso (A B : Mat) (g h : Form) : Prop :=
  ∃ f : V A ≃ₗ[ℝ] V B, (∀ x, x ∈ L A ↔ f x ∈ L B) ∧
    ∀ x y, g x.val y.val = h (f x).val (f y).val

def grams (A : Mat) (g : Form) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {G | ∃ b : Module.Basis (Fin 2) ℝ (V A),
    (Submodule.span ℤ (Set.range b) : Set (V A)) = L A ∧
    ∀ i j, G i j = g (b i).val (b j).val}

theorem main : positive euclid ∧ ∀ A : Mat, LinearIndependent ℚ A.row →
    (grams A euclid).Nonempty ∧
    (∃ c : ℝ, 1 < c ∧ positive (c • euclid) ∧ ¬ Iso A A euclid (c • euclid)) ∧
    ∀ B : Mat, LinearIndependent ℚ B.row → ∀ g h : Form, positive g → positive h →
      (Iso A B g h ↔ grams A g = grams B h) := by sorry

end OMA.S_mo_304342_c2
