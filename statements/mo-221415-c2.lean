-- corrects: mo-221415
import Mathlib

/-!
# Arclength on normalized plane curves
https://mathoverflow.net/questions/221415

We choose rectifiable paths based at zero, traversed at constant speed on [0,1].
To distinguish paths we retain the usual uniform topology. We describe the least
refinement making length continuous by adjoining sets defined purely by bounds
on chords. Only upper bounds with some slack are needed.
-/
namespace OMA.S_mo_221415_c2

open Set
noncomputable section

abbrev I := Set.Icc (0 : ℝ) 1
abbrev Path₂ := C(I, EuclideanSpace ℝ (Fin 2))
abbrev Mesh := {p : ℕ → I // Monotone p}

def polygon (f : Path₂) (p : Mesh) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, dist (f (p.val i)) (f (p.val (i+1)))

def sums (f : Path₂) (a b : I) : Set ℝ :=
  {x | ∃ (p : Mesh) (n : ℕ), a ≤ p.val 0 ∧ p.val n ≤ b ∧ polygon f p n = x}

def lengthOf (f : Path₂) : ℝ := sSup (sums f 0 1)

def Normalized (f : Path₂) : Prop :=
  f 0 = 0 ∧ BddAbove (sums f 0 1) ∧
  ∀ a b : I, a ≤ b → sSup (sums f a b) = lengthOf f * (b.val - a.val)

abbrev Curve := {f : Path₂ // Normalized f}
def arclength (f : Curve) := lengthOf f.val

def chordBall (r : ℝ) : Set Curve :=
  {f | ∃ K : ℝ, K < r ∧ ∀ a b : I, a ≤ b →
    dist (f.val a) (f.val b) ≤ K * (b.val - a.val)}

abbrev uniformTopology : TopologicalSpace Curve := inferInstance

abbrev chordTopology : TopologicalSpace Curve :=
  uniformTopology ⊓ TopologicalSpace.generateFrom (Set.range chordBall)

theorem main :
    IsGreatest {τ : TopologicalSpace Curve | τ ≤ uniformTopology ∧
      @Continuous Curve ℝ τ _ arclength} chordTopology := by sorry

end
end OMA.S_mo_221415_c2
