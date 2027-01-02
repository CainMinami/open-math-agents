-- corrects: mo-233808
import Mathlib

/-!
MathOverflow 233808. We examine the stratification property, conditional on
a local decomposition, without asserting the existence theorem. In a finite
decomposition of the zeros in an open patch into connected analytic graph
pieces, the frontier condition constrains incidences but does not require
a higher-dimensional incident piece.
-/
namespace OMA.S_mo_233808_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def zeros (f : E → ℝ) (U : Set E) : Set E := {x | x ∈ U ∧ f x = 0}

/-- A graph in linear coordinates over an open connected parameter domain. -/
def Piece (S : Set E) (d : ℕ) : Prop :=
  ∃ (V : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → E) (π : E →L[ℝ] (Fin d → ℝ)),
    IsOpen V ∧ IsConnected V ∧ AnalyticOnNhd ℝ g V ∧
    Set.LeftInvOn π g V ∧ g '' V = S

structure Stratification (Z : Set E) (I : Type) where
  layer : I → Set E
  dim : I → ℕ
  graph : ∀ i, Piece (layer i) (dim i)
  cover : (⋃ i, layer i) = Z
  separate : Pairwise (fun i j => Disjoint (layer i) (layer j))
  frontier : ∀ i j, i ≠ j → (layer i ∩ closure (layer j)).Nonempty →
    layer i ⊆ closure (layer j) ∧ dim i < dim j

def IsolatedIn (Z : Set E) (x : E) : Prop :=
  x ∈ Z ∧ x ∉ closure (Z \ {x})

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (U : Set E), IsOpen U → ∀ f : E → ℝ, AnalyticOnNhd ℝ f U →
      ∀ (I : Type) [Finite I] (s : Stratification (zeros f U) I) (i : I)
        (x : E), x ∈ s.layer i →
        (IsolatedIn (zeros f U) x ↔
          s.dim i = 0 ∧ ∀ j, s.dim i < s.dim j → ¬ s.layer i ⊆ closure (s.layer j))) ∧
    (let f : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + p.2 ^ 2
     AnalyticOnNhd ℝ f Set.univ ∧ zeros f Set.univ = {0} ∧
     IsolatedIn (zeros f Set.univ) 0 ∧
     ∃ s : Stratification (zeros f Set.univ) Unit, s.dim () = 0) := by sorry

end OMA.S_mo_233808_c2
