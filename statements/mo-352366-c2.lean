-- corrects: mo-352366
import Mathlib

namespace OMA.S_mo_352366_c2

noncomputable section

/-!
Gustafson and Harary (section 3) allow a choice of flow representation.
We use signed edge flows with unit edge metric. Each filled face supplies
its oriented boundary vector, with coefficients counting signed traversals.
The closedness condition is zero net outflow at every vertex of each boundary.
A hole supplies no face. Curl measures circulation around each filled face.
The two span conditions select the orthogonal decomposition and prevent
moving a harmonic flow arbitrarily between summands.
-/

abbrev Flow (E : Type) [Fintype E] := EuclideanSpace ℝ E

variable {V E F : Type} [Fintype E] [DecidableEq V]

def incidence (s t : E → V) (v : V) : Flow E :=
  WithLp.toLp 2 fun e => (if s e = v then (1 : ℝ) else 0) -
    (if t e = v then 1 else 0)

def divergence (s t : E → V) (w : Flow E) (v : V) : ℝ :=
  inner ℝ (incidence s t v) w

def curl (b : F → Flow E) (w : Flow E) (f : F) : ℝ :=
  inner ℝ (b f) w

def Decomposition (s t : E → V) (b : F → Flow E) (w u₁ u₂ u₃ : Flow E) : Prop :=
  w = u₁ + u₂ + u₃ ∧
  u₁ ∈ Submodule.span ℝ (Set.range b) ∧
  u₂ ∈ Submodule.span ℝ (Set.range (incidence s t)) ∧
  divergence s t u₁ = 0 ∧ curl b u₂ = 0 ∧
  divergence s t u₃ = 0 ∧ curl b u₃ = 0

/-! In the posted diagram vertex 0 is A and 1 is B.
The coordinates are A → B (lower arc), B → A (upper arc), in that order. -/

def src : Fin 2 → Fin 2 := id
def tgt : Fin 2 → Fin 2 := ![1, 0]
def arcs (x y : ℝ) : Flow (Fin 2) := WithLp.toLp 2 ![x, y]
def lens : Unit → Flow (Fin 2) := fun _ => arcs 1 1
def hole : Empty → Flow (Fin 2) := Empty.elim

theorem main :
    (∀ {V E F : Type} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V]
      (s t : E → V) (b : F → Flow E), (∀ f, divergence s t (b f) = 0) →
      ∀ w : Flow E, ∃ u₁ u₂ u₃, Decomposition s t b w u₁ u₂ u₃) ∧
    (∀ f, divergence src tgt (lens f) = 0) ∧
    divergence src tgt (arcs 1 2) = ![-1, 1] ∧
    curl lens (arcs 1 2) () = 3 ∧
    Decomposition src tgt lens (arcs 1 2)
      (arcs (3/2) (3/2)) (arcs (-1/2) (1/2)) 0 ∧
    Decomposition src tgt hole (arcs 1 2)
      0 (arcs (-1/2) (1/2)) (arcs (3/2) (3/2)) := by
  sorry

end

end OMA.S_mo_352366_c2
