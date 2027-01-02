-- corrects: mo-238448
import Mathlib

/-!
For each fixed k ≥ 3 we prove NP-hardness of testing whether the edge
chromatic number is at most three, by reduction from 3-colouring 4-regular
simple graphs (Dailey, Discrete Math. 30 (1980), 289–293, even planar).

Each vertex has four input slots holding incident edge IDs. Two different
vertices are adjacent iff they share an ID. This representation also allows
more general inputs, and includes every simple 4-regular graph by numbering
edges and listing them at both ends.

We use a restricted polynomial-time many-one reduction model. A single
finite table independent of input size emits d edges per vertex. Each output
coordinate copies an input ID or uses a vertex-local constant. Thus one
sequential pass suffices with O(n k d) word operations and polynomial bit
cost on explicit lists. The complexity interpretation uses the cited
NP-completeness theorem externally. Coordinates are vertices in disjoint
parts and injectivity excludes repeated hyperedges.

https://mathoverflow.net/questions/238448
-/
namespace OMA.S_mo_238448_c2

def graph3 {n m : ℕ} (a : Fin n → Fin 4 → Fin m) : Prop :=
  ∃ c : Fin n → Fin 3, ∀ v w, v ≠ w → ∀ i j, a v i = a w j → c v ≠ c w

def edge3 {E V : Type} {k : ℕ} (H : E → Fin k → V) : Prop :=
  ∃ c : E → Fin 3, ∀ e f, e ≠ f → ∀ j, H e j = H f j → c e ≠ c f

def run {n m d b k : ℕ} (T : Fin d → Fin k → Fin b ⊕ Fin 4)
    (a : Fin n → Fin 4 → Fin m) (e : Fin n × Fin d) (j : Fin k) :
    (Fin n × Fin b) ⊕ Fin m :=
  match T e.2 j with
  | .inl x => .inl (e.1, x)
  | .inr i => .inr (a e.1 i)

theorem main : ∀ k : ℕ, 3 ≤ k → ∃ d b : ℕ, ∃ T : Fin d → Fin k → Fin b ⊕ Fin 4,
    ∀ n m : ℕ, ∀ a : Fin n → Fin 4 → Fin m, (∀ v, Function.Injective (a v)) →
      Function.Injective (run T a) ∧ (graph3 a ↔ edge3 (run T a)) := by sorry

end OMA.S_mo_238448_c2
