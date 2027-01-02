-- corrects: mo-361197
import Mathlib

/-!
MathOverflow 361197, following the min-cost flow recommendation in answer 409004
(pyMCFSimplex). Use a unit-capacity integral min-cost flow backend. A flow is
stored by its support, i.e. the arcs carrying one unit. Costs are exact reals.
The backend contract below is for arbitrary directed networks. No claim about
floating-point roundoff or the internals of a particular library is intended.

Build arcs directly from adjacency lists. A singleton row reserves its only
column. Remove competing arcs before the single solver call. The bound is on
network size, not wall-clock time. Either side may be empty or larger.
-/

namespace OMA.S_mo_361197_c2

abbrev NetworkSolver (V : Type) := Finset (V × V) → (V × V → ℝ) →
  (V → ℤ) → Option (Finset (V × V))

def flow {V : Type} [DecidableEq V] (A : Finset (V × V)) (b : V → ℤ)
    (F : Finset (V × V)) : Prop :=
  F ⊆ A ∧ ∀ v, ((F.filter fun e => e.1 = v).card : ℤ) -
    ((F.filter fun e => e.2 = v).card : ℤ) = b v

def correct {V : Type} [DecidableEq V] (s : NetworkSolver V) : Prop :=
  ∀ A c b, match s A c b with
  | none => ¬ ∃ F, flow A b F
  | some F => flow A b F ∧ ∀ G, flow A b G → ∑ e ∈ F, c e ≤ ∑ e ∈ G, c e

variable {n m : ℕ}
abbrev Vertex (n m : ℕ) := Fin n ⊕ Fin m
abbrev Edge (n m : ℕ) := Fin n × Fin m

def edges (D : Fin n → Finset (Fin m)) : Finset (Edge n m) :=
  Finset.univ.biUnion fun i => (D i).image fun j => (i,j)

def prune (D : Fin n → Finset (Fin m)) : Finset (Edge n m) :=
  (edges D).filter fun e => ∀ i : Fin n, D i = {e.2} → i = e.1

def arc (e : Edge n m) : Vertex n m × Vertex n m := (.inl e.1, .inr e.2)

def supply : Vertex n m → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

def price (w : Edge n m → ℝ) : Vertex n m × Vertex n m → ℝ
  | (.inl i, .inr j) => w (i,j)
  | _ => 0

def decode (D : Fin n → Finset (Fin m)) (F : Finset (Vertex n m × Vertex n m)) :=
  (prune D).filter fun e => arc e ∈ F

def solve (s : NetworkSolver (Vertex n m)) (D : Fin n → Finset (Fin m))
    (w : Edge n m → ℝ) :=
  (s ((prune D).image arc) (price w) supply).map (decode D)

def perfect (D : Fin n → Finset (Fin m)) (M : Finset (Edge n m)) : Prop :=
  M ⊆ edges D ∧ (∀ i, ∃! j, (i,j) ∈ M) ∧ ∀ j, ∃! i, (i,j) ∈ M

theorem main : ∀ (n m d : ℕ) (D : Fin n → Finset (Fin m)) (w : Edge n m → ℝ),
    (∀ i, (D i).card ≤ d) → (∀ e ∈ edges D, 0 < w e) →
    ((prune D).image arc).card ≤ n * d ∧
    (∀ M, perfect D M → M ⊆ prune D) ∧
    (∀ i k j, D i = {j} → i ≠ k → j ∈ D k → (prune D).card < (edges D).card) ∧
    (∀ M : Finset (Edge n m), perfect D M ↔ flow ((prune D).image arc) supply (M.image arc)) ∧
    ∀ s : NetworkSolver (Vertex n m), correct s →
      match solve s D w with
      | none => ¬ ∃ M, perfect D M
      | some M => perfect D M ∧ ∀ N, perfect D N → ∑ e ∈ M, w e ≤ ∑ e ∈ N, w e := by sorry

end OMA.S_mo_361197_c2
