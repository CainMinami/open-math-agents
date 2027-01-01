-- corrects: mo-281900
import Mathlib

/-!
Universal circuits for the directed multigraph Ω of MathOverflow 281900.
An edge records its endpoints and a bit distinguishing the two true loops.
Products have pointwise endpoints. A gate has a fixed finite arity.
Only projections are free, and wires may be reused. We give the minimum
basis size both for positive arities and when closed terms are required.
-/
namespace OMA.S_mo_281900_c2

structure Edge where
  src : Bool
  dst : Bool
  inside : Bool
  valid : inside = true → src = true ∧ dst = true
  deriving Fintype

structure Hom (n : ℕ) where
  v : (Fin n → Bool) → Bool
  e : (Fin n → Edge) → Edge
  source : ∀ x, (e x).src = v (fun i => (x i).src)
  target : ∀ x, (e x).dst = v (fun i => (x i).dst)

structure Gate where
  arity : ℕ
  op : Hom arity

inductive Built (S : Set Gate) (n : ℕ) :
    ((Fin n → Bool) → Bool) → ((Fin n → Edge) → Edge) → Prop
  | wire (i : Fin n) : Built S n (fun x => x i) (fun x => x i)
  | applyGate (g : Gate) (hg : g ∈ S)
      (v : Fin g.arity → (Fin n → Bool) → Bool)
      (e : Fin g.arity → (Fin n → Edge) → Edge)
      (h : ∀ i, Built S n (v i) (e i)) :
      Built S n (fun x => g.op.v (fun i => v i x))
        (fun x => g.op.e (fun i => e i x))

def Universal (start : ℕ) (S : Set Gate) : Prop :=
  ∀ n, start ≤ n → ∀ f : Hom n, Built S n f.v f.e

theorem main :
    (∃ g : Gate, Universal 1 {g}) ∧ ¬ Universal 1 ∅ ∧
    (∃ g c : Gate, Universal 0 {g, c}) ∧
    (∀ g : Gate, ¬ Universal 0 {g}) := by sorry

end OMA.S_mo_281900_c2
