-- corrects: mo-313721
import Mathlib

/-!
https://mathoverflow.net/questions/313721

A linear-time reduction to beating the matching ceiling, including the
high-accuracy approximation obstruction. Graphs have vertices 0,...,n-1.
A cover lists just its nontrivial paths. Every unlisted vertex is a singleton
component of the spanning subgraph, contributing zero edges.

For n ≥ 3 the input is unary (n-3), then the pairs of unary endpoints, each
unary integer terminated by false. A two-state sequential transducer reads
one bit per transition and emits at most two. Its initial state is true.
-/

namespace OMA.S_mo_313721_c2

abbrev Edges := List (ℕ × ℕ)

def Valid (n : ℕ) (E : Edges) : Prop :=
  ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

def Adj (E : Edges) (x y : ℕ) : Prop :=
  (x,y) ∈ E ∨ (y,x) ∈ E

def HamiltonianPath (n : ℕ) (E : Edges) : Prop :=
  ∃ p : List ℕ, p.Perm (List.range n) ∧ p.IsChain (Adj E)

def Cover (n : ℕ) (E : Edges) (P : List (List ℕ)) : Prop :=
  P.flatten.Nodup ∧ (∀ v ∈ P.flatten, v < n) ∧
    ∀ p ∈ P, 2 ≤ p.length ∧ p.IsChain (Adj E)

def score (P : List (List ℕ)) : ℕ :=
  P.flatten.length - P.length

def Approx (n : ℕ) (E : Edges) (P : List (List ℕ)) : Prop :=
  Cover n E P ∧ ∀ Q, Cover n E Q → (n - 1) * score Q ≤ n * score P

def unary (k : ℕ) : List Bool := List.replicate k true ++ [false]

def encode (n : ℕ) (E : Edges) : List Bool :=
  unary (n - 3) ++ E.flatMap (fun e => unary e.1 ++ unary e.2)

def run (step : Bool → Bool → Bool × List Bool) : Bool → List Bool → List Bool
  | _, [] => []
  | q, b :: bs => (step q b).2 ++ run step (step q b).1 bs

/-- Hamiltonian path reduces in one streaming pass to deciding whether a
spanning path cover can have strictly more than N/2 edges. Even a feasible
(1 - 1/N)-approximation on the output suffices to decide the input by that
same threshold test. Thus an FPTAS would give a polynomial HP algorithm. -/
theorem main :
    ∃ step : Bool → Bool → Bool × List Bool,
      (∀ q b, (step q b).2.length ≤ 2) ∧
      ∀ (n : ℕ) (E : Edges), 3 ≤ n → Valid n E →
        let N := 2 * n - 3
        Valid N E ∧
        run step true (encode n E) = encode N E ∧
        (HamiltonianPath n E ↔ ∃ P, Cover N E P ∧ N < 2 * score P) ∧
        (∀ P, Approx N E P → (HamiltonianPath n E ↔ N < 2 * score P)) := by sorry

end OMA.S_mo_313721_c2
