-- corrects: mo-173033
import Mathlib

/-!
Pavan Sangha, MathOverflow 173033 (CC BY-SA 4.0).
For each fixed k, consider the increasing property α(G) < k.
Enumerate ordered k-tuples, keeping those with distinct entries. Each
candidate requires only polynomial scans of vertices and edges to compute
its two scores. The minima are separate and an empty search returns ⊤.
-/

namespace OMA.S_mo_173033_c2

variable {n k : ℕ}

def inside (f : Fin k → Fin n) (e : Sym2 (Fin n)) : Prop :=
  ∀ v : Fin n, v ∈ e → v ∈ Finset.univ.image f

instance (f : Fin k → Fin n) (e : Sym2 (Fin n)) : Decidable (inside f e) := by
  unfold inside
  infer_instance

def smallAlpha (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ f : Fin k → Fin n, Function.Injective f → ∃ e ∈ G.edgeSet, inside f e

def candidates (n k : ℕ) : Finset (Fin k → Fin n) :=
  Finset.univ.filter fun f => (Finset.univ.image f).card = k

def load (S : Finset (Sym2 (Fin n))) : ℕ :=
  Finset.univ.sup fun v : Fin n => (S.filter fun e => v ∈ e).card

def compute (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    WithTop ℕ × WithTop ℕ :=
  let cost := fun f : Fin k → Fin n => G.edgeFinset.filter (inside f)
  ((candidates n k).inf fun f => (↑(cost f).card : WithTop ℕ),
   (candidates n k).inf fun f => (↑(load (cost f)) : WithTop ℕ))

theorem main :
    ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ H : SimpleGraph (Fin n), G ≤ H → smallAlpha k G → smallAlpha k H) ∧
      Fintype.card (Fin k → Fin n) = n ^ k ∧
      (candidates n k).card ≤ n ^ k ∧
      ∀ r : ℕ,
        ((compute k G).1 ≤ r ↔ ∃ S : Finset (Sym2 (Fin n)), S ⊆ G.edgeFinset ∧
          ¬ smallAlpha k (G.deleteEdges S) ∧ S.card ≤ r) ∧
        ((compute k G).2 ≤ r ↔ ∃ S : Finset (Sym2 (Fin n)), S ⊆ G.edgeFinset ∧
          ¬ smallAlpha k (G.deleteEdges S) ∧
          ∀ v : Fin n, (S.filter fun e => v ∈ e).card ≤ r) := by sorry

end OMA.S_mo_173033_c2
