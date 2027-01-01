-- corrects: mo-76825
import Mathlib

/-!
For a finite connected unweighted graph, rank missing unordered pairs once
by original distance and take the first k, breaking ties arbitrarily.
If at most k pairs have distance greater than d ≥ 2, this gives a d/2
approximation. In particular it is optimal whenever the budget covers
all pairs farther apart than two, including every graph of diameter two.
-/

namespace OMA.S_mo_76825_c2

open SimpleGraph
noncomputable section

variable {V : Type} [Fintype V]

open Classical in
def pairs (V : Type) [Fintype V] : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset

open Classical in
def missing (G : SimpleGraph V) : Finset (Sym2 V) :=
  (pairs V) \ G.edgeFinset

def lengthOf (G : SimpleGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨G.dist, fun _ _ => dist_comm⟩

def augment (G : SimpleGraph V) (S : Finset (Sym2 V)) : SimpleGraph V :=
  G ⊔ fromEdgeSet (S : Set (Sym2 V))

def average (G : SimpleGraph V) : ℚ :=
  (↑(∑ e ∈ pairs V, lengthOf G e) : ℚ) / (pairs V).card

open Classical in
def longest (G : SimpleGraph V) (k : ℕ) (S : Finset (Sym2 V)) : Prop :=
  S ⊆ missing G ∧ S.card = k ∧
    ∀ e ∈ missing G \ S, ∀ f ∈ S, lengthOf G e ≤ lengthOf G f

open Classical in
theorem main :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ k : ℕ, 0 < k → k ≤ (missing G).card →
      (∃ S, longest G k S) ∧
      ∀ S, longest G k S →
        ∀ T : Finset (Sym2 V), T ⊆ missing G → T.card = k →
          (∀ d : ℕ, 2 ≤ d → ((missing G).filter (fun e => d < lengthOf G e)).card ≤ k →
            2 * average (augment G S) ≤ (d : ℚ) * average (augment G T)) ∧
          (((missing G).filter (fun e => 2 < lengthOf G e)).card ≤ k →
            average (augment G S) ≤ average (augment G T)) := by sorry

end
end OMA.S_mo_76825_c2
