-- corrects: mo-283197
import Mathlib

/-!
MathOverflow 283197 and 283180. We interpret constructive implication as
producing an explicit witness to failure of downward closure under EC.
A direct witness works even without the conjecture.
-/
namespace OMA.S_mo_283197_c2

/-- A deterministic edge query tree of depth at most k deciding P on the
remaining possible inputs S. A leaf has a constant answer on S. -/
inductive Decides {n : ℕ} (P : SimpleGraph (Fin n) → Prop) :
    ℕ → Set (SimpleGraph (Fin n)) → Prop where
  | leaf {k S} (h : ∀ G ∈ S, ∀ H ∈ S, P G ↔ P H) : Decides P k S
  | query {k S} (i j : Fin n) (hne : i ≠ j)
      (yes : Decides P k {G | G ∈ S ∧ G.Adj i j})
      (no : Decides P k {G | G ∈ S ∧ ¬ G.Adj i j}) :
      Decides P (k + 1) S

/-- Every nonconstant monotone graph property invariant under isomorphism
requires all unordered vertex pairs in the worst case. -/
def EvasivenessConjecture : Prop :=
  ∀ (n : ℕ) (P : SimpleGraph (Fin n) → Prop),
    (∀ G H, Nonempty (G ≃g H) → (P G ↔ P H)) →
    (Monotone P ∨ Antitone P) →
    (∃ G H, P G ∧ ¬ P H) →
    ∀ k, Decides P k Set.univ → n.choose 2 ≤ k

/-- Faithful unit vectors with distinct projective directions. -/
def Representable {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n → Fin d → ℝ, (∀ i, dotProduct (v i) (v i) = 1) ∧
    ∀ i j, i ≠ j → |dotProduct (v i) (v j)| ≠ 1 ∧
      (G.Adj i j ↔ dotProduct (v i) (v j) = 0)

theorem main : EvasivenessConjecture →
    ∃ n d : ℕ, ∃ G H : SimpleGraph (Fin n), H ≤ G ∧
      Representable d G ∧ ¬ Representable d H := by sorry

end OMA.S_mo_283197_c2
