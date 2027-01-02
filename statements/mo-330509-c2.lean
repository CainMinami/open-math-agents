-- corrects: mo-330509
import Mathlib

/-!
MathOverflow 330509. For a palette of k+1 colours distinguish colour k
(by symmetry any colour). Use the chromatic index for optimal colourings,
or take k = Δ for the Vizing palette. Set b = 1 to count only used colours
and b = 0 to include empty classes. The same computation applies to regular
Class 2, vertex-transitive and Cayley graphs without extra assumptions.

The subset recurrence strips only inclusion-maximal matchings after the
distinguished class is removed. Its states are edge sets and palette sizes.
-/
namespace OMA.S_mo_330509_c2

abbrev Edge (n : ℕ) := Sym2 (Fin n)
variable {n : ℕ}

def matching (S : Finset (Edge n)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, ∀ v : Fin n, v ∈ e → v ∈ f → e = f

instance (S : Finset (Edge n)) : Decidable (matching S) := by
  unfold matching
  infer_instance

def layers : ℕ → Finset (Edge n) → Bool
  | 0, S => decide (S = ∅)
  | k+1, S => decide (∃ M ∈ S.powerset, matching M ∧
      (∀ T ∈ S.powerset, M ⊆ T → matching T → T ⊆ M) ∧ layers k (S \ M) = true)

def sizes (S : Finset (Edge n)) (k b : ℕ) : Finset ℕ :=
  (S.powerset.filter fun M => matching M ∧ b ≤ M.card ∧ layers k (S \ M) = true).image
    Finset.card

def proper (S : Finset (Edge n)) (r : ℕ) (c : Edge n → ℕ) : Prop :=
  (∀ e ∈ S, c e < r) ∧ ∀ i, matching (S.filter fun e => c e = i)

def attainable (S : Finset (Edge n)) (k b : ℕ) : Set ℕ :=
  {m | b ≤ m ∧ ∃ c, proper S (k+1) c ∧ (S.filter fun e => c e = k).card = m}

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k b : ℕ),
    let D := sizes G.edgeFinset k b
    let A := attainable G.edgeFinset k b
    (↑D : Set ℕ) = A ∧ ∀ h : D.Nonempty, IsLeast A (D.min' h) ∧ IsGreatest A (D.max' h) := by sorry

end OMA.S_mo_330509_c2
