-- corrects: mo-435725
import Mathlib

/-!
MathOverflow 435725, including the author's follow-up about arbitrary samples.
We ask whether a rule can always discard 30–80% of the undirected edges
while discarding only edges absent from every shortest tour. Even an
unrestricted rule is allowed. Historical novelty and practical value
are outside this mathematical question. Size n + 3 includes every size
with at least three cities.
-/

namespace OMA.S_mo_435725_c2

abbrev City (n : ℕ) := Fin (n + 3)

def symmetricDistance {n : ℕ} (D : City n → City n → ℝ) : Prop :=
  (∀ i, D i i = 0) ∧ (∀ i j, i ≠ j → 0 < D i j) ∧ (∀ i j, D i j = D j i)

def nextPos {n : ℕ} (i : City n) : City n :=
  if h : i.val + 1 < n + 3 then ⟨i.val + 1, h⟩ else 0

def cost {n : ℕ} (D : City n → City n → ℝ) (p : Equiv.Perm (City n)) : ℝ :=
  ∑ i, D (p i) (p (nextPos i))

def edges (n : ℕ) : Finset (City n × City n) :=
  Finset.univ.filter fun e => e.1 < e.2

theorem main : ∀ n : ℕ, ∃ remove : (City n → City n → ℝ) → Finset (City n × City n),
    ∀ D, symmetricDistance D →
      remove D ⊆ edges n ∧
      3 * (edges n).card ≤ 10 * (remove D).card ∧
      10 * (remove D).card ≤ 8 * (edges n).card ∧
      ∀ p, (∀ q, cost D p ≤ cost D q) →
        ∀ i, (p i, p (nextPos i)) ∉ remove D ∧ (p (nextPos i), p i) ∉ remove D := by sorry

end OMA.S_mo_435725_c2
