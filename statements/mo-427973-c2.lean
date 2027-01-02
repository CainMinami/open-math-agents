-- corrects: mo-427973
import Mathlib

/-!
For the adjacency eigenvalue q + 1 - l, the Ihara quadratic has conjugate
roots z and conj z precisely in the Ramanujan interval. Evaluating its
factorization at 0 and 1 gives two squared distances. The half-turn about
1/2 exchanges the marked points and transports the entire set of witnesses.
The exchanged real parameters need not correspond to another graph.
https://mathoverflow.net/questions/427973
-/
namespace OMA.S_mo_427973_c2

def Band (q l : ℝ) : Prop :=
  q + 1 - 2 * Real.sqrt q ≤ l ∧ l ≤ q + 1 + 2 * Real.sqrt q

def Witness (q l : ℝ) (z : ℂ) : Prop :=
  Complex.normSq z = q ∧ Complex.normSq (1 - z) = l

/-- Pointwise eigenvalue equation for the combinatorial Laplacian D - A. -/
def LapEigen {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : ℝ) : Prop :=
  ∃ f : V → ℝ, f ≠ 0 ∧ ∀ v, (G.degree v : ℝ) * f v -
    (∑ w ∈ G.neighborFinset v, f w) = l * f v

theorem main :
    (∀ q l : ℝ, 0 ≤ q → (Band q l ↔ ∃ z, Witness q l z)) ∧
    (∀ (q l : ℝ) (z : ℂ), Witness q l z ↔ Witness l q (1 - z)) ∧
    (∀ (q l : ℝ) (z : ℂ), Witness q l z ↔
      ∀ t : ℂ, t ^ 2 - (↑q + 1 - ↑l) * t + ↑q =
        (t - z) * (t - star z)) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (q : ℕ), G.Connected → G.IsRegularOfDegree (q + 1) →
      ((∀ l : ℝ, LapEigen G l → l ≠ 0 → Band q l) ↔
       ∀ l : ℝ, LapEigen G l → l ≠ 0 → ∃ z : ℂ, Witness q l z ∧
         ∃ f : V → ℝ, f ≠ 0 ∧ ∀ v,
           (∑ w ∈ G.neighborFinset v, f w) = (2 * z.re) * f v)) := by sorry

end OMA.S_mo_427973_c2
