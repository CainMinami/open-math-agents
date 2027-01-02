-- corrects: mo-214996
import Mathlib

/-!
MathOverflow 214996 allows other positive laws. For any finite positive
law, enumerate edge labels with their iid weights. The CDF test uses
only coefficients of det((X+t)I-M), without computing any roots.
There are n edges and n+1 vertices as in the displayed matrix.
-/
namespace OMA.S_mo_214996_c2
open Matrix Polynomial MeasureTheory
noncomputable section

def path {n : ℕ} (v : Fin n → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j =>
    if h : i.val + 1 = j.val then (Real.sqrt (v ⟨i.val, by omega⟩))⁻¹ else 0
  A + Aᴴ

def largest {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  let h : (path v).IsHermitian := by
    unfold Matrix.IsHermitian path
    simp [add_comm]
  Finset.univ.sup' Finset.univ_nonempty h.eigenvalues

def passes {n : ℕ} (v : Fin n → ℝ) (t : ℝ) : Prop :=
  let q := (path v).charpoly.comp (X + C t)
  ∀ k ∈ q.support, 0 ≤ q.coeff k

open Classical in
theorem main : ∀ (n m : ℕ) (a p : Fin m → ℝ),
    (∀ j, 0 < a j) → (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Ω → Fin n → Fin m),
    (∀ w, MeasurableSet {ω | W ω = w}) →
    (∀ w, μ.real {ω | W ω = w} = ∏ i, p (w i)) →
    ∀ t : ℝ, μ.real {ω | largest (a ∘ W ω) ≤ t} =
      ∑ w : Fin n → Fin m with passes (a ∘ w) t, ∏ i, p (w i) := by sorry

end
end OMA.S_mo_214996_c2
