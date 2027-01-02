-- corrects: mo-266728
import Mathlib

/-!
Eilon, https://mathoverflow.net/questions/266728 (CC BY-SA 3.0).

A construction by completion. Reserve any slot k. Pick the remaining columns
on their coordinate hyperplanes with sum one. For each possible pivot p,
expand the standard basis in the frame consisting of those columns and e_p.
Discard singular frames and negative pivot coordinates. The remaining choices
are a clipped simplex in the weights u, cut by one equation and lower bounds
u_i ≥ -C_ij / w_j for positive w_j (zero w_j requires C_ij ≥ 0).
The last column is given explicitly. In dimension four this gives four
charts for each fixed triple, with three weights and one linear equation.
-/

namespace OMA.S_mo_266728_c2
open scoped Matrix

def Config {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, A i i = 0) ∧
    convexHull ℝ (Set.range A.col) ∩ {v : Fin n → ℝ | ∀ i, 0 ≤ v i} =
      stdSimplex ℝ (Fin n)

noncomputable def e {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

def Completion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : Prop :=
  (∀ i, i ≠ k → A i i = 0 ∧ ∑ l, A l i = 1) ∧
  ∃ (p : Fin n) (C : Matrix (Fin n) (Fin n) ℝ) (w u : Fin n → ℝ),
    (∀ j, C k j = 0 ∧ 0 ≤ w j ∧
      A *ᵥ C.col j + w j • e p = e j) ∧
    u k = 0 ∧ (∀ i, 0 ≤ u i) ∧ (∑ i, u i) < 1 ∧
    (A *ᵥ u) k = e p k ∧
    (∀ i j, -C i j ≤ w j * u i) ∧
    A.col k = (1 - ∑ i, u i)⁻¹ • (e p - A *ᵥ u)

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (n = 0 → Config A) ∧ ∀ k, (Config A ↔ Completion A k) := by sorry

end OMA.S_mo_266728_c2
