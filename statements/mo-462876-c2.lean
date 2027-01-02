-- corrects: mo-462876
import Mathlib

namespace OMA.S_mo_462876_c2

open Polynomial

/-!
For a primitive binary adjacency matrix with distinguished simple Perron root r,
the error in approximating the number of rooted closed walks of length k by
r^k is uniformly bounded by N - 1 exactly when the remaining spectrum lies
in the closed unit disk. Length zero counts the N vertices.
https://mathoverflow.net/questions/462876
-/

theorem main : ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (primitive : ∃ n : ℕ, 0 < n ∧ ∀ i j, 0 < ((A ^ n) i j).re)
    (r : ℝ) (hr : 0 < r)
    (simple : A.charpoly.roots.count (r : ℂ) = 1)
    (dominant : ∀ z ∈ A.charpoly.roots, z ≠ (r : ℂ) → ‖z‖ < r),
    (∀ z ∈ A.charpoly.roots, z ≠ (r : ℂ) → ‖z‖ ≤ 1) ↔
    ∀ k : ℕ, ‖(A ^ k).trace - (r : ℂ) ^ k‖ ≤ (N : ℝ) - 1 := by sorry

end OMA.S_mo_462876_c2
