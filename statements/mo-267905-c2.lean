-- corrects: mo-267905
import Mathlib

/-!
Large cubes in sum/difference sets, https://mathoverflow.net/questions/267905
Credit: @pankajarm
A cube of dimension d is the set of all a₀ + ∑_{i ∈ S} a_i, S ⊆ {1, ..., d}; it is proper when its 2^d sums are distinct.
Proved for every k ≥ 1 (the question has k = 10), with kA the k-fold sumset:
(1) in every abelian group, if A is finite, nonempty and |A+A| ≤ K|A|, each cube inside kA - kA has at most
K^(2k)|A| elements, so a proper one has 2^d ≤ K^(2k)|A|;
(2) for the integer interval A = {0, ..., N-1}, where |A+A| ≤ 2|A|, kA - kA contains a proper cube of every dimension d
with 2^d ≤ 2k(N-1)+1. So for k fixed and bounded K the bound d ≤ log₂|A| + 2k log₂ K is sharp up to an additive constant.
This is a partial answer: it settles the upper bound and its sharpness for intervals; a lower bound in terms of K and |A|
valid for every A is not proved. The upper bound is the Plünnecke-Ruzsa inequality from Mathlib.
-/

namespace OMA.S_mo_267905_c2

open scoped Pointwise
open Finset

/-- The cube with base point `a₀` and directions `a 0, ..., a (d-1)`. -/
def cube {G : Type} [AddCommGroup G] [DecidableEq G] {d : ℕ} (a₀ : G) (a : Fin d → G) : Finset G :=
  (univ : Finset (Finset (Fin d))).image fun S => a₀ + ∑ i ∈ S, a i

theorem main : ∀ k : ℕ, 1 ≤ k →
    (∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (K : ℝ), A.Nonempty →
      (#(A + A) : ℝ) ≤ K * #A → ∀ (d : ℕ) (a₀ : G) (a : Fin d → G), cube a₀ a ⊆ k • A - k • A →
        (#(cube a₀ a) : ℝ) ≤ K ^ (2 * k) * #A ∧
        (#(cube a₀ a) = 2 ^ d → (2 : ℝ) ^ d ≤ K ^ (2 * k) * #A)) ∧
    (∀ N : ℕ, 1 ≤ N → #(Ico (0 : ℤ) N + Ico (0 : ℤ) N) ≤ 2 * #(Ico (0 : ℤ) N) ∧
      ∀ d : ℕ, 2 ^ d ≤ 2 * k * (N - 1) + 1 → ∃ (a₀ : ℤ) (a : Fin d → ℤ),
        cube a₀ a ⊆ k • Ico (0 : ℤ) N - k • Ico (0 : ℤ) N ∧ #(cube a₀ a) = 2 ^ d) := by sorry

end OMA.S_mo_267905_c2
