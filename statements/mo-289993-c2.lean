-- corrects: mo-289993
import Mathlib

/-!
https://mathoverflow.net/questions/289993

A necessary quantitative condition for a uniform Morse box. We test the
guarantee even on phases with Hessian μI. For smooth functions the second
derivatives along lines specify the full Hessian by polarization. The
third derivative bound uses the ℓ¹ norm on directions, so it includes
every phase whose third partial derivatives are bounded by M.
-/
namespace OMA.S_mo_289993_c2

open scoped ContDiff

abbrev Space (n : ℕ) := Fin n → ℝ

def box {n : ℕ} (ε : ℝ) : Set (Space n) := {x | ∀ i, |x i| < ε}

def phase {n : ℕ} (μ M ε : ℝ) (g : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧
  (∀ v : Space n, deriv (fun t : ℝ => g (t • v)) 0 = 0 ∧
    iteratedDeriv 2 (fun t : ℝ => g (t • v)) 0 = μ * ∑ i, (v i)^2) ∧
  ∀ x ∈ box (n := n) ε, ∀ v : Space n,
    |iteratedDeriv 3 (fun t : ℝ => g (x + t • v)) 0| ≤ M * (∑ i, |v i|)^3

def hasMorseBox {n : ℕ} (ε : ℝ) (g : Space n → ℝ) : Prop :=
  ∃ (e : OpenPartialHomeomorph (Space n) (Space n)) (k : Fin (n+1)),
    box ε ⊆ e.source ∧ e 0 = 0 ∧
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∀ y ∈ e.target, g (e.symm y) = g 0 +
      ∑ i : Fin n, (if i.val < k.val then (-1 : ℝ) else 1) * (y i)^2

theorem main : ∀ (n : ℕ), 0 < n → ∀ μ M ε : ℝ, 0 < μ → 0 < M → 0 < ε →
    (∀ g : Space n → ℝ, phase μ M ε g → hasMorseBox ε g) →
    M * (n : ℝ)^2 * ε ≤ 2 * μ := by sorry

end OMA.S_mo_289993_c2
