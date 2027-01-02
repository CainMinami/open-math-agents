-- corrects: mo-220107
import Mathlib

/-!
Can one recover a Dirichlet series from all its samples on the given lattice?
We require ordinary convergence in increasing denominator order at each
sample. Coefficient a n belongs to the positive integer n + 1.
https://mathoverflow.net/questions/220107
-/
namespace OMA.S_mo_220107_c2

open Filter Finset

def Samples (a : ℕ → ℂ) (D : ℤ → ℂ) : Prop :=
  ∀ m : ℤ, Tendsto (fun N : ℕ => ∑ n ∈ range N,
    a n / ((n : ℂ) + 1) ^ ((1 : ℂ) / 2 + Complex.I * m)) atTop (nhds (D m))

theorem main : ∀ (a b : ℕ → ℂ) (D : ℤ → ℂ),
    Samples a D → Samples b D → a = b := by sorry

end OMA.S_mo_220107_c2
