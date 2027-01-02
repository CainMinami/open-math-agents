-- corrects: mo-430370
import Mathlib

/-!
Anisotropic Calderon-Zygmund decomposition, https://mathoverflow.net/questions/430370
Credit: @pankajarm
This is a partial answer: it settles Giorgio Metafune's remark in the comments. For integers
k, h ≥ 2 and p = log h / log k (e.g. k = 2, h = 4 gives parabolic p = 2), every cylinder
[x₀, x₀ + R)^d × [t₀, t₀ + R^p) splits into k^d·h translated cylinders of exactly the same
shape (R/k, (R/k)^p): each child lies in the parent and each point of the parent lies in
exactly one child (the nesting property used by the dyadic stopping-time argument).
Exponents p not of the form log h / log k and the decomposition itself are not covered.
-/

namespace OMA.S_mo_430370_c2

/-- The half-open cylinder `[x₀, x₀ + R)^d × [t₀, t₀ + R^p)` in `ℝ^d × ℝ`. -/
def cyl {d : ℕ} (p : ℝ) (x0 : Fin d → ℝ) (t0 R : ℝ) : Set ((Fin d → ℝ) × ℝ) :=
  Set.pi Set.univ (fun j => Set.Ico (x0 j) (x0 j + R)) ×ˢ Set.Ico t0 (t0 + R ^ p)

/-- The child with spatial index `a` and time index `b` (radius `R / k`). -/
def child {d : ℕ} (p : ℝ) (k h : ℕ) (x0 : Fin d → ℝ) (t0 R : ℝ) (a : Fin d → Fin k)
    (b : Fin h) : Set ((Fin d → ℝ) × ℝ) :=
  cyl p (fun j => x0 j + (a j : ℝ) * (R / k)) (t0 + (b : ℝ) * (R ^ p / h)) (R / k)

theorem main : ∀ (d k h : ℕ), 2 ≤ k → 2 ≤ h → ∀ (x0 : Fin d → ℝ) (t0 R : ℝ), 0 < R →
    (R / k) ^ (Real.log h / Real.log k) = R ^ (Real.log h / Real.log k) / h ∧
    (∀ (a : Fin d → Fin k) (b : Fin h),
      child (Real.log h / Real.log k) k h x0 t0 R a b ⊆ cyl (Real.log h / Real.log k) x0 t0 R) ∧
    (∀ z ∈ cyl (Real.log h / Real.log k) x0 t0 R,
      ∃! ab : (Fin d → Fin k) × Fin h, z ∈ child (Real.log h / Real.log k) k h x0 t0 R ab.1 ab.2) := by
  sorry

end OMA.S_mo_430370_c2
