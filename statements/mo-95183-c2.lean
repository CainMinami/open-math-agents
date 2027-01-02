-- corrects: mo-95183
import Mathlib

/-!
Find polynom p(z) with values in C[S_n] such that p'(z) = ∑ (Id+(1i))/(z-z_i) p(z)
[Knizhnik-Zamolodchikov equation for S_n], https://mathoverflow.net/questions/95183
Credit: @pankajarm

This is a partial answer: `main` solves the equation completely for `m = 1` and the vector
(permutation) representation on `ℂ^(n+1)`, the case of which the question says "Even for vector
representation in C^n I do not know the nice solution". Put `P = ∏ (z - a i)` and
`P_i = P / (z - a i)`. For constants `c₀`, `c i` and any polynomial `G` with
`G' = c₀ P - ∑ c i P_i`, the vector with first coordinate `P G' - P' G` and `i`-th coordinate
`P_i (G + c i P)` is a polynomial solution; every polynomial solution has this form; and for each
`z₀` that is not a pole and each initial vector `v` there is exactly one polynomial solution with
`p(z₀) = v`. So all solutions are polynomial, given by one integration of a polynomial.
The symmetric group acts on `Fin (n+1)`, whose element `0` is the letter `1` of the question; the
poles need not be distinct. Other representations (in particular the regular one) and other
values of `m` are not covered.
-/

namespace OMA.S_mo_95183_c2

open Polynomial

/-- The permutation representation on vectors with entries in `R`. -/
def act {R : Type} {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1) → R) :
    Fin (n + 1) → R := fun k => v (σ⁻¹ k)

/-- `p' = ∑ i, (Id + (0 i)) / (z - a i) p` at every `z` that is not a pole. -/
def IsSolution {n : ℕ} (a : Fin n → ℂ) (p : Fin (n + 1) → ℂ[X]) : Prop :=
  ∀ z : ℂ, (∀ i, z ≠ a i) →
    (fun k => (derivative (p k)).eval z) =
      ∑ i : Fin n, (z - a i)⁻¹ •
        ((fun k => (p k).eval z) + act (Equiv.swap 0 i.succ) (fun k => (p k).eval z))

/-- `∏ (X - a i)`. -/
noncomputable def P {n : ℕ} (a : Fin n → ℂ) : ℂ[X] := ∏ i, (X - C (a i))

/-- `∏ (X - a j)` over `j ≠ i`. -/
noncomputable def Pd {n : ℕ} (a : Fin n → ℂ) (i : Fin n) : ℂ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (a j))

/-- `G' = c₀ P - ∑ c i P_i`. -/
def IsPotential {n : ℕ} (a : Fin n → ℂ) (c₀ : ℂ) (c : Fin n → ℂ) (G : ℂ[X]) : Prop :=
  derivative G = C c₀ * P a - ∑ i, C (c i) * Pd a i

/-- The explicit solution. -/
noncomputable def sol {n : ℕ} (a c : Fin n → ℂ) (G : ℂ[X]) : Fin (n + 1) → ℂ[X] :=
  Fin.cons (P a * derivative G - derivative (P a) * G) (fun i => Pd a i * (G + C (c i) * P a))

theorem main : ∀ (n : ℕ) (a : Fin n → ℂ),
    (∀ c₀ c G, IsPotential a c₀ c G → IsSolution a (sol a c G)) ∧
    (∀ p, IsSolution a p → ∃ c₀ c G, IsPotential a c₀ c G ∧ p = sol a c G) ∧
    (∀ (z₀ : ℂ) (v : Fin (n + 1) → ℂ), (∀ i, z₀ ≠ a i) →
      ∃! p : Fin (n + 1) → ℂ[X], IsSolution a p ∧ ∀ k, (p k).eval z₀ = v k) := by sorry

end OMA.S_mo_95183_c2
