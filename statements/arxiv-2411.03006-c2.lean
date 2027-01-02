-- corrects: arxiv-2411.03006
import Mathlib

/-!
Neural Networks and (Virtual) Extended Formulations, https://arxiv.org/abs/2411.03006
Christoph Hertrich, Georg Loho
`xc(P)` is the least number of inequalities of a polyhedron that projects affinely onto `P`, and
`vxc(P) = min {xc(Q) + xc(R) | Q, R polytopes, P + Q = R}`.
Question 5.1 of the paper: can `vxc(P)` be (much) smaller than `xc(P)`?
Partial answer: for simplices it cannot. `main` proves (1) `dim P + 1 ≤ xc(P)` and (2) `dim P + 1 ≤ vxc(P)` for every polytope `P` with
more than one point; (3) `xc(P) = vxc(P) = k + 1` for every `k`-dimensional simplex `P` with `k ≥ 1` (in Lean the index is shifted by one).
Still open here: every other polytope; (2) is a linear bound and says nothing about an exponential gap.
`EF m P` says that `P` is the affine image of a set given by `m` inequalities and any number of equations, so `xc(P)` is the least such `m`.
The bound (1) is standard; we did not check whether (2) is in the literature.
The parent stated Proposition 4.3 of the paper, on unique maximisers of Minkowski sums.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2411_03006_c2

open scoped Pointwise
open Matrix

def IsPolytope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  ∃ s : Finset (Fin d → ℝ), s.Nonempty ∧ P = convexHull ℝ (s : Set (Fin d → ℝ))

/-- `P` has an extended formulation with `m` inequalities. -/
def EF {d : ℕ} (m : ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  ∃ (N p : ℕ) (A : Matrix (Fin m) (Fin N) ℝ) (b : Fin m → ℝ) (C : Matrix (Fin p) (Fin N) ℝ) (e : Fin p → ℝ)
    (π : (Fin N → ℝ) →ᵃ[ℝ] (Fin d → ℝ)), P = π '' {y | A *ᵥ y ≤ b ∧ C *ᵥ y = e}

/-- `P` has a virtual extended formulation with `m` inequalities in total. -/
def VEF {d : ℕ} (m : ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  ∃ (Q R : Set (Fin d → ℝ)) (a b : ℕ), IsPolytope Q ∧ IsPolytope R ∧ P + Q = R ∧ EF a Q ∧ EF b R ∧ m = a + b

theorem main :
    (∀ (d m : ℕ) (P : Set (Fin d → ℝ)), IsPolytope P → P.Nontrivial → EF m P →
      Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ m) ∧
    (∀ (d m : ℕ) (P : Set (Fin d → ℝ)), IsPolytope P → P.Nontrivial → VEF m P →
      Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ m) ∧
    (∀ (d k : ℕ) (v : Fin (k + 2) → (Fin d → ℝ)), AffineIndependent ℝ v →
      IsLeast {m | EF m (convexHull ℝ (Set.range v))} (k + 2) ∧
      IsLeast {m | VEF m (convexHull ℝ (Set.range v))} (k + 2)) := by sorry

end OMA.S_arxiv_2411_03006_c2
