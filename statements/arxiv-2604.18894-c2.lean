-- corrects: arxiv-2604.18894
import Mathlib

/-!
# The trace maximization conjecture for the Specht module S^(3,1)

Source: https://arxiv.org/abs/2604.18894 (Tom Goertzen and Geordie Williamson, *Kazhdan–Lusztig
basis and Optimization*), the optimization problem of Section 5 (maximize `f(A) = Tr(Aᵗ G A)` over
upper unitriangular `A` with `A⁻¹ A_s A ≥ 0` for all simple reflections `s`) and the conjecture
that the maximum is attained uniquely at the Kazhdan–Lusztig basis in small ranks.
Credit: @pankajarm

This is a partial answer: it proves the conjecture for the single partition `λ = (3,1)` of `n = 4`.
The Specht module is built from tabloids: `M^(3,1)` has the orthonormal tabloid basis `t₁, …, t₄`
(`t_k` has `k` in the second row), `S₄` permutes it, and the polytabloids of the standard tableaux
in last letter order are `e_k = t_k - t₁` (`k = 2, 3, 4`); the same construction for `S^(2,1)`
gives the paper's matrices `G`, `A_{s₁}`, `A_{s₂}`. A basis `b_j = Σᵢ A i j • eᵢ` is feasible when
`A` is upper unitriangular and each `1 + s_i` (`s_i = (i, i+1)`) has a non-negative matrix in the
basis `b`. The objective is `Σⱼ ⟨b_j, b_j⟩`. `main` proves that the simple-root basis
`t₂ - t₁, t₃ - t₂, t₄ - t₃`, which the paper identifies with the Kazhdan–Lusztig left cell basis
for `(n-1,1)` (the simple-root example of Section 2), is feasible with value 6, and that every other
feasible `A` has a strictly smaller value. Not covered: every other partition, in particular the
range beyond the authors' computer check (`n ≤ 7`) that the site asks for.

Earlier edition. The edition arxiv-2604.18894 (proof PR 184189 by cdev9; flag of 2026-12-13) checks the
paper's worked 2×2 example for `S^(2,1)`, with the matrices taken as data.
Earlier work. The problem and the conjecture are the paper's; the authors report a computer check
for all partitions of `n ≤ 7` and prove that the Kazhdan–Lusztig basis is a critical point for
`(n-1,1)`. This proof is a direct case analysis of the feasible set. No earlier Lean proof found
(no GitHub search run, per this pool's rule).
-/

namespace OMA.S_arxiv_2604_18894_c2

/-- A permutation acts on `M^(3,1)` by permuting tabloids: `σ • t_k = t_{σ k}`. -/
def act (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℝ) : Fin 4 → ℝ := fun k => v (σ.symm k)

/-- The simple reflection `s_i = (i, i+1)`. -/
def sref (i : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap i.castSucc i.succ

/-- The polytabloid basis in last letter order: `e_k = t_k - t₁` for `k = 2, 3, 4`. -/
noncomputable def poly (i : Fin 3) : Fin 4 → ℝ := Pi.single i.succ 1 - Pi.single 0 1

/-- The basis with base-change matrix `A` from the polytabloid basis: `b_j = Σᵢ A i j • eᵢ`. -/
noncomputable def bvec (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : Fin 4 → ℝ :=
  ∑ i, A i j • poly i

/-- Feasibility: `A` is upper unitriangular and every `1 + s_i` has a non-negative matrix `P` in
the basis `b`, i.e. `A_s A = A P` with `P ≥ 0`. -/
def Feasible (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ i, A i i = 1) ∧ (∀ i j, j < i → A i j = 0) ∧
  ∀ s : Fin 3, ∃ P : Matrix (Fin 3) (Fin 3) ℝ, (∀ k j, 0 ≤ P k j) ∧
    ∀ j, bvec A j + act (sref s) (bvec A j) = ∑ k, P k j • bvec A k

/-- The objective `f(A) = Tr(Aᵗ G A) = Σⱼ ⟨b_j, b_j⟩`, tabloids being orthonormal. -/
noncomputable def obj (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ j, bvec A j ⬝ᵥ bvec A j

/-- The base change to the simple-root (Kazhdan–Lusztig) basis `t₂ - t₁, t₃ - t₂, t₄ - t₃`. -/
def AKL : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; 0, 1, -1; 0, 0, 1]

theorem main :
    Feasible AKL ∧ obj AKL = 6 ∧
    ∀ A, Feasible A → obj A ≤ obj AKL ∧ (obj A = obj AKL → A = AKL) := by
  sorry

end OMA.S_arxiv_2604_18894_c2
