-- corrects: arxiv-2105.15155
import Mathlib

/-!
Polynomial Matrices, Splitting Subspaces and Krylov Subspaces over Finite Fields, https://arxiv.org/abs/2105.15155,
Divya Aggarwal and Samrith Ram.
Question: "Determining σ(m,d;T) for an arbitrary operator T is an open problem", where `σ(m,d;T)` is the number of
`m`-dimensional `W` with `V = W ⊕ TW ⊕ ⋯ ⊕ T^(d-1)W`, `dim V = dm`.
Partial answer: `main` proves that a `T`-splitting `W` of dimension `m` forces every eigenspace
`ker (T - c)` to have dimension at most `m` (because `V = W + (T - c)V`); hence `σ(m,d;T) = 0` for every `T`
having an eigenvalue of geometric multiplicity `> m` (for instance a scalar `T` with `d ≥ 2`, `m ≥ 1`, or any
diagonalizable `T` with a repeated eigenvalue when `m = 1`).
Not covered: every `T` whose eigenspaces all have dimension at most `m`; the paper gives formulae for some of
these, and a formula for arbitrary `T` is open.
Modelling: splitting uses the parent's definition (dimension `m`, independent sum, the sum is `V`).
Parent flaw: its "formula" was a brute-force inclusion-exclusion count, not an answer in terms of `T`.
This vanishing criterion is elementary; we did not check whether it is stated in the paper.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2105_15155_c2

open Module

/-- `W` is `T`-splitting: `dim W = m` and `V = W ⊕ TW ⊕ ⋯ ⊕ T^(d-1) W`. -/
def IsSplitting {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (m d : ℕ) (W : Submodule K V) : Prop :=
  finrank K W = m ∧ iSupIndep (fun i : Fin d => W.map (T ^ i.val)) ∧
    (⨆ i : Fin d, W.map (T ^ i.val)) = ⊤

theorem main : ∀ {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) (m d : ℕ), finrank K V = d * m →
    (∀ W : Submodule K V, IsSplitting T m d W →
      ∀ c : K, finrank K (LinearMap.ker (T - c • LinearMap.id)) ≤ m) ∧
    ((∃ c : K, m < finrank K (LinearMap.ker (T - c • LinearMap.id))) →
      Nat.card {W : Submodule K V // IsSplitting T m d W} = 0) := by sorry

end OMA.S_arxiv_2105_15155_c2
