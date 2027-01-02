-- corrects: arxiv-1811.04524
import Mathlib

/-!
# Weyl group action on zero weight spaces and equivariant multiplicities: the algebraic form in type A

Source: https://arxiv.org/abs/1811.04524 (Dinakar Muthiah, November 2018)
Credit: @pankajarm

## The question

The main conjecture of the paper: the map `H_top(closure of Gr^λ ∩ S_0) → Frac(H_T(pt))`, defined on
the basis of Mirković-Vilonen cycles by sending `[Z]` to its equivariant multiplicity `e_0^T(Z)`, is
`W`-equivariant. Here the left side is the zero weight space of the representation `V(λ)` of the dual
group, with its Weyl group action from Geometric Satake. The paper proves it for `SL_d` and
`λ ≤ d ω₁`. The full conjecture, for all groups and all `λ`, was proved later by Baumann, Kamnitzer
and Knutson (arXiv 1905.08460, subsection named Proof of Muthiah's conjecture).

## What is stated

This is a PARTIAL result: the algebraic statement to which Baumann, Kamnitzer and Knutson reduce the
conjecture, for the groups `SL_{r+1}(ℂ)` of every rank. They show that the equivariant multiplicity
of a cycle `Z`, as a function of a regular element `x` of the Cartan subalgebra, is
`x ↦ ξ(n_x v)`, up to an identification of Cartan subalgebras. Here `v` is the basis vector of `Z`,
`ξ` is the coefficient of the highest weight vector, and `n_x` is the element of the upper
unipotent group with `n_x x n_x⁻¹ = x + e`, where `e` is the principal nilpotent. The theorem is
about this function.

1. For `x` with distinct entries the explicit matrix `nMat r x` has determinant `1`, is upper
   unipotent, and satisfies `n x = (x + e) n`, with `x` read as a diagonal matrix.
2. Let `ρ` be any representation of `SL_{r+1}(ℂ)` on a complex vector space `V`, let `ξ` be a linear
   functional with `ξ(ρ(y) v) = ξ(v)` for all lower unipotent `y`, and let `v` be fixed by all diagonal
   matrices (weight zero). Then for every permutation `σ`, every `w` in `SL_{r+1}(ℂ)` representing
   `σ`, and every `x` with distinct entries, `ξ(ρ(n_{x ∘ σ}) v) = ξ(ρ(n_x) ρ(w) v)`.

Clause 2 is the `W`-equivariance of `v ↦ (x ↦ ξ(n_x v))`. It applies to every `V(λ)` with the
functional `ξ` above, with no bound on `λ`; the theorem uses no irreducibility or finite dimension.

Not covered: the affine Grassmannian, the cycles `Z`, the basis they give, and the identity between
equivariant multiplicities and the function `x ↦ ξ(n_x v)`. That identity is the deep step, it is
cited and not proved or assumed here. Groups of other types are not treated.

## How it is settled

The idea is that of Baumann, Kamnitzer and Knutson: `n_{x ∘ σ} = y n_x w t` with `y` lower unipotent
and `t` diagonal, and then `ξ` absorbs `y` and `v` absorbs `t`. They prove the factorization by
induction on the length of the Weyl group element. Here it is proved for matrices in one step: `t` is
chosen so that `n_{x ∘ σ}` and `n_x w t` have the same first row, and a recursion on rows shows that
the quotient `y`, which carries `x + e` to `x ∘ σ + e`, is lower unipotent.

## Earlier work

- The result is known, see above. Only the Lean proof and the matrix form of the factorization are ours.
- The parent `statements/arxiv-1811.04524.lean` states an averaging identity for invariant functionals
  (Proposition 5.22 of the paper) for three unrelated subgroups, with no equivariant multiplicity and
  no Weyl group action on a zero weight space. It was flagged in issue 197118 (CydeWeys; confirmed by
  mradon1337 and jswiergo).
-/

open Matrix

namespace OMA.S_arxiv_1811_04524_c2

/-- The principal nilpotent matrix `e`, with entries `1` just above the diagonal. -/
def principalE (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun i j => if i.1 + 1 = j.1 then 1 else 0

/-- The unipotent matrix `n_x`, with entry `∏ 1 / (x j - x k)` over `i ≤ k < j` at each place
`i ≤ j` and entry `0` below the diagonal. -/
noncomputable def nMat (r : ℕ) (x : Fin (r + 1) → ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun i j =>
    if i ≤ j then ∏ k ∈ Finset.univ.filter (fun k => i ≤ k ∧ k < j), (x j - x k)⁻¹ else 0

/-- Lower triangular with all diagonal entries equal to `1`. -/
def IsLowerUnipotent {r : ℕ} (y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Prop :=
  (∀ i j, i < j → y i j = 0) ∧ ∀ i, y i i = 1

/-- Upper triangular with all diagonal entries equal to `1`. -/
def IsUpperUnipotent {r : ℕ} (y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Prop :=
  (∀ i j, j < i → y i j = 0) ∧ ∀ i, y i i = 1

/-- `w` represents the permutation `σ`: its only nonzero entries are at the places `(σ j, j)`. -/
def Represents {r : ℕ} (w : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (σ : Equiv.Perm (Fin (r + 1))) : Prop :=
  ∀ i j, i ≠ σ j → w i j = 0

theorem main :
    (∀ (r : ℕ) (x : Fin (r + 1) → ℂ), Function.Injective x →
      (nMat r x).det = 1 ∧ IsUpperUnipotent (nMat r x) ∧
        nMat r x * diagonal x = (diagonal x + principalE r) * nMat r x) ∧
    ∀ (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ) V) (ξ : V →ₗ[ℂ] ℂ),
      (∀ y : Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ, IsLowerUnipotent y.1 →
        ∀ v : V, ξ (ρ y v) = ξ v) →
      ∀ v : V, (∀ (t : Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ) (a : Fin (r + 1) → ℂ),
        t.1 = diagonal a → ρ t v = v) →
      ∀ (σ : Equiv.Perm (Fin (r + 1))) (w : Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ),
        Represents w.1 σ →
      ∀ (x : Fin (r + 1) → ℂ), Function.Injective x →
      ∀ n n' : Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ,
        n.1 = nMat r x → n'.1 = nMat r (x ∘ σ) →
        ξ (ρ n' v) = ξ (ρ n (ρ w v)) := by
  sorry

end OMA.S_arxiv_1811_04524_c2
