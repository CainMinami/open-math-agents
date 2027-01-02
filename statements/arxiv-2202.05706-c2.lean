-- corrects: arxiv-2202.05706
import Mathlib

/-!
Tiered trees and Theta operators, https://arxiv.org/abs/2202.05706
Credit: @Harry-Jing

The source (D'Adderio, Iraci, Le Borgne, Romero, Vanden Wyngaerd, Tiered trees and Theta operators) asks for the
Theta Conjecture (Conjecture 6.1): for every composition `α`, the symmetric function `Θ_{e_λ(α)} e_1` at `t = 1` is
the generating function `∑ q^inv(T) x^T` of the rooted `α`-tiered trees.

This edition is a partial answer. It states the case `α = (1, 1, ..., 1)` (`n` ones, every `n`), which the authors
themselves single out and prove as the main result of the paper (Theorem 4.5,
`Θ_{e_{1^n}} e_1 |_{t=1} = ∑_{T ∈ RTT(1^n)} q^inv(T) x^T`, on rooted fully tiered trees). NOT covered: the
conjecture for the other compositions `α` (open in the source), its symmetric variant, the refinement by the label of
the root, and the problem of finding a `t`-statistic.

The earlier statement only identified the compatibility graph of a tiered tree with an inversion graph and rewrote one
counting statistic as another; it had no Theta operator and no symmetric function in it. Here the Theta operators,
the Macdonald polynomials behind them and the tree enumerator are all present, as in the source.

Conventions.
* Symmetric functions over `R` are polynomials in the power sums: the variable `X k` of `Sym R` is `p_(k+1)`.
  An identity of symmetric functions in infinitely many variables is stated in `N` variables for every `N`.
* The modified Macdonald polynomials `H_μ` enter as a basis of the symmetric functions over `ℚ(q,t)` indexed by
  Young diagrams, pinned down by the characterisation of Garsia and Haiman: `H_μ` is homogeneous of degree `|μ|`, is
  an eigenvector of the operators `D_0` and `D_0^*` for the eigenvalues `1 - M B_μ(q,t)` and
  `1 - M' B_μ(1/q,1/t)`, where `M = (1-q)(1-t)` and `M' = (1-1/q)(1-1/t)`, and has coefficient `1` on the one-row
  Schur function. The eigenvalues of `D_0` are pairwise different, so there is at most one
  such family; that it exists and is a basis is classical, and is not proved again here.
  A cell `(i, j)` of a diagram lies in row `i` and column `j`, both counted from `0`, and carries `q^j t^i`.
* `Θ_f F = Π (f[X/M] · Π⁻¹ F)`, and `0` or `f F` in the degenerate degrees, exactly as in the source.
* The value at `t = 1` is taken on the (unique) representative `G` with coefficients in `ℚ[q,t]`, whose existence is
  part of the statement.
* A fully tiered tree has one vertex on each level, so its vertices are the levels `0, ..., n`, the root being `0`.
  A rooted tree is given by its parent map (which fixes the root). Labels run over `Fin N`, in place of `1, ..., N`.
  Condition (3) of the source's definition of a tiered tree (equal labels on siblings of equal level) is void here.
-/

namespace OMA.S_arxiv_2202_05706_c2

open MvPolynomial

/-- The polynomial ring `ℚ[q,t]`; the variable `0` is `q` and the variable `1` is `t`. -/
abbrev Coef : Type := MvPolynomial (Fin 2) ℚ

/-- The field `ℚ(q,t)`. -/
abbrev K : Type := FractionRing Coef

/-- The parameter `q`. -/
noncomputable def q : K := algebraMap Coef K (X 0)

/-- The parameter `t`. -/
noncomputable def t : K := algebraMap Coef K (X 1)

/-- The ring of symmetric functions over `R`, as the polynomial ring in the power sums: `X k` is `p_(k+1)`. -/
abbrev Sym (R : Type) [CommRing R] : Type := MvPolynomial ℕ R

/-- The elementary symmetric functions, by Newton's identities
`(n+1) e_(n+1) = ∑_(k ≤ n) (-1)^k p_(k+1) e_(n-k)`. -/
noncomputable def elem (R : Type) [CommRing R] [Algebra ℚ R] : ℕ → Sym R
  | 0 => 1
  | n + 1 => C (algebraMap ℚ R (1 / ((n : ℚ) + 1))) *
      ∑ k : Fin (n + 1), (-1) ^ (k : ℕ) * X (k : ℕ) * elem R (n - (k : ℕ))

/-- The complete homogeneous symmetric functions, by Newton's identities
`(n+1) h_(n+1) = ∑_(k ≤ n) p_(k+1) h_(n-k)`. -/
noncomputable def homog (R : Type) [CommRing R] [Algebra ℚ R] : ℕ → Sym R
  | 0 => 1
  | n + 1 => C (algebraMap ℚ R (1 / ((n : ℚ) + 1))) *
      ∑ k : Fin (n + 1), X (k : ℕ) * homog R (n - (k : ℕ))

/-- The plethystic shift `F ↦ F[X + A/z]`, where `a k` is `p_(k+1)[A]`; the polynomial variable is `1/z`. -/
noncomputable def shift (a : ℕ → K) : Sym K →ₐ[K] Polynomial (Sym K) :=
  aeval fun k => Polynomial.C (X k) + Polynomial.C (C (a k)) * Polynomial.X ^ (k + 1)

/-- The operator `D_0`: the coefficient of `z^0` in `F[X + M/z] ∑_i (-z)^i e_i`, with `M = (1-q)(1-t)`. -/
noncomputable def D0 (F : Sym K) : Sym K :=
  (shift (fun k => (1 - q ^ (k + 1)) * (1 - t ^ (k + 1))) F).sum fun i c => c * ((-1) ^ i * elem K i)

/-- The operator `D_0^*`: the coefficient of `z^0` in `F[X - M'/z] ∑_i z^i h_i`, with `M' = (1-1/q)(1-1/t)`. -/
noncomputable def D0star (F : Sym K) : Sym K :=
  (shift (fun k => -((1 - q⁻¹ ^ (k + 1)) * (1 - t⁻¹ ^ (k + 1)))) F).sum fun i c => c * homog K i

/-- `B_μ(a,b) = ∑ a^(coarm) b^(coleg)` over the cells of `μ`. -/
noncomputable def B (a b : K) (μ : YoungDiagram) : K := ∑ c ∈ μ.cells, a ^ c.2 * b ^ c.1

/-- `Π_μ = ∏ (1 - q^(coarm) t^(coleg))` over the cells of `μ` other than the corner. -/
noncomputable def PiCoef (μ : YoungDiagram) : K := ∏ c ∈ μ.cells.erase (0, 0), (1 - q ^ c.2 * t ^ c.1)

/-- `H` is the family of modified Macdonald polynomials (the characterisation of Garsia and Haiman). -/
def IsMacdonald (H : YoungDiagram → Sym K) : Prop :=
  ∀ μ : YoungDiagram,
    IsWeightedHomogeneous (fun k : ℕ => k + 1) (H μ) μ.card ∧
    D0 (H μ) = C (1 - (1 - q) * (1 - t) * B q t μ) * H μ ∧
    D0star (H μ) = C (1 - (1 - q⁻¹) * (1 - t⁻¹) * B q⁻¹ t⁻¹ μ) * H μ ∧
    eval (fun _ => (1 : K)) (H μ) = 1

/-- The linear operator with eigenvectors `H_μ` and eigenvalues `c_μ`. -/
noncomputable def diag (H : Module.Basis YoungDiagram K (Sym K)) (c : YoungDiagram → K) : Sym K →ₗ[K] Sym K :=
  H.constr K fun μ => c μ • H μ

/-- The plethysm `f ↦ f[X/M]`, with `M = (1-q)(1-t)`. -/
noncomputable def plethM : Sym K →ₐ[K] Sym K :=
  aeval fun k => C (1 / ((1 - q ^ (k + 1)) * (1 - t ^ (k + 1)))) * X k

/-- The Theta operator `Θ_f F`. On homogeneous arguments it is `Π (f[X/M] · Π⁻¹ F)` when `F` has positive degree;
when `F` is a constant it is `0` for `f` of positive degree and `f F` for `f` constant. -/
noncomputable def Theta (H : Module.Basis YoungDiagram K (Sym K)) (f F : Sym K) : Sym K :=
  diag H PiCoef (plethM f * diag H (fun μ => (PiCoef μ)⁻¹) (F - C (constantCoeff F))) +
    C (constantCoeff f * constantCoeff F)

/-- Two vertices (= levels) are compatible when level and label increase in the same direction. -/
def Compatible {n N : ℕ} (w : Fin (n + 1) → Fin N) (i j : Fin (n + 1)) : Prop :=
  (i < j ∧ w i < w j) ∨ (j < i ∧ w j < w i)

/-- The parent map `p` and the labelling `w` form a rooted fully tiered tree: every vertex reaches the root `0`, and
each vertex other than the root is compatible with its parent. -/
def IsTieredTree {n N : ℕ} (w : Fin (n + 1) → Fin N) (p : Fin (n + 1) → Fin (n + 1)) : Prop :=
  p 0 = 0 ∧ (∀ v, ∃ k : ℕ, p^[k] v = 0) ∧ ∀ v, v ≠ 0 → Compatible w v (p v)

/-- The statistic `inv`: pairs `(i, j)` of vertices other than the root such that `j` is a descendant of `i`, `j` is
compatible with the parent of `i`, and `w j < w i`, or `w j = w i` and `j` has the larger level. -/
noncomputable def inv {n N : ℕ} (w : Fin (n + 1) → Fin N) (p : Fin (n + 1) → Fin (n + 1)) : ℕ :=
  Nat.card {ij : Fin (n + 1) × Fin (n + 1) // ij.1 ≠ 0 ∧ ij.2 ≠ 0 ∧ (∃ k > 0, p^[k] ij.2 = ij.1) ∧
    Compatible w ij.2 (p ij.1) ∧ (w ij.2 < w ij.1 ∨ (w ij.2 = w ij.1 ∧ ij.1 < ij.2))}

open Classical in
/-- `∑ q^inv(T) x^T` over the rooted fully tiered trees with `n + 1` vertices and labels in `Fin N`. -/
noncomputable def treeSum (n N : ℕ) : MvPolynomial (Fin N) (Polynomial ℚ) :=
  ∑ w : Fin (n + 1) → Fin N, ∑ p : Fin (n + 1) → Fin (n + 1) with IsTieredTree w p,
    C (Polynomial.X ^ inv w p) * ∏ v, X (w v)

/-- The specialisation `t = 1`, from `ℚ[q,t]` to `ℚ[q]`. -/
noncomputable def atOne : Coef →+* Polynomial ℚ := (aeval ![Polynomial.X, 1] : Coef →ₐ[ℚ] Polynomial ℚ).toRingHom

/-- A symmetric function written in `N` variables: `p_(k+1)` becomes `∑_i x_i^(k+1)`. -/
noncomputable def inVars (N : ℕ) : Sym (Polynomial ℚ) →ₐ[Polynomial ℚ] MvPolynomial (Fin N) (Polynomial ℚ) :=
  aeval fun k => ∑ i, X i ^ (k + 1)

/-- The Theta Conjecture for `α = (1, ..., 1)`: `Θ_{e_{1^n}} e_1` has coefficients in `ℚ[q,t]`, and at `t = 1` it is
the generating function of rooted fully tiered trees by `inv`. -/
theorem main : ∀ H : Module.Basis YoungDiagram K (Sym K), IsMacdonald H → ∀ n : ℕ,
    ∃ G : Sym Coef, map (algebraMap Coef K) G = Theta H (elem K 1 ^ n) (elem K 1) ∧
      ∀ N : ℕ, inVars N (map atOne G) = treeSum n N := by sorry

end OMA.S_arxiv_2202_05706_c2
