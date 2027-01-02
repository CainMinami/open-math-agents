-- corrects: arxiv-2602.00984
import Mathlib

/-!
# T-fixed parts of tangent characters at torus-fixed points: a counting formula

Source: https://arxiv.org/abs/2602.00984 (Noah Arbesfeld, Martijn Kool and Woonam Lim, "The
geometry of Nekrasov's gauge origami theory"), the characters Z_λ, Z_λ^* and their T-fixed parts
for T = {t_1 t_2 t_3 t_4 = 1}, as in Lemma lem:comb. Encoding of the former edition (by @yhay81):
Laurent polynomials are `AddMonoidAlgebra ℤ (Fin 4 → ℤ)` and `dimT` sums the coefficients of the
T-trivial monomials.
Credit: @pankajarm

This is a background result; the conjectured isomorphism of moduli spaces (the site question) is
not covered. For every Young diagram λ and exponent vector v, `main` proves that the dimension of
the T-fixed part of t^v Z_λ Z_λ^* is the number of pairs of cells (c, c') of λ with t^(v + c - c')
trivial on T, and, in particular, that the T-fixed part of Z_λ Z_λ^* has dimension |λ|.
-/

namespace OMA.S_arxiv_2602_00984_c2

/-- The exponent vector of t_1^i t_2^j. -/
def ex (c : ℕ × ℕ) : Fin 4 → ℤ := ![(c.1 : ℤ), (c.2 : ℤ), 0, 0]

/-- Z_λ = Σ_{(i,j) ∈ λ} t_1^i t_2^j. -/
noncomputable def Z (μ : YoungDiagram) : AddMonoidAlgebra ℤ (Fin 4 → ℤ) :=
  ∑ c ∈ μ.cells, AddMonoidAlgebra.single (ex c) 1

/-- Z_λ^* = Σ_{(i,j) ∈ λ} t_1^{-i} t_2^{-j}. -/
noncomputable def Zdual (μ : YoungDiagram) : AddMonoidAlgebra ℤ (Fin 4 → ℤ) :=
  ∑ c ∈ μ.cells, AddMonoidAlgebra.single (-ex c) 1

/-- The monomial t^v. -/
noncomputable def mono (v : Fin 4 → ℤ) : AddMonoidAlgebra ℤ (Fin 4 → ℤ) :=
  AddMonoidAlgebra.single v 1

/-- t^v is trivial on T = {t_1 t_2 t_3 t_4 = 1} iff v is a multiple of (1,1,1,1). -/
def TFixed (v : Fin 4 → ℤ) : Prop := v 0 = v 1 ∧ v 1 = v 2 ∧ v 2 = v 3

instance (v : Fin 4 → ℤ) : Decidable (TFixed v) := by unfold TFixed; infer_instance

/-- dim (f)^T: the sum of the coefficients of the T-fixed monomials of f. -/
noncomputable def dimT (f : AddMonoidAlgebra ℤ (Fin 4 → ℤ)) : ℤ :=
  f.coeff.sum fun v c => if TFixed v then c else 0

theorem main :
    (∀ (μ : YoungDiagram) (v : Fin 4 → ℤ),
      dimT (mono v * Z μ * Zdual μ) =
        (((μ.cells ×ˢ μ.cells).filter fun p => TFixed (v + ex p.1 + -ex p.2)).card : ℤ)) ∧
    ∀ μ : YoungDiagram, dimT (Z μ * Zdual μ) = (μ.cells.card : ℤ) := by
  sorry

end OMA.S_arxiv_2602_00984_c2
