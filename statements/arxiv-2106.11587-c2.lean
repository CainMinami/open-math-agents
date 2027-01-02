-- corrects: arxiv-2106.11587
import Mathlib

/-!
Product Expansions of q-Character Polynomials, https://arxiv.org/abs/2106.11587
(Adithya Balachandran, Nir Gadish, Andrew Huang, Siwen Sun).

Question (introduction, and Conjecture 5.4): "Products of statistics X_{J_a} associated to single Jordan blocks generate
the entire ring of q-character polynomials over the field of rational functions Q(q). More precisely, for every
partition λ = (λ_1 ≥ ... ≥ λ_k) let J_λ be the unipotent Jordan matrix with block sizes specified by λ. Then there
exists a polynomial P(t_1, ..., t_{λ_1}) of degree k with coefficients in Q(q) such that
X_{J_λ} = P(X_{J_1}, X_{J_2}, ..., X_{J_{λ_1}})."

Full answer to the precise form just quoted: `main` proves it for every partition λ. The coefficients are uniform in q:
P / D with P a polynomial of total degree exactly k in the variables t_1, ..., t_{λ_1} over Q[q] and D in Q[q] with
D(q) ≠ 0 for the order q of every finite field, and the identity D(q) X_{J_λ}(C) = P(q; X_{J_1}(C), X_{J_2}(C), ...)
holds for every finite field F with q elements and every square matrix C over F of any size (in particular on all GL_n(F)).
The paper proves the case k ≤ 2. The claim concerns unipotent Jordan types, as in the paper's precise form; statistics
X_A for A with other eigenvalues are not treated. We did not check whether a proof has appeared since.

Modelling: X_A(C) is the number of C-invariant subspaces W on which C acts by a matrix similar to A. J_λ is indexed by
pairs (block i, position j < λ_i); the single block J_a is the partition with one part.
Idea: the number of injective intertwiners from J_λ to C is the product over i of |ker (C-1)^(λ_i)| - q^(i-1) |ker (C-1)^(λ_i - 1)|,
and the kernel sizes are linear in the X_{J_a}(C).
The parent only stated the triangular recursion for product expansion coefficients, not the generation conjecture.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2106_11587_c2

/-- The unipotent Jordan matrix with `k` blocks of sizes `l 0, ..., l (k-1)`. -/
def jordan (F : Type) [Field F] {k : ℕ} (l : Fin k → ℕ) :
    Matrix (Σ i, Fin (l i)) (Σ i, Fin (l i)) F :=
  fun x y => if x = y ∨ (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) then 1 else 0

/-- The statistic `X_A(C)`: the number of subspaces `W` on which `C` acts with conjugacy class of `A`. -/
noncomputable def stat {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m m F) (C : Matrix n n F) : ℕ :=
  Nat.card {W : Submodule F (n → F) //
    ∃ e : (m → F) ≃ₗ[F] W, ∀ x, (e (A.mulVec x) : n → F) = C.mulVec (e x)}

/-- The statistic of the single unipotent Jordan block of size `a`. -/
noncomputable def blockStat {F : Type} [Field F] {n : Type} [Fintype n] (C : Matrix n n F) (a : ℕ) : ℕ :=
  stat (jordan F (fun _ : Fin 1 => a)) C

theorem main : ∀ (k : ℕ) (l : Fin k → ℕ), Antitone l → (∀ i, 0 < l i) →
    ∃ (P : MvPolynomial ℕ (Polynomial ℚ)) (D : Polynomial ℚ),
      P.totalDegree = k ∧ (∀ a ∈ P.vars, 1 ≤ a ∧ ∃ i, a ≤ l i) ∧
      ∀ (F : Type) [Field F] [Finite F],
        D.eval (Nat.card F : ℚ) ≠ 0 ∧
        ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) F),
          D.eval (Nat.card F : ℚ) * stat (jordan F l) C =
            MvPolynomial.eval₂ (Polynomial.evalRingHom (Nat.card F : ℚ))
              (fun a => (blockStat C a : ℚ)) P := by sorry

end OMA.S_arxiv_2106_11587_c2
