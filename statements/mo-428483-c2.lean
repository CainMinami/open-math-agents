-- corrects: mo-428483
import Mathlib

/-!
On the derived categories of coherent sheaves on a quadric, https://mathoverflow.net/questions/428483
Credit: @pankajarm
This is a partial answer: it proves the "direct computation" in the answer posted by user anon on behalf of M. Kapranov,
namely that `A` and `B` are quadratic algebras whose relation spaces are orthogonal to each other.
`A` is the graded Clifford algebra on the standard basis `e_i` of `ℂ^(n+2)` with the extra central generator `h`;
`B = ℂ[x_i]/(∑ x_i²)`. A matrix `M` stands for the tensor `∑ M i j • (i ⊗ j)`, and `RA`, `RB` are the tensors that vanish in
`A`, `B`. Parts 1, 2: explicit descriptions of `RA` and `RB`. Part 3: each is the annihilator of the other.
Parts 4, 5: `A` and `B` are presented by the `e_i` (resp. `x_i`) with only these degree 2 relations.
Part 6: `θ = ∑ e_i ⊗ x_i` has `θ² = 0`, the identity behind `d² = 0` in the generalised Koszul complex.
Koszulness, the Ext algebras and the exactness of the complex are not treated.
-/

namespace OMA.S_mo_428483_c2

open MvPolynomial TensorProduct

/-- Defining relations of `A`; `some i` is the generator `e_i` and `none` is the generator `h`. -/
inductive Rel (n : ℕ) : FreeAlgebra ℂ (Option (Fin (n + 2))) → FreeAlgebra ℂ (Option (Fin (n + 2))) → Prop
  | anti (i j : Fin (n + 2)) : Rel n
      (FreeAlgebra.ι ℂ (some i) * FreeAlgebra.ι ℂ (some j) + FreeAlgebra.ι ℂ (some j) * FreeAlgebra.ι ℂ (some i))
      (if i = j then (2 : ℂ) • FreeAlgebra.ι ℂ none else 0)
  | comm (i : Fin (n + 2)) : Rel n
      (FreeAlgebra.ι ℂ (some i) * FreeAlgebra.ι ℂ none) (FreeAlgebra.ι ℂ none * FreeAlgebra.ι ℂ (some i))

/-- The graded Clifford algebra. -/
abbrev A (n : ℕ) : Type := RingQuot (Rel n)

/-- The degree 1 generators of `A`. -/
noncomputable def e (n : ℕ) (i : Fin (n + 2)) : A n := RingQuot.mkAlgHom ℂ (Rel n) (FreeAlgebra.ι ℂ (some i))

/-- The homogeneous coordinate ring of the quadric `∑ x_i² = 0`. -/
abbrev B (n : ℕ) : Type :=
  MvPolynomial (Fin (n + 2)) ℂ ⧸ Ideal.span {(∑ i, X i ^ 2 : MvPolynomial (Fin (n + 2)) ℂ)}

/-- The degree 1 generators of `B`. -/
noncomputable def x (n : ℕ) (i : Fin (n + 2)) : B n := Ideal.Quotient.mk _ (X i)

/-- The value of the tensor `M` at a family of elements of an algebra. -/
noncomputable def ev {n : ℕ} {S : Type} [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) : S := ∑ i, ∑ j, M i j • (f i * f j)

/-- Quadratic relations of `A`. -/
def RA (n : ℕ) : Set (Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) := {M | ev (e n) M = 0}

/-- Quadratic relations of `B`. -/
def RB (n : ℕ) : Set (Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) := {N | ev (x n) N = 0}

/-- The pairing of `V ⊗ V` with `V* ⊗ V*`. -/
noncomputable def pair {n : ℕ} (M N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) : ℂ := ∑ i, ∑ j, M i j * N i j

theorem main : ∀ n : ℕ,
    (∀ M, M ∈ RA n ↔ M.transpose = M ∧ M.trace = 0) ∧
    (∀ N, N ∈ RB n ↔ ∃ c : ℂ, N + N.transpose = c • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) ∧
    ((∀ M, M ∈ RA n ↔ ∀ N ∈ RB n, pair M N = 0) ∧ (∀ N, N ∈ RB n ↔ ∀ M ∈ RA n, pair M N = 0)) ∧
    (∀ (S : Type) [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S), (∀ M ∈ RA n, ev f M = 0) →
      ∃! φ : A n →ₐ[ℂ] S, ∀ i, φ (e n i) = f i) ∧
    (∀ (S : Type) [Ring S] [Algebra ℂ S] (f : Fin (n + 2) → S), (∀ N ∈ RB n, ev f N = 0) →
      ∃! φ : B n →ₐ[ℂ] S, ∀ i, φ (x n i) = f i) ∧
    (∑ i, e n i ⊗ₜ[ℂ] x n i : A n ⊗[ℂ] B n) ^ 2 = 0 := by sorry

end OMA.S_mo_428483_c2
