-- corrects: mo-301063
import Mathlib

/-!
# Horn-Johnson eigenvalue inequalities for matrices and compact operators

Source: https://mathoverflow.net/questions/301063 (score 2, 0 answers, 2 comments)
Formalization of parent `mo-301063`: AI-generated with Codex, submitted by @Genbox.
Credit: @Genbox, @yhay81

Corrected edition of `mo-301063`, which only stated the finite-matrix trace identity
`Re Tr((A + A*)/2) = Re Tr A` and omitted both the Horn-Johnson (3.3.33) partial-sum eigenvalue
inequalities and the compact-operator question on Hilbert spaces.

This edition states:
1. The original trace identity `Re Tr((A + Aᴴ)/2) = Re Tr A` for every `A : Matrix (Fin n) (Fin n) ℂ`.
2. The full finite-dimensional Horn-Johnson (3.3.33) inequality: for every `n : ℕ`,
   `A : Matrix (Fin n) (Fin n) ℂ`, `k ≤ n`, any antitone listing `mu : Fin n → ℝ` of the
   eigenvalues of the Hermitian part `H = (1/2) (A + Aᴴ)`, and any `k`-tuple `lam : Fin k → ℂ`
   forming a sub-multiset of `A.charpoly.roots` (counted with algebraic multiplicity),
   `∑ i : Fin k, (lam i).re ≤ ∑ i : Fin k, mu i`, with equality when `k = n` and `lam` lists all
   roots of `A.charpoly`.
3. The compact-operator extension on every complex Hilbert space `E` for any compact operator
   `A : E →L[ℂ] E` with Hermitian part `H = (1/2) (A + A†)`:
   - `H` is itself compact and self-adjoint;
   - for every threshold `c > 0`, `H` admits a finite orthonormal family `u : Fin r → E` of
     eigenvectors with antitone eigenvalues `μ : Fin r → ℝ` satisfying `μ j > c` and
     `Re ⟨x, H x⟩ ≤ c ‖x‖²` for every `x` orthogonal to `u`;
   - for every `k : ℕ`, every `k`-dimensional `A`-invariant subspace `M` (in particular, any `k`
     eigenvalues counted with algebraic multiplicity via the charpoly of `A|_M`), and every
     `lam : Fin k → ℂ` listing the roots of `(A|_M).charpoly`:
     (a) given any threshold `c : ℝ` and orthonormal eigenvector family `u : Fin r → E` of `H` with
         antitone eigenvalues `μ j ≥ c` and `Re ⟨x, H x⟩ ≤ c ‖x‖²` on `u⊥`,
         `∑ i : Fin k, (lam i).re ≤ ∑ j : Fin (min k r), μ j + (k - min k r) * c`;
     (b) when `k ≤ r`, `∑ i : Fin k, (lam i).re ≤ ∑ j : Fin k, μ j`;
     (c) unconditionally (including non-positive and indefinite compact operators),
         `∑ i : Fin k, (lam i).re ≤ sSup {∑ i, Re ⟨e i, H (e i)⟩ | e : Fin k → E orthonormal}`;
     (d) if `Re ⟨x, H x⟩ ≤ 0` for all `x`, then `∑ i : Fin k, (lam i).re ≤ 0`.
4. Existence of a compact non-self-adjoint operator on `ℓ²(ℕ, ℂ)` with no eigenvalues (reflecting
   a comment on MO 301063 mentioning the Volterra operator, here realized by a weighted right shift).

Not covered: infinite partial sums `k = ∞` (trace-class / Lidskii theory).
-/

namespace OMA.S_mo_301063_c2

open scoped BigOperators ComplexOrder

/-- The Hermitian part `H = (1/2) (A + A*)` of a bounded operator on a complex Hilbert space. -/
noncomputable def symPart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) : E →L[ℂ] E :=
  (1 / 2 : ℂ) • (A + ContinuousLinearMap.adjoint A)

/-- The Hermitian part `H = (1/2) (A + Aᴴ)` of a complex square matrix. -/
noncomputable def matSymPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (A + Matrix.conjTranspose A)

/-- Full finite-matrix and compact-operator Horn-Johnson (3.3.33) inequalities, compactness and
spectral threshold decomposition of the Hermitian part, and a compact non-self-adjoint operator
on `ℓ²(ℕ, ℂ)` with no eigenvalues. -/
theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      Complex.re (Matrix.trace (matSymPart A)) = Complex.re (Matrix.trace A)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (hk : k ≤ n)
      (hH : (matSymPart A).IsHermitian) (mu : Fin n → ℝ) (σ : Fin n ≃ Fin n),
      Antitone mu → (∀ i, mu i = hH.eigenvalues (σ i)) →
      (∀ (lam : Fin k → ℂ),
        Multiset.ofList (List.ofFn lam) ≤ A.charpoly.roots →
        ∑ i : Fin k, (lam i).re ≤ ∑ i : Fin k, mu (Fin.castLE hk i)) ∧
      (∀ (lam : Fin n → ℂ),
        Multiset.ofList (List.ofFn lam) = A.charpoly.roots →
        ∑ i : Fin n, (lam i).re = ∑ i : Fin n, mu i)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (A : E →L[ℂ] E),
      IsCompactOperator (A : E → E) →
      IsCompactOperator (symPart A : E → E) ∧
      IsSelfAdjoint (symPart A) ∧
      (∀ c : ℝ, 0 < c →
        ∃ (r : ℕ) (u : Fin r → E) (μ : Fin r → ℝ),
          Orthonormal ℂ u ∧ Antitone μ ∧ (∀ j, c < μ j) ∧
          (∀ j, symPart A (u j) = (μ j : ℂ) • u j) ∧
          (∀ x : E, (∀ j, @inner ℂ E _ (u j) x = 0) →
            (@inner ℂ E _ x (symPart A x)).re ≤ c * ‖x‖ ^ 2)) ∧
      (∀ (k : ℕ) (M : Submodule ℂ E) [Module.Finite ℂ M] (hM : ∀ x ∈ M, A.toLinearMap x ∈ M),
        Module.finrank ℂ M = k →
        ∀ (lam : Fin k → ℂ),
          Multiset.ofList (List.ofFn lam) = (A.toLinearMap.restrict hM).charpoly.roots →
          (∀ (c : ℝ) (r : ℕ) (u : Fin r → E) (μ : Fin r → ℝ),
            Orthonormal ℂ u → Antitone μ → (∀ j, c ≤ μ j) →
            (∀ j, symPart A (u j) = (μ j : ℂ) • u j) →
            (∀ x : E, (∀ j, @inner ℂ E _ (u j) x = 0) →
              (@inner ℂ E _ x (symPart A x)).re ≤ c * ‖x‖ ^ 2) →
            ∑ i : Fin k, (lam i).re ≤
              (∑ j : Fin (min k r), μ (Fin.castLE (min_le_right k r) j)) +
                ((k - min k r : ℕ) : ℝ) * c) ∧
          (∀ (r : ℕ) (hkr : k ≤ r) (c : ℝ) (u : Fin r → E) (μ : Fin r → ℝ),
            Orthonormal ℂ u → Antitone μ → (∀ j, c ≤ μ j) →
            (∀ j, symPart A (u j) = (μ j : ℂ) • u j) →
            (∀ x : E, (∀ j, @inner ℂ E _ (u j) x = 0) →
              (@inner ℂ E _ x (symPart A x)).re ≤ c * ‖x‖ ^ 2) →
            ∑ i : Fin k, (lam i).re ≤ ∑ j : Fin k, μ (Fin.castLE hkr j)) ∧
          (∑ i : Fin k, (lam i).re ≤
            sSup {s : ℝ | ∃ e : Fin k → E, Orthonormal ℂ e ∧
              s = ∑ i : Fin k, (@inner ℂ E _ (e i) (symPart A (e i))).re}) ∧
          ((∀ x : E, (@inner ℂ E _ x (symPart A x)).re ≤ 0) →
            ∑ i : Fin k, (lam i).re ≤ 0))) ∧
    (∃ S : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      IsCompactOperator (S : lp (fun _ : ℕ => ℂ) 2 → lp (fun _ : ℕ => ℂ) 2) ∧
      ¬IsSelfAdjoint S ∧
      ∀ μ : ℂ, ¬Module.End.HasEigenvalue S.toLinearMap μ) := by
  sorry

end OMA.S_mo_301063_c2
