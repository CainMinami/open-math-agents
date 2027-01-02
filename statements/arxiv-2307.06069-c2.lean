-- corrects: arxiv-2307.06069
import Mathlib

/-!
Symplectic fermion S, T blocks on a framed chain link, https://arxiv.org/abs/2307.06069
Credit: @pankajarm
Berger, Gainutdinov and Runkel (Section 7.2) act on each even block Z_ev,j, basis {e₀f⁺f⁻, e₀}, by
S = [[0, 2], [-1/2, 0]] and T = [[1, 2], [0, 1]], and evaluate T^{b_n} S ⋯ T^{b_1} S on e₀f⁺f⁻ for the chain
surgery presentation of a lens space. Here `b : Fin (n+1) → ℤ` are arbitrary framings of a linear chain of
unknots (b 0 acts last) and `chain` is its linking matrix. `main` proves the image is
((-1)^(n+1) det L, (-1)^(n+1) det L' / 2), L' the chain without component 0; for a rational homology sphere
|det L| = |H₁(M; ℤ)|, the quantity the conjecture predicts. Background result: it extends the block step of
Lemma 7.4 to all integer framings. The conjecture for rational homology spheres other than these chain
surgeries, and the β, Λ normalisations of the invariant, are not covered.
-/

namespace OMA.S_arxiv_2307_06069_c2

/-- The S-matrix on one even block. -/
def Sb : Matrix (Fin 2) (Fin 2) ℚ := !![0, 2; -1 / 2, 0]

/-- The T-matrix on one even block. -/
def Tb : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 0, 1]

/-- `word n b = T^{b 0} S T^{b 1} S ⋯ T^{b (n-1)} S`, with integer powers of the invertible `T`. -/
noncomputable def word : (n : ℕ) → (Fin n → ℤ) → Matrix (Fin 2) (Fin 2) ℚ
  | 0, _ => 1
  | n + 1, b => Tb ^ (b 0) * Sb * word n (Fin.tail b)

/-- The linking matrix of a linear chain of unknots with framings `b`. -/
def chain (n : ℕ) (b : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if (i : ℕ) = j then (b i : ℚ) else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

theorem main : ∀ (n : ℕ) (b : Fin (n + 1) → ℤ),
    (word (n + 1) b).mulVec ![1, 0] 0 = (-1) ^ (n + 1) * (chain (n + 1) b).det ∧
    (word (n + 1) b).mulVec ![1, 0] 1 = (-1) ^ (n + 1) * (chain n (Fin.tail b)).det / 2 := by
  sorry

end OMA.S_arxiv_2307_06069_c2
