-- corrects: arxiv-2611.09301
import Mathlib

/-!
# Dirichlet determinants, transfer matrices, frozen roots, symmetries, and a non-convergent locally Toeplitz symbol

Source: Boris Shapiro, *The enigma of locally Toeplitz matrices. I. Discrete Schrödinger
operators with complex potential*, https://arxiv.org/abs/2611.09301 (`Constant1D-revised.tex`).

Parent issue: `statements/arxiv-2611.09301.lean` (PR `#203938`; flagged `2026-12-13` in
`open_review.json`; no `Credit:` header in parent statement) states only the three-term
recurrence (4.1) for leading Dirichlet determinants of `energyBlock`. It omits the locally
Toeplitz mother-body conjecture and the structural results proved in the paper, including
Theorem 1(5) (`thm:LTfacts(5)`), the explicit banded symbol whose empirical eigenvalue
measures fail to converge.

What is stated here (in `theorem main`):
1. **Parent eq. (4.1) verbatim (`eq:recurrence`):** leading Dirichlet determinants of
   `energyBlock V N α E k` satisfy `P_0 = 1`, `P_1 = E - V 0`, and
   `P_{k+2} = (E - V ((k+1)/N)) P_{k+1} - α^2 P_k` for `k + 2 ≤ N`.
2. **Transfer matrices, off-diagonal normalization, and non-normality (Sections 2.2, 3 & 8.3):**
   - the `2 × 2` transfer-matrix left-ordered product of `[[E - V(j/N), -α^2], [1, 0]]`
     (`0 ≤ j < k`) has `(0, 0)`-entry `(energyBlock V N α E k).det` and determinant `α^{2k}`;
   - distinct constant off-diagonals `c_-, c_+ ∈ ℂ` with `c_- * c_+ = α^2` yield the exact
     same Dirichlet determinants for every `k`;
   - under the rotation `w = i E`, `B = i V`, `c = i α`, the matrix `J_N` satisfies
     `det(E I - H_N(V, α)) = (-i)^N det(w I - J_N)`;
   - for `α > 0`, the Hermitian real part of `H_N(V, α)` commutes with `diag(Im V(k/N))`
     if and only if adjacent sampled imaginary parts `Im V(k/N)` and `Im V((k+1)/N)` agree
     for all `k + 1 < N`.
3. **Frozen roots (`eq:roots`, Section 4.1):** for `α > 0` and `p ∈ ℂ`, setting
   `ρ_± = α exp(± i p)` gives `ρ_+ * ρ_- = α^2`, `|ρ_±| = α exp(∓ Im p)`, `ρ_±` are the roots
   of `ρ^2 - (E - v) ρ + α^2 = 0` iff `E - v = 2 α cos p`, `ρ_+ = ρ_- ↔ v = E - 2α ∨ v = E + 2α`,
   and for `0 < Re p < π` the sign of `Im p` determines which root dominates (`Im p < 0 ↔ |ρ_+| > |ρ_-|`,
   `Im p = 0 ↔ |ρ_+| = |ρ_-|`, `Im p > 0 ↔ |ρ_+| < |ρ_-|`).
4. **Frozen Dirichlet eigenpairs (Section 4.2):** for constant potential `v ∈ ℂ`, `N ≥ 1`,
   `α ∈ ℂ`, and every `1 ≤ j ≤ N`, the vector `u_k = sin((k + 1) π j / (N + 1))` is nonzero
   and satisfies `H_N(const v, α) u = (v + 2 α cos(π j / (N + 1))) u`.
5. **Discrete Schrödinger Wronskian and basis expansion (Section 6.4):** for any `α, E ∈ ℂ`,
   potential `v : ℤ → ℂ`, and solutions `f, g : ℤ → ℂ` of
   `α (f (k+1) + f (k-1)) + v k * f k = E * f k`, the discrete Wronskian
   `W[f, g](k) = f (k+1) * g k - f k * g (k+1)` is constant in `k`, and if `W[f, g](0) ≠ 0`,
   every solution `φ` is given by `(W[φ, g](0) / W[f, g](0)) f + (W[f, φ](0) / W[f, g](0)) g`.
6. **Purely imaginary reflection symmetry (Section 8.1):** for real `B : ℝ → ℝ`, `V = -i B`,
   `D = diag((-1)^k)`, and `H_N = H_N(V, α)`, we have `D * conj(H_N) * D = -H_N` and
   `p_N(-conj E) = (-1)^N conj(p_N(E))`.
7. **Affine purely imaginary potential `V(x) = -i(1 - 2x)` (Section 8.2):**
   - the general affine scaling `P_k(V₀ + γ x, α, E) = γ^k P_k(x, α/γ, (E - V₀)/γ)` for `γ ≠ 0`;
   - with `w = i E`, `ν = N (w - 1) / 2`, `z = i α N` (`α ≠ 0`, `N ≥ 1`), `φ_k = P_k(E) / α^k`
     satisfies the Lommel recurrence `φ_{k+2} = (2 (k + 1 + ν) / z) φ_{k+1} - φ_k`;
   - with reversal `R` and `D = diag((-1)^k)`, `D R H_N R D = -H_N - (2 i / N) I`, hence
     `p_N(-2 i / N - E) = (-1)^N p_N(E)` (equivalently invariance under `w ↦ 2 / N - w`).
8. **Theorem 1(5) (`thm:LTfacts(5)`, Section 2.6):** for the banded locally Toeplitz symbol
   `a_0(x) = 2x - 1`, `a_2(x) = 1`, `a_{-2}(x) = -x(1 - x)`, `a_{±1} = 0` sampled via
   `T_N(a)_{i, j} = a_{j-i}((i + j) / (2N))`:
   - `T_N(a)` is block-diagonal under the even/odd index partition (so `charpoly(T_N)` factors
     as the product of the even and odd block characteristic polynomials);
   - for every even size `N = 2m`, the odd-index `m × m` block has characteristic polynomial
     `X^m`, so `X^m ∣ charpoly(T_{2m}(a))` (at least half of the eigenvalues equal `0`);
   - for every odd size `N = 2m + 1`, with `s = m + 1/2`, the determinants of the odd (`n = m`)
     and even (`n = m + 1`) blocks have moduli `s^{-n} ∏_{j=1}^n |s - j|`, whence
     `0 < |(T_{2m+1}(a)).det|` and `(2m + 1)⁻¹ log |(T_{2m+1}(a)).det| ≥ -log(6 e)`.

Not covered: the locally Toeplitz mother-body conjecture itself (`conj:LT`), parts (1)–(4) of
`thm:LTfacts` and the Portmanteau/weak-limit step concluding non-convergence of empirical
measures in part (5) (the exact algebraic block factorization, even-size `X^m` factor, and
odd-size `log |det|` lower bound are stated here), the complex WKB asymptotics and sharp
potential formula (`thm:sharp`, `cor:MB`), and the mirror inequality / Lommel integral
identities (`lem:mirror`, `cor:real`, `lem:chi`).

Credit: @yhay81.
-/

namespace OMA.S_arxiv_2611_09301_c2

open scoped BigOperators

/-- Leading `k × k` Dirichlet block of `E I - H_N(V, α)` in reverse index order (parent verbatim). -/
noncomputable def energyBlock (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun i j ↦
    if i.val = j.val then E - V ((k - 1 - i.val : ℕ) / (N : ℝ))
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(α : ℂ)
    else 0

/-- The `N × N` Dirichlet discrete Schrödinger operator `H_N(V, α)` in natural index order. -/
noncomputable def schrMat (V : ℝ → ℂ) (N : ℕ) (α : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦
    if i.val = j.val then V ((i.val : ℝ) / (N : ℝ))
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then α
    else 0

/-- General `k × k` tridiagonal block of `E I - H` with distinct constant off-diagonals `c_-, c_+`. -/
noncomputable def energyBlockGen (V : ℝ → ℂ) (N : ℕ) (cMinus cPlus E : ℂ) (k : ℕ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun i j ↦
    if i.val = j.val then E - V ((k - 1 - i.val : ℕ) / (N : ℝ))
    else if i.val + 1 = j.val then -cPlus
    else if j.val + 1 = i.val then -cMinus
    else 0

/-- Single-step `2 × 2` transfer matrix `[[E - V(j/N), -α^2], [1, 0]]`. -/
noncomputable def transferStep (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (j : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ![![E - V ((j : ℝ) / (N : ℝ)), -((α : ℂ) ^ 2)], ![1, 0]]

/-- Product of the first `k` transfer matrices in left-multiplication order. -/
noncomputable def transferProd (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | k + 1 => transferStep V N α E k * transferProd V N α E k

/-- Sign diagonal matrix `D = diag((-1)^k)`. -/
def signDiag (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i => (-1 : ℂ) ^ i.val

/-- Site-reversal permutation matrix `R_{i, j} = δ_{i + j + 1, N}`. -/
def revMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if i.val + j.val + 1 = N then 1 else 0

/-- Entrywise complex conjugate of a matrix. -/
def conjMat {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => star (M i j)

/-- Discrete Schrödinger equation solution predicate on `ℤ`. -/
def IsDiscSchrSol (v : ℤ → ℂ) (α E : ℂ) (f : ℤ → ℂ) : Prop :=
  ∀ k : ℤ, α * (f (k + 1) + f (k - 1)) + v k * f k = E * f k

/-- Discrete Wronskian `W[f, g](k) = f (k + 1) g k - f k g (k + 1)`. -/
def discWronskian (f g : ℤ → ℂ) (k : ℤ) : ℂ :=
  f (k + 1) * g k - f k * g (k + 1)

/-- The banded locally Toeplitz matrix `T_N(a)` from Theorem 1(5) (`thm:LTfacts(5)`), with
`a_0(x) = 2x - 1`, `a_2(x) = 1`, `a_{-2}(x) = -x(1 - x)`, `a_{±1} = 0`, sampled at `(i+j)/(2N)`. -/
noncomputable def ex5Mat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    let x : ℂ := ((i.val + j.val : ℕ) : ℂ) / (2 * (N : ℂ))
    if j.val = i.val then 2 * x - 1
    else if j.val = i.val + 2 then 1
    else if i.val = j.val + 2 then -(x * (1 - x))
    else 0

/-- Restriction of `ex5Mat N` to the even-indexed sites `0, 2, 4, ...` (`(N + 1) / 2` sites). -/
noncomputable def ex5Even (N : ℕ) : Matrix (Fin ((N + 1) / 2)) (Fin ((N + 1) / 2)) ℂ :=
  fun r s => ex5Mat N ⟨2 * r.val, by omega⟩ ⟨2 * s.val, by omega⟩

/-- Restriction of `ex5Mat N` to the odd-indexed sites `1, 3, 5, ...` (`N / 2` sites). -/
noncomputable def ex5Odd (N : ℕ) : Matrix (Fin (N / 2)) (Fin (N / 2)) ℂ :=
  fun r s => ex5Mat N ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val + 1, by omega⟩

/-- The affine purely imaginary potential `V(x) = -i (1 - 2x)` of Section 8.2. -/
noncomputable def affinePot (x : ℝ) : ℂ := -Complex.I * (1 - 2 * (x : ℂ))

/-- Core Dirichlet-determinant, transfer-matrix, frozen-root, Wronskian, symmetry,
and non-convergent banded locally Toeplitz results from Shapiro (arXiv:2611.09301). -/
theorem main :
    -- 1. Parent eq. (4.1) verbatim
    (∀ (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ),
      0 < N → 0 < α → ContinuousOn V (Set.Icc 0 1) →
      (energyBlock V N α E 0).det = 1 ∧
      (1 ≤ N → (energyBlock V N α E 1).det = E - V 0) ∧
      ∀ k : ℕ, k + 2 ≤ N →
        (energyBlock V N α E (k + 2)).det =
          (E - V ((k + 1 : ℕ) / (N : ℝ))) * (energyBlock V N α E (k + 1)).det -
            (α : ℂ) ^ 2 * (energyBlock V N α E k).det) ∧
    -- 2. Transfer matrices, general off-diagonals, rotation, and non-normality commutator
    ((∀ (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ),
      transferProd V N α E k 0 0 = (energyBlock V N α E k).det ∧
      (transferProd V N α E k).det = (α : ℂ) ^ (2 * k)) ∧
    (∀ (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (cMinus cPlus E : ℂ) (k : ℕ),
      cMinus * cPlus = (α : ℂ) ^ 2 →
      (energyBlockGen V N cMinus cPlus E k).det = (energyBlock V N α E k).det) ∧
    (∀ (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ),
      ((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - schrMat V N (α : ℂ)).det =
        (-Complex.I) ^ N *
          (((Complex.I * E) • (1 : Matrix (Fin N) (Fin N) ℂ) -
            schrMat (fun x => Complex.I * V x) N (Complex.I * (α : ℂ))).det)) ∧
    (∀ (V : ℝ → ℂ) (N : ℕ) (α : ℝ),
      0 < α →
      let reH : Matrix (Fin N) (Fin N) ℂ :=
        fun i j => if i.val = j.val then ((V ((i.val : ℝ) / (N : ℝ))).re : ℂ)
                   else if i.val + 1 = j.val ∨ j.val + 1 = i.val then (α : ℂ) else 0
      let imD : Matrix (Fin N) (Fin N) ℂ :=
        Matrix.diagonal fun i => ((V ((i.val : ℝ) / (N : ℝ))).im : ℂ)
      (reH * imD = imD * reH ↔
        ∀ k : ℕ, k + 1 < N →
          (V ((k : ℝ) / (N : ℝ))).im = (V (((k + 1 : ℕ) : ℝ) / (N : ℝ))).im))) ∧
    -- 3. Frozen roots eq. (4.2) and dominance ordering on 0 < Re p < π
    (∀ (α : ℝ) (E v p : ℂ), 0 < α →
      let ρp := (α : ℂ) * Complex.exp (Complex.I * p)
      let ρm := (α : ℂ) * Complex.exp (-Complex.I * p)
      ρp * ρm = (α : ℂ) ^ 2 ∧
      ‖ρp‖ = α * Real.exp (-p.im) ∧
      ‖ρm‖ = α * Real.exp p.im ∧
      ((∀ ρ : ℂ, ρ ^ 2 - (E - v) * ρ + (α : ℂ) ^ 2 = (ρ - ρp) * (ρ - ρm)) ↔
        E - v = 2 * (α : ℂ) * Complex.cos p) ∧
      (E - v = 2 * (α : ℂ) * Complex.cos p →
        (ρp = ρm ↔ v = E - 2 * (α : ℂ) ∨ v = E + 2 * (α : ℂ))) ∧
      (0 < p.re → p.re < Real.pi →
        (p.im < 0 ↔ ‖ρm‖ < ‖ρp‖) ∧
        (p.im = 0 ↔ ‖ρp‖ = ‖ρm‖) ∧
        (0 < p.im ↔ ‖ρp‖ < ‖ρm‖))) ∧
    -- 4. Frozen Dirichlet eigenvalues and eigenvectors (Section 4.2)
    (∀ (N : ℕ) (v α : ℂ) (j : ℕ), 1 ≤ j → j ≤ N →
      let u : Fin N → ℂ := fun k =>
        (Real.sin ((((k.val + 1) * j : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℂ)
      let lam : ℂ := v + 2 * α * (Real.cos ((j : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℂ)
      u ≠ 0 ∧ Matrix.mulVec (schrMat (fun _ => v) N α) u = lam • u) ∧
    -- 5. Discrete Schrödinger Wronskian invariance and basis expansion (Section 6.4)
    (∀ (v : ℤ → ℂ) (α E : ℂ) (f g : ℤ → ℂ),
      α ≠ 0 → IsDiscSchrSol v α E f → IsDiscSchrSol v α E g →
      (∀ k : ℤ, discWronskian f g k = discWronskian f g 0) ∧
      (discWronskian f g 0 ≠ 0 →
        ∀ φ : ℤ → ℂ, IsDiscSchrSol v α E φ → ∀ k : ℤ,
          φ k = (discWronskian φ g 0 / discWronskian f g 0) * f k +
                (discWronskian f φ 0 / discWronskian f g 0) * g k)) ∧
    -- 6. Purely imaginary reflection symmetry (Section 8.1)
    (∀ (B : ℝ → ℝ) (N : ℕ) (α : ℝ) (E : ℂ),
      let V : ℝ → ℂ := fun x => -Complex.I * (B x : ℂ)
      let H := schrMat V N (α : ℂ)
      signDiag N * conjMat H * signDiag N = -H ∧
      (((-star E) • (1 : Matrix (Fin N) (Fin N) ℂ) - H).det) =
        (-1 : ℂ) ^ N * star ((E • (1 : Matrix (Fin N) (Fin N) ℂ) - H).det)) ∧
    -- 7. Affine potential scaling, Lommel recurrence, and exact spectral symmetry (Section 8.2)
    ((∀ (V0 γ : ℂ) (N : ℕ) (α E : ℂ) (k : ℕ), γ ≠ 0 →
      (energyBlockGen (fun x => V0 + γ * (x : ℂ)) N α α E k).det =
        γ ^ k * (energyBlockGen (fun x => (x : ℂ)) N (α / γ) (α / γ) ((E - V0) / γ) k).det) ∧
    (∀ (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ), 0 < N → α ≠ 0 →
      let w : ℂ := Complex.I * E
      let ν : ℂ := (N : ℂ) * (w - 1) / 2
      let z : ℂ := Complex.I * (α : ℂ) * (N : ℂ)
      let φ : ℕ → ℂ := fun m => (energyBlock affinePot N α E m).det / (α : ℂ) ^ m
      φ 0 = 1 ∧ φ 1 = 2 * ν / z ∧
      φ (k + 2) = (2 * ((k + 1 : ℕ) + ν) / z) * φ (k + 1) - φ k) ∧
    (∀ (N : ℕ) (α : ℝ) (E : ℂ), 0 < N →
      let H := schrMat affinePot N (α : ℂ)
      signDiag N * revMat N * H * revMat N * signDiag N =
        -H - (2 * Complex.I / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) ∧
      (((-(2 * Complex.I / (N : ℂ)) - E) • (1 : Matrix (Fin N) (Fin N) ℂ) - H).det) =
        (-1 : ℂ) ^ N * (E • (1 : Matrix (Fin N) (Fin N) ℂ) - H).det)) ∧
    -- 8. Theorem 1(5) parity splitting, even-size X^m factor, odd-size det and -log(6e) bound
    ((∀ N : ℕ,
      (ex5Mat N).charpoly = (ex5Even N).charpoly * (ex5Odd N).charpoly) ∧
    (∀ m : ℕ,
      (ex5Odd (2 * m)).charpoly = Polynomial.X ^ m ∧
      Polynomial.X ^ m ∣ (ex5Mat (2 * m)).charpoly) ∧
    (∀ m : ℕ,
      let N := 2 * m + 1
      let s : ℝ := (m : ℝ) + 1 / 2
      ‖(ex5Odd N).det‖ = (∏ j ∈ Finset.range m, |s - ((j + 1 : ℕ) : ℝ)|) / s ^ m ∧
      ‖(ex5Even N).det‖ = (∏ j ∈ Finset.range (m + 1), |s - ((j + 1 : ℕ) : ℝ)|) / s ^ (m + 1) ∧
      0 < ‖(ex5Mat N).det‖ ∧
      -Real.log (6 * Real.exp 1) ≤ Real.log ‖(ex5Mat N).det‖ / (N : ℝ))) := by
  sorry

end OMA.S_arxiv_2611_09301_c2
