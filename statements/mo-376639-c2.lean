-- corrects: mo-376639
import Mathlib

/-!
# Eigenvalues, eigenvectors, and Coxeter elements of the E6, E7, and E8 Cartan matrices

Source: https://mathoverflow.net/questions/376639
(MathOverflow question 376639, score 4, 0 answers, 2 comments citing Damianou, arXiv:1110.6620.)

Parent issue: The parent statement `statements/mo-376639.lean` (commit `323a8b56c0`,
@yhay81, 2026-11-30; flagged 2026-12-13; open batch PR #205264 touches only
`proofs/mo-376639.lean`) states only the exact characteristic polynomial of the `E6`
Cartan matrix over `ℤ` and its radical splitting over `ℝ`, omitting the `E7` and `E8`
matrices and spectra, the explicit eigenvectors, positive definiteness / unimodularity,
the trigonometric `2 - 2 cos(m π / h)` law with Coxeter numbers and exponents, and the
bipartite Coxeter-element link that explains the Lie-theoretic significance asked about
in the post.

What is stated here (in `theorem main`):
1. Parent statement verbatim: `cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 +
   20 * X ^ 2 - 16 * X + 1)` and its splitting over `ℝ` with `2 ± √(2 ± √3)`.
2. Symmetry, trace, determinant, and positive definiteness for all three Cartan matrices
   `E6, E7, E8` exactly as displayed in the question (`tr = 12, 14, 16`; `det = 3, 2, 1`,
   including unimodularity of the `E8` lattice; strict positivity of the quadratic form
   `vᵀ A v > 0` for all `v ≠ 0`).
3. Exact integer characteristic polynomials of `E6, E7, E8` (cf. Damianou, arXiv:1110.6620):
   - `E6`: `X⁶ - 12 X⁵ + 55 X⁴ - 120 X³ + 125 X² - 52 X + 3`,
   - `E7`: `X⁷ - 14 X⁶ + 78 X⁵ - 220 X⁴ + 329 X³ - 246 X² + 73 X - 2`,
   - `E8`: `X⁸ - 16 X⁷ + 105 X⁶ - 364 X⁵ + 714 X⁴ - 784 X³ + 440 X² - 96 X + 1`.
4. Exact trigonometric spectral factorizations over `ℝ`:
   `charpoly (A_k) = ∏ m ∈ exp_k, (X - C (2 - 2 cos(m π / h_k)))` with Coxeter numbers
   `h₆ = 12`, `h₇ = 18`, `h₈ = 30` and exponents
   `{1, 4, 5, 7, 8, 11}`, `{1, 5, 7, 9, 11, 13, 17}`, `{1, 7, 11, 13, 17, 19, 23, 29}`.
5. Explicit real eigenvectors for all `6 + 7 + 8 = 21` eigenvalues, bipartite pairing
   `λ ↔ 4 - λ` via sign-flipping on the bipartite coloring of the Dynkin tree, and
   pairwise orthogonality of eigenvectors for distinct exponents.
6. General bipartite Cartan-to-Coxeter eigenvector lifting theorem: for any integer
   matrix `A` with diagonal `2` and bipartite coloring `plus : Fin n → Bool`, every
   eigenvector `v` of `A` with eigenvalue `2 - 2 cos θ` lifts to eigenvectors
   `v₊ + e^{-iθ} v₋` and `v₊ + e^{iθ} v₋` of the bipartite Coxeter element `w = c₊ c₋`
   with eigenvalues `e^{±2iθ}`. As consequences for `E6, E7, E8`: exact minimal orders
   `12, 18, 30`, exact cyclotomic characteristic polynomials over `ℤ` (`Φ₁₂ Φ₃`, `Φ₁₈ Φ₂`,
   `Φ₃₀`), and exact complex spectral factorizations `∏ m ∈ exp_k, (X - C (e^{2πi m / h_k}))`.

Not covered: the McKay correspondence with binary polyhedral subgroups of `SU(2)`,
4-manifold intersection forms for `E8` manifolds, and general `ADE` Dynkin classification.

Parent statement credit: @yhay81 (commit `323a8b56c0`).
Credit: @yhay81
-/

namespace OMA.S_mo_376639_c2

open Polynomial
open scoped Matrix

/-- The `E6` Cartan matrix exactly as displayed in MO 376639. -/
def cartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, -1, 0, 0, 0, 0;
    -1, 2, -1, 0, 0, 0;
    0, -1, 2, -1, 0, -1;
    0, 0, -1, 2, -1, 0;
    0, 0, 0, -1, 2, 0;
    0, 0, -1, 0, 0, 2]

/-- The `E7` Cartan matrix exactly as displayed in MO 376639. -/
def cartanE7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0;
    -1, 2, -1, 0, 0, 0, 0;
    0, -1, 2, -1, 0, 0, -1;
    0, 0, -1, 2, -1, 0, 0;
    0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, -1, 2, 0;
    0, 0, -1, 0, 0, 0, 2]

/-- The `E8` Cartan matrix exactly as displayed in MO 376639. -/
def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0;
    -1, 2, -1, 0, 0, 0, 0, 0;
    0, -1, 2, -1, 0, 0, 0, -1;
    0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, -1, 2, -1, 0, 0;
    0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, 0;
    0, 0, -1, 0, 0, 0, 0, 2]

/-- Exponent sets of `E6, E7, E8` with Coxeter numbers `12, 18, 30`. -/
def expsE6 : Finset ℕ := {1, 4, 5, 7, 8, 11}
def expsE7 : Finset ℕ := {1, 5, 7, 9, 11, 13, 17}
def expsE8 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

/-- Bipartite coloring of `E_k` (`k = 6, 7, 8`) with branch node `2` in the `plus` class
(and its branch neighbor `5, 6, 7` in the `minus` class). -/
def plusE6 (i : Fin 6) : Bool := decide (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4)
def plusE7 (i : Fin 7) : Bool := decide (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4)
def plusE8 (i : Fin 8) : Bool := decide (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4 ∨ i.1 = 6)

/-- Bipartite sign-flip involution on `ℝ^n`. -/
def bipartFlip {n : ℕ} (plus : Fin n → Bool) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if plus i then v i else -v i

/-- Product of commuting simple reflections over the `plus` class of a bipartite Cartan matrix. -/
def reflPlus {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (plus : Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if plus i then (if i = j then -1 else -A i j) else (if i = j then 1 else 0)

/-- Bipartite Coxeter element `w = c₊ c₋`. -/
def bipartCoxeter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (plus : Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℤ :=
  reflPlus A plus * reflPlus A (fun i => !plus i)

/-- Real Cartan matrix obtained by casting entries from `ℤ` to `ℝ`. -/
abbrev cartanR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  A.map (Int.castRingHom ℝ)

/-- Complex Coxeter matrix obtained by casting entries from `ℤ` to `ℂ`. -/
abbrev matC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map (Int.castRingHom ℂ)

/-- Complex lift `v₊ + e^{-iθ} v₋` of a real vector under a bipartite coloring. -/
noncomputable def coxeterLift {n : ℕ} (plus : Fin n → Bool) (θ : ℝ) (v : Fin n → ℝ) :
    Fin n → ℂ :=
  fun i => if plus i then (v i : ℂ) else Complex.exp (-Complex.I * θ) * (v i : ℂ)

theorem main :
    (cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) ∧
      (cartanR cartanE6).charpoly =
        (X - C 1) * (X - C 3) *
          (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
          (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3)))) ∧
    ((cartanE6ᵀ = cartanE6 ∧ cartanE6.trace = 12 ∧ cartanE6.det = 3 ∧
        ∀ v : Fin 6 → ℝ, v ≠ 0 → 0 < dotProduct v ((cartanR cartanE6).mulVec v)) ∧
     (cartanE7ᵀ = cartanE7 ∧ cartanE7.trace = 14 ∧ cartanE7.det = 2 ∧
        ∀ v : Fin 7 → ℝ, v ≠ 0 → 0 < dotProduct v ((cartanR cartanE7).mulVec v)) ∧
     (cartanE8ᵀ = cartanE8 ∧ cartanE8.trace = 16 ∧ cartanE8.det = 1 ∧
        ∀ v : Fin 8 → ℝ, v ≠ 0 → 0 < dotProduct v ((cartanR cartanE8).mulVec v))) ∧
    (cartanE6.charpoly = X ^ 6 - 12 * X ^ 5 + 55 * X ^ 4 - 120 * X ^ 3 + 125 * X ^ 2 - 52 * X + 3 ∧
     cartanE7.charpoly = X ^ 7 - 14 * X ^ 6 + 78 * X ^ 5 - 220 * X ^ 4 + 329 * X ^ 3 - 246 * X ^ 2 + 73 * X - 2 ∧
     cartanE8.charpoly = X ^ 8 - 16 * X ^ 7 + 105 * X ^ 6 - 364 * X ^ 5 + 714 * X ^ 4 - 784 * X ^ 3 + 440 * X ^ 2 - 96 * X + 1) ∧
    ((cartanR cartanE6).charpoly =
        ∏ m ∈ expsE6, (X - C (2 - 2 * Real.cos (m * Real.pi / 12))) ∧
     (cartanR cartanE7).charpoly =
        ∏ m ∈ expsE7, (X - C (2 - 2 * Real.cos (m * Real.pi / 18))) ∧
     (cartanR cartanE8).charpoly =
        ∏ m ∈ expsE8, (X - C (2 - 2 * Real.cos (m * Real.pi / 30)))) ∧
    ((∀ m ∈ expsE6, ∃ v : Fin 6 → ℝ, v ≠ 0 ∧
        (cartanR cartanE6).mulVec v = (2 - 2 * Real.cos (m * Real.pi / 12)) • v) ∧
     (∀ m ∈ expsE7, ∃ v : Fin 7 → ℝ, v ≠ 0 ∧
        (cartanR cartanE7).mulVec v = (2 - 2 * Real.cos (m * Real.pi / 18)) • v) ∧
     (∀ m ∈ expsE8, ∃ v : Fin 8 → ℝ, v ≠ 0 ∧
        (cartanR cartanE8).mulVec v = (2 - 2 * Real.cos (m * Real.pi / 30)) • v) ∧
     (∀ v : Fin 6 → ℝ, ∀ lam : ℝ, (cartanR cartanE6).mulVec v = lam • v →
        (cartanR cartanE6).mulVec (bipartFlip plusE6 v) = (4 - lam) • bipartFlip plusE6 v) ∧
     (∀ v : Fin 7 → ℝ, ∀ lam : ℝ, (cartanR cartanE7).mulVec v = lam • v →
        (cartanR cartanE7).mulVec (bipartFlip plusE7 v) = (4 - lam) • bipartFlip plusE7 v) ∧
     (∀ v : Fin 8 → ℝ, ∀ lam : ℝ, (cartanR cartanE8).mulVec v = lam • v →
        (cartanR cartanE8).mulVec (bipartFlip plusE8 v) = (4 - lam) • bipartFlip plusE8 v) ∧
     (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), Aᵀ = A →
        ∀ (v₁ v₂ : Fin n → ℝ) (l₁ l₂ : ℝ), l₁ ≠ l₂ →
        (cartanR A).mulVec v₁ = l₁ • v₁ → (cartanR A).mulVec v₂ = l₂ • v₂ →
        dotProduct v₁ v₂ = 0)) ∧
    ((∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (plus : Fin n → Bool),
        (∀ i : Fin n, A i i = 2) →
        (∀ i j : Fin n, plus i = plus j → i ≠ j → A i j = 0) →
        ∀ (θ : ℝ) (v : Fin n → ℝ),
          (cartanR A).mulVec v = (2 - 2 * Real.cos θ) • v →
          (matC (bipartCoxeter A plus)).mulVec (coxeterLift plus θ v) =
            Complex.exp (2 * Complex.I * θ) • coxeterLift plus θ v ∧
          (matC (bipartCoxeter A plus)).mulVec (coxeterLift plus (-θ) v) =
            Complex.exp (-2 * Complex.I * θ) • coxeterLift plus (-θ) v) ∧
     ((bipartCoxeter cartanE6 plusE6) ^ 12 = 1 ∧
        (∀ k : ℕ, 1 ≤ k → k < 12 → (bipartCoxeter cartanE6 plusE6) ^ k ≠ 1) ∧
        (bipartCoxeter cartanE6 plusE6).charpoly = (X ^ 4 - X ^ 2 + 1) * (X ^ 2 + X + 1) ∧
        (matC (bipartCoxeter cartanE6 plusE6)).charpoly =
          ∏ m ∈ expsE6, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 12)))) ∧
     ((bipartCoxeter cartanE7 plusE7) ^ 18 = 1 ∧
        (∀ k : ℕ, 1 ≤ k → k < 18 → (bipartCoxeter cartanE7 plusE7) ^ k ≠ 1) ∧
        (bipartCoxeter cartanE7 plusE7).charpoly = (X ^ 6 - X ^ 3 + 1) * (X + 1) ∧
        (matC (bipartCoxeter cartanE7 plusE7)).charpoly =
          ∏ m ∈ expsE7, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 18)))) ∧
     ((bipartCoxeter cartanE8 plusE8) ^ 30 = 1 ∧
        (∀ k : ℕ, 1 ≤ k → k < 30 → (bipartCoxeter cartanE8 plusE8) ^ k ≠ 1) ∧
        (bipartCoxeter cartanE8 plusE8).charpoly = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 ∧
        (matC (bipartCoxeter cartanE8 plusE8)).charpoly =
          ∏ m ∈ expsE8, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 30))))) := by
  sorry

end OMA.S_mo_376639_c2
