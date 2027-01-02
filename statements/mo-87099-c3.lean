-- corrects: mo-87099-c2
import Mathlib

/-!
# Singular vectors of ABᵀ versus BᵀA (MathOverflow 87099)

Source: https://mathoverflow.net/questions/87099

This edition corrects mo-87099-c2 by resolving all three mathematical issues in that statement:
1. Question 1 asks to compute the products UA and VB from the Gram matrices (BᵀA, AᵀA, BᵀB)
   without computing U and V themselves. Requiring U and V to be outputs of a function of the
   Gram matrices makes the statement false by sign/orthogonal symmetry (A, B) ↦ (-A, -B).
2. Question 1 requires the rank assumption rank (A * Bᵀ) = m. Without it, the factors L and J
   can fail to have full rank or γ can vanish, making recovery impossible even when L and J
   both have rank m.
3. Question 2 — the matrix equation (Uᵀ A) (Q Λ Qᵀ) (Aᵀ U) = Σ for d > n, recovery of Uᵀ A
   up to an invertible linear transformation depending only on U (or in general), and the case
   where A has orthonormal columns — was omitted from mo-87099-c2 and is formalized in full here.

Summary of the formalized results in `main`:
- `Question1Positive`: For `m < min d n`, the spectral procedure `recoverQ1` uses `(AᵀA, BᵀB)` to
  form `S = (AᵀA)^(1/2)` and the positive eigenpairs `(Y, lam)` of `S (BᵀB) S`. It outputs
  `(Yᵀ S, diag(lam^(-1/2)) Yᵀ S (BᵀB))` as `(P, Q)` such that for every realization `A Bᵀ = L diag(γ) J` of rank `m`,
  there exist `m × d` matrices `U, V` with orthonormal rows forming matched left and right
  singular vectors of `A Bᵀ` (`U (A Bᵀ) = diag(s) V`, `V (A Bᵀ)ᵀ = diag(s) U`, `s > 0`) such
  that `U L` and `V Jᵀ` are invertible, `U A = P`, and `V B = Q`.
- `Question1RankNecessary`: For `0 < m < min d n`, no function of `(BᵀA, AᵀA, BᵀB)` works without
  the assumption `rank (A Bᵀ) = m`, even when `L` and `J` are required to have rank `m`.
- `Question2Complete`: For `n < d`, orthogonal `Q`, and nonnegative diagonals `l` and `s`:
  (a) Complete explicit parameterization of all solutions `X = Uᵀ A` to `X (Q Λ Qᵀ) Xᵀ = Σ`,
      together with the exact existence criterion `#{i | s i > 0} ≤ #{j | l j > 0}`.
  (b) Recovery of `Uᵀ A` up to an invertible left transformation depending only on `U` is possible
      iff `s = 0` and every `l j > 0` (the unique zero solution); recovery up to an arbitrary
      invertible left transformation (depending on both `U` and `A`) is possible iff every
      `l j > 0` and either `#{i | s i > 0} = n` or `s = 0`.
  (c) When `A` has orthonormal columns (`Aᵀ A = 1`), solutions exist iff `s` and `l` have equal
      multiplicities for every positive value `μ > 0`; all solutions `X = Uᵀ A` are characterized
      by `Y = X Q` having orthonormal columns and vanishing whenever `s i ≠ l j`; `U`-only
      recovery is possible iff `n = 0`; any two solutions differ by a left orthogonal matrix; and
      when `l` has strictly positive distinct entries, any two solutions differ only by a diagonal
      sign matrix `diag(ε)` with `ε i ∈ {1, -1}`.
-/

open Matrix

namespace OMA.S_mo_87099_c3

/-- The positive semidefinite square root, formed by taking square roots in a spectral decomposition. -/
noncomputable def symmSqrt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hG.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    diagonal (fun i => Real.sqrt (hG.1.eigenvalues i)) *
    (hG.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ

/-- Form `S = G_A^(1/2)` and diagonalize `S G_B S`. Take the columns `Y` of its
orthonormal eigenbasis with positive eigenvalues `lam`, and return
`(Yᵀ S, diag(lam^(-1/2)) Yᵀ S G_B)`. The zero pair is a default for inputs outside the
positive semidefinite, rank-`m` case. -/
noncomputable def recoverQ1 (n m : ℕ)
    (G_A G_B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ := by
  classical
  exact
    if h : G_A.PosSemidef ∧ G_B.PosSemidef then
      let S := symmSqrt G_A h.1
      let N := S * G_B * S
      let hN : N.PosSemidef := by
        have hST : Sᵀ = S := by
          simp [S, symmSqrt, Matrix.transpose_mul, Matrix.mul_assoc]
        have hPSD := h.2.conjTranspose_mul_mul_same S
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hST] at hPSD
      let U_N : Matrix (Fin n) (Fin n) ℝ := hN.1.eigenvectorUnitary
      let e : Fin n → ℝ := hN.1.eigenvalues
      if hm : Fintype.card {k : Fin n // 0 < e k} = m then
        let φ : Fin m ≃ {k : Fin n // 0 < e k} := (Fintype.equivFinOfCardEq hm).symm
        let Y : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r i => U_N r (φ i).1
        let lam : Fin m → ℝ := fun i => e (φ i).1
        let P : Matrix (Fin m) (Fin n) ℝ := Yᵀ * S
        let Q : Matrix (Fin m) (Fin n) ℝ :=
          diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Yᵀ * S * G_B
        (P, Q)
      else (0, 0)
    else (0, 0)

/-- Question 1 (positive procedure): from `AᵀA` and `BᵀB` alone, one can compute `P = UA` and
`Q = VB` for matched orthonormal left and right singular vectors `U, V` of `A Bᵀ` with `UL` and
`VJᵀ` invertible, whenever `A Bᵀ = L diag(γ) J` has rank `m`. -/
def Question1Positive : Prop :=
  ∀ (d n m : ℕ), m < min d n →
    ∀ (A B : Matrix (Fin d) (Fin n) ℝ) (L : Matrix (Fin d) (Fin m) ℝ)
      (J : Matrix (Fin m) (Fin d) ℝ) (γ : Fin m → ℝ),
      A * Bᵀ = L * diagonal γ * J →
      (A * Bᵀ).rank = m →
      let (P, Q) := recoverQ1 n m (Aᵀ * A) (Bᵀ * B)
      ∃ (U V : Matrix (Fin m) (Fin d) ℝ) (s : Fin m → ℝ),
        U * Uᵀ = 1 ∧ V * Vᵀ = 1 ∧ (∀ i, 0 < s i) ∧
        U * (A * Bᵀ) = diagonal s * V ∧ V * (A * Bᵀ)ᵀ = diagonal s * U ∧
        IsUnit (U * L) ∧ IsUnit (V * Jᵀ) ∧
        U * A = P ∧ V * B = Q

/-- Question 1 (necessity of the rank assumption): for `0 < m < min d n`, no procedure using
`(BᵀA, AᵀA, BᵀB)` succeeds without assuming `(A * Bᵀ).rank = m`, even if `L` and `J` both have
full rank `m`. -/
def Question1RankNecessary : Prop :=
  ∀ (d n m : ℕ), 0 < m → m < min d n →
    ¬ ∃ recover : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
        Matrix (Fin n) (Fin n) ℝ →
        Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ,
      ∀ (A B : Matrix (Fin d) (Fin n) ℝ) (L : Matrix (Fin d) (Fin m) ℝ)
        (J : Matrix (Fin m) (Fin d) ℝ) (γ : Fin m → ℝ),
        A * Bᵀ = L * diagonal γ * J →
        L.rank = m → J.rank = m →
        let (P, Q) := recover (Bᵀ * A) (Aᵀ * A) (Bᵀ * B)
        ∃ (U V : Matrix (Fin m) (Fin d) ℝ),
          IsUnit (U * L) ∧ IsUnit (V * Jᵀ) ∧ U * A = P ∧ V * B = Q

/-- The Question 2 matrix equation `X (Q diag(l) Qᵀ) Xᵀ = diag(s)` for `X = Uᵀ A`. -/
def IsQ2Sol {d n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ)
    (s : Fin d → ℝ) (X : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  X * (Q * diagonal l * Qᵀ) * Xᵀ = diagonal s

/-- Explicit parameterization of all solutions `X = Uᵀ A` to Question 2. -/
noncomputable def IsQ2Param {d n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ)
    (s : Fin d → ℝ) (X : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  open Classical in
  ∃ (W N : Matrix (Fin d) (Fin n) ℝ),
    (∀ i j, (s i = 0 ∨ l j = 0) → W i j = 0) ∧
    W * Wᵀ = diagonal (fun i => if s i = 0 then (0 : ℝ) else 1) ∧
    (∀ i j, l j ≠ 0 → N i j = 0) ∧
    X = (diagonal (fun i => Real.sqrt (s i)) * W *
          diagonal (fun j => (Real.sqrt (l j))⁻¹) + N) * Qᵀ

/-- Question 2 in full generality, including all solutions, existence criteria, recovery up to
invertible transformations, and the orthonormal-column case `Aᵀ A = 1`. -/
def Question2Complete : Prop :=
  ∀ (d n : ℕ), n < d →
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) (s : Fin d → ℝ),
      Qᵀ * Q = 1 → (∀ j, 0 ≤ l j) → (∀ i, 0 ≤ s i) →
      /- (2a) Complete parameterization of all solutions and existence criterion -/
      (∀ X : Matrix (Fin d) (Fin n) ℝ, IsQ2Sol Q l s X ↔ IsQ2Param Q l s X) ∧
      ((∃ (U : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin n) ℝ),
          Uᵀ * U = 1 ∧ (Uᵀ * A) * (Q * diagonal l * Qᵀ) * (Aᵀ * U) = diagonal s) ↔
        Nat.card {i : Fin d // 0 < s i} ≤ Nat.card {j : Fin n // 0 < l j}) ∧
      /- (2b) Recovery up to invertible left transformations (when solutions exist) -/
      (Nat.card {i : Fin d // 0 < s i} ≤ Nat.card {j : Fin n // 0 < l j} →
        ((∃ (T : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
            (X₀ : Matrix (Fin d) (Fin n) ℝ),
            ∀ (U : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin n) ℝ),
              Uᵀ * U = 1 →
              (Uᵀ * A) * (Q * diagonal l * Qᵀ) * (Aᵀ * U) = diagonal s →
              IsUnit (T U) ∧ T U * (Uᵀ * A) = X₀) ↔
          (∀ i, s i = 0) ∧ (∀ j, 0 < l j)) ∧
        ((∀ X₁ X₂ : Matrix (Fin d) (Fin n) ℝ,
            IsQ2Sol Q l s X₁ → IsQ2Sol Q l s X₂ →
            ∃ T : Matrix (Fin d) (Fin d) ℝ, IsUnit T ∧ T * X₁ = X₂) ↔
          (∀ j, 0 < l j) ∧ (Nat.card {i : Fin d // 0 < s i} = n ∨ ∀ i, s i = 0))) ∧
      /- (2c) Orthonormal columns of A (Aᵀ A = 1), characterization, existence, and uniqueness -/
      (∀ X : Matrix (Fin d) (Fin n) ℝ,
        (IsQ2Sol Q l s X ∧ Xᵀ * X = 1) ↔
          let Y := X * Q
          Yᵀ * Y = 1 ∧ (∀ i j, s i ≠ l j → Y i j = 0) ∧
          (∀ μ : ℝ, 0 < μ →
            Nat.card {i : Fin d // s i = μ} = Nat.card {j : Fin n // l j = μ})) ∧
      ((∃ (U : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin n) ℝ),
          Uᵀ * U = 1 ∧ Aᵀ * A = 1 ∧
          (Uᵀ * A) * (Q * diagonal l * Qᵀ) * (Aᵀ * U) = diagonal s) ↔
        ∀ μ : ℝ, 0 < μ →
          Nat.card {i : Fin d // s i = μ} = Nat.card {j : Fin n // l j = μ}) ∧
      ((∀ μ : ℝ, 0 < μ →
          Nat.card {i : Fin d // s i = μ} = Nat.card {j : Fin n // l j = μ}) →
        ((∃ (T : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
            (X₀ : Matrix (Fin d) (Fin n) ℝ),
            ∀ (U : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin n) ℝ),
              Uᵀ * U = 1 → Aᵀ * A = 1 →
              (Uᵀ * A) * (Q * diagonal l * Qᵀ) * (Aᵀ * U) = diagonal s →
              IsUnit (T U) ∧ T U * (Uᵀ * A) = X₀) ↔
          n = 0)) ∧
      (∀ X₁ X₂ : Matrix (Fin d) (Fin n) ℝ,
        IsQ2Sol Q l s X₁ → X₁ᵀ * X₁ = 1 →
        IsQ2Sol Q l s X₂ → X₂ᵀ * X₂ = 1 →
        ∃ T : Matrix (Fin d) (Fin d) ℝ, Tᵀ * T = 1 ∧ T * X₁ = X₂) ∧
      ((∀ j, 0 < l j) → Function.Injective l →
        ∀ X₁ X₂ : Matrix (Fin d) (Fin n) ℝ,
          IsQ2Sol Q l s X₁ → X₁ᵀ * X₁ = 1 →
          IsQ2Sol Q l s X₂ → X₂ᵀ * X₂ = 1 →
          ∃ ε : Fin d → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ X₂ = diagonal ε * X₁)

theorem main :
    Question1Positive ∧ Question1RankNecessary ∧ Question2Complete := by
  sorry

end OMA.S_mo_87099_c3
