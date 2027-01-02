-- corrects: mo-328246
import Mathlib

/-!
# Calabi C³ estimate on a Kähler coordinate chart

Source: https://mathoverflow.net/questions/328246

We formalize the differential-geometric Calabi C³ computation on an open holomorphic
coordinate chart `U ⊆ ℂⁿ` equipped with smooth (`C⁴`) Kähler metrics `g` and `gHat`,
with Wirtinger derivatives `∂_i`, `∂_{j̄}` defined directly from `fderiv ℝ`,
Christoffel symbols `Γ_{ij}^k = g^{l̄ k} ∂_i g_{j l̄}`, curvature
`R_{i j̄ p}^k = -∂_{j̄} Γ_{ip}^k`, Ricci tensor `R_{i j̄} = ∑_k R_{i j̄ k}^k`,
difference tensor `Ψ_{ip}^k = Γ_{ip}^k - Γ̂_{ip}^k`, covariant derivatives `∇`, `∇̄`,
and Kähler Laplacian `Δ_g = g^{β̄ α} ∂_α ∂_{β̄}`.

We prove:
1. For any smooth Kähler metrics `g, gHat` on `U`:
   - `Ψ_{ip}^k = g^{l̄ k} ∇̂_i g_{p l̄}`;
   - the full Calabi Bochner identity for `Δ_g S` where `S = |Ψ|_g²`;
   - the rough Laplacian identity `Δ_g Ψ_{ip}^k = -∇_i R_p^k + g^{β̄ α} ∇_α R̂_{i β̄ p}^k`
     (derived from the Kähler second Bianchi identity);
   - Q1 (corrected with flat `gHat`): when `g` is Kähler-Einstein (in particular Ricci-flat)
     and `gHat` is flat, `Δ_g Ψ = 0` so `2 Re ⟨Δ_g Ψ, Ψ⟩_g = 0`; when `g` is Ricci-flat and
     `gHat` is flat, `Δ_g S = |∇̄ Ψ|_g² + |∇ Ψ|_g²`.
2. Q1 necessity of flat `gHat`: there exist smooth Kähler metrics `g, gHat` on `ℂ¹` with
   `Ric_g = 0` such that `2 Re ⟨Δ_g Ψ, Ψ⟩_g ≠ 0`.
3. Cutoff argument: for genuine `C²` real cutoff `ρ`, Ricci-flat `g`, flat `gHat`,
   `|∇ ρ|_g² ≤ C R⁻²`, and `Δ_g(ρ²) ≥ -C R⁻²`, the product rule and Kato inequality give
   `Δ_g(ρ² S) ≥ -9 C R⁻² S`.
4. Q2 (`Ric_g = -g + h`, `gHat` flat): for any smooth Hermitian `(1,1)`-tensor `h` with
   `Ric_g = -g + h`, `Δ_g Ψ = -∇(h g⁻¹)`, and if `0 ≤ h ≤ Λ g` as Hermitian forms at `z`
   (without any diagonal coordinate assumption), then `ricciTerms ≥ -(1 + Λ) S` and
   `Δ_g S ≥ |∇̄ Ψ|_g² + |∇ Ψ|_g² - (2 + Λ) S - |∇(h g⁻¹)|_g²`.
5. Q2 sharpness: for every `n ≥ 2` and `C₁ : ℝ`, there exist an open neighborhood `U ⊆ ℂⁿ`
   of `0` and smooth Kähler metrics `g, gHat` on `U` with `gHat` flat such that
   `h(0) = Ric_g(0) + g(0)` is positive definite, `S(0) > 0`, and `ricciTerms(0) < -C₁ S(0)`.
-/

namespace OMA.S_mo_328246_c2

noncomputable section

/-- Holomorphic Wirtinger partial derivative `∂_j f = ½ (∂_{x_j} f - i ∂_{y_j} f)`. -/
def dHol {n : ℕ} (j : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ((1 : ℂ) / 2) *
    (fderiv ℝ f z (Pi.single j (1 : ℂ)) - Complex.I * fderiv ℝ f z (Pi.single j Complex.I))

/-- Antiholomorphic Wirtinger partial derivative `∂_{j̄} f = ½ (∂_{x_j} f + i ∂_{y_j} f)`. -/
def dBar {n : ℕ} (j : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ((1 : ℂ) / 2) *
    (fderiv ℝ f z (Pi.single j (1 : ℂ)) + Complex.I * fderiv ℝ f z (Pi.single j Complex.I))

/-- A Hermitian positive-definite complex matrix `A`: `Aᴴ = A` and `Re (v* A v) > 0` for `v ≠ 0`. -/
def IsPosDefHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (A.mulVec v)).re

/-- A `C⁴` Kähler metric `g_{i j̄}` on an open coordinate chart `U ⊆ ℂⁿ`:
Hermitian positive definite at every point and satisfying the Kähler closedness condition
`∂_k g_{i j̄} = ∂_i g_{k j̄}`. -/
def IsKahlerMetric {n : ℕ} (U : Set (Fin n → ℂ))
    (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsOpen U ∧
  (∀ i j, ContDiffOn ℝ 4 (fun z => g z i j) U) ∧
  (∀ z ∈ U, IsPosDefHermitian (g z)) ∧
  (∀ z ∈ U, ∀ k i j, dHol k (fun w => g w i j) z = dHol i (fun w => g w k j) z)

/-- Type `(1,2)` complex tensor field components `T_{ip}^k`. -/
abbrev Tensor12 (n : ℕ) := Fin n → Fin n → Fin n → ℂ

/-- Christoffel symbols `Γ_{ij}^k = g^{l̄ k} ∂_i g_{j l̄}` of a Kähler metric `g`. -/
def christoffel {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (i j k : Fin n) : ℂ :=
  ∑ l : Fin n, (g z)⁻¹ l k * dHol i (fun w => g w j l) z

/-- Kähler Riemann curvature tensor `R_{i j̄ p}^k = -∂_{j̄} Γ_{ip}^k`. -/
def riemannCurv {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (i j p k : Fin n) : ℂ :=
  -dBar j (fun w => christoffel g w i p k) z

/-- Kähler Ricci curvature tensor `R_{i j̄} = ∑_k R_{i j̄ k}^k`. -/
def ricciCurv {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ∑ k : Fin n, riemannCurv g z i j k k

/-- Raised Ricci endomorphism `R_p^k = g^{l̄ k} R_{p l̄} = (Ric_g * g⁻¹)_{p k}`. -/
def ricciEndo {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ricciCurv g z * (g z)⁻¹

/-- Difference tensor `Ψ_{ip}^k = Γ_{ip}^k - Γ̂_{ip}^k`. -/
def psiTensor {n : ℕ} (g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) : Tensor12 n :=
  fun i p k => christoffel g z i p k - christoffel gHat z i p k

/-- Holomorphic covariant derivative `∇_α T_{ip}^k` of a pure `(1,2)`-tensor field. -/
def covHol12 {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (T : (Fin n → ℂ) → Tensor12 n) (z : Fin n → ℂ) (α i p k : Fin n) : ℂ :=
  dHol α (fun w => T w i p k) z
    + ∑ m : Fin n, christoffel g z α m k * T z i p m
    - ∑ m : Fin n, christoffel g z α i m * T z m p k
    - ∑ m : Fin n, christoffel g z α p m * T z i m k

/-- Antiholomorphic covariant derivative `∇_{β̄} T_{ip}^k = ∂_{β̄} T_{ip}^k` of a pure `(1,2)`-tensor. -/
def covBar12 {n : ℕ} (T : (Fin n → ℂ) → Tensor12 n)
    (z : Fin n → ℂ) (β i p k : Fin n) : ℂ :=
  dBar β (fun w => T w i p k) z

/-- Holomorphic covariant derivative `∇_i E_p^k` of a `(1,1)`-endomorphism field `E`. -/
def covHolEndo {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (E : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) : Tensor12 n :=
  fun i p k =>
    dHol i (fun w => E w p k) z
      + ∑ m : Fin n, christoffel g z i m k * E z p m
      - ∑ m : Fin n, christoffel g z i p m * E z m k

/-- Rough Kähler Laplacian `Δ_g T_{ip}^k = g^{β̄ α} ∇_α ∇_{β̄} T_{ip}^k` on `(1,2)`-tensors. -/
def lapTensor12 {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (T : (Fin n → ℂ) → Tensor12 n) (z : Fin n → ℂ) : Tensor12 n :=
  fun i p k =>
    ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α * covHol12 g (fun w => covBar12 T w β) z α i p k

/-- Hermitian inner product `⟨A, B⟩_g = g^{j̄ i} g^{q̄ p} g_{k l̄} A_{ip}^k conj(B_{jq}^l)`. -/
def tensorInner {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℂ) (A B : Tensor12 n) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    gInv j i * gInv q p * g k l * A i p k * starRingEnd ℂ (B j q l)

/-- Squared norm `|A|_g² = Re ⟨A, A⟩_g` of a `(1,2)`-tensor. -/
def tensorNormSq {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℂ) (A : Tensor12 n) : ℝ :=
  (tensorInner g gInv A A).re

/-- Calabi `C³` scalar quantity `S(z) = |Ψ(z)|_g²`. -/
def calabiS {n : ℕ} (g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) : ℝ :=
  tensorNormSq (g z) (g z)⁻¹ (psiTensor g gHat z)

/-- Squared norm `|∇ Ψ|_g²` of the holomorphic covariant derivative of `Ψ`. -/
def normGradPsiSq {n : ℕ} (g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) : ℝ :=
  (∑ α : Fin n, ∑ β : Fin n,
    (g z)⁻¹ β α *
      tensorInner (g z) (g z)⁻¹
        (covHol12 g (psiTensor g gHat) z α)
        (covHol12 g (psiTensor g gHat) z β)).re

/-- Squared norm `|∇̄ Ψ|_g²` of the antiholomorphic covariant derivative of `Ψ`. -/
def normBarGradPsiSq {n : ℕ} (g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) : ℝ :=
  (∑ α : Fin n, ∑ β : Fin n,
    (g z)⁻¹ β α *
      tensorInner (g z) (g z)⁻¹
        (covBar12 (psiTensor g gHat) z β)
        (covBar12 (psiTensor g gHat) z α)).re

/-- Twice-raised Ricci tensor `R^{j̄ i} = g^{j̄ a} R_{a b̄} g^{b̄ i}` in matrix form. -/
def raiseRicci {n : ℕ} (gInv Ric : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  gInv * Ric * gInv

/-- The three Ricci curvature terms in the Calabi `C³` Bochner formula for `Δ_g S`. -/
def ricciTerms {n : ℕ} (g gInv Ric : Matrix (Fin n) (Fin n) ℂ) (Ψ : Tensor12 n) : ℝ :=
  ((∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      raiseRicci gInv Ric j i * gInv q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) +
   (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      gInv j i * raiseRicci gInv Ric q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) -
   (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      gInv j i * gInv q p * Ric k l * Ψ i p k * starRingEnd ℂ (Ψ j q l))).re

/-- Complex Kähler Laplacian `Δ_g f = Re (g^{β̄ α} ∂_α ∂_{β̄} f)` of a real-valued function. -/
def lapReal {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ :=
  (∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α * dHol α (dBar β (fun w => (f w : ℂ))) z).re

/-- Squared Kähler gradient norm `|∇ ρ|_g² = Re (g^{β̄ α} ∂_α ρ ∂_{β̄} ρ)` of a real function. -/
def gradNormSq {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ :=
  (∑ α : Fin n, ∑ β : Fin n,
    (g z)⁻¹ β α * dHol α (fun w => (ρ w : ℂ)) z * dBar β (fun w => (ρ w : ℂ)) z).re

/-- Hermitian form inequality `0 ≤ h ≤ Λ g` at a point. -/
def HermitianBounded {n : ℕ} (g h : Matrix (Fin n) (Fin n) ℂ) (Λ : ℝ) : Prop :=
  h.IsHermitian ∧
  ∀ v : Fin n → ℂ,
    0 ≤ (dotProduct (star v) (h.mulVec v)).re ∧
    (dotProduct (star v) (h.mulVec v)).re ≤ Λ * (dotProduct (star v) (g.mulVec v)).re

theorem main :
    (∀ (n : ℕ) (U : Set (Fin n → ℂ))
      (g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ),
      IsKahlerMetric U g → IsKahlerMetric U gHat →
      ∀ z ∈ U,
        (∀ i p k,
          psiTensor g gHat z i p k =
            ∑ l : Fin n, (g z)⁻¹ l k *
              (dHol i (fun w => g w p l) z - ∑ m : Fin n, christoffel gHat z i p m * g z m l)) ∧
        lapReal g (calabiS g gHat) z =
          2 * (tensorInner (g z) (g z)⁻¹
                (lapTensor12 g (psiTensor g gHat) z) (psiTensor g gHat z)).re
          + normBarGradPsiSq g gHat z
          + normGradPsiSq g gHat z
          + ricciTerms (g z) (g z)⁻¹ (ricciCurv g z) (psiTensor g gHat z) ∧
        (∀ i p k,
          lapTensor12 g (psiTensor g gHat) z i p k =
            -covHolEndo g (ricciEndo g) z i p k +
              ∑ α : Fin n, ∑ β : Fin n, (g z)⁻¹ β α *
                covHol12 g (fun w i' p' k' => riemannCurv gHat w i' β p' k') z α i p k) ∧
        ((∃ lam : ℂ, ∀ w ∈ U, ricciCurv g w = lam • g w) →
         (∀ w ∈ U, ∀ i j p k, riemannCurv gHat w i j p k = 0) →
         (∀ i p k, lapTensor12 g (psiTensor g gHat) z i p k = 0) ∧
         2 * (tensorInner (g z) (g z)⁻¹
                (lapTensor12 g (psiTensor g gHat) z) (psiTensor g gHat z)).re = 0) ∧
        ((∀ w ∈ U, ricciCurv g w = 0) →
         (∀ w ∈ U, ∀ i j p k, riemannCurv gHat w i j p k = 0) →
         lapReal g (calabiS g gHat) z =
           normBarGradPsiSq g gHat z + normGradPsiSq g gHat z)) ∧
    (∃ (g gHat : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ) (z₀ : Fin 1 → ℂ),
      IsKahlerMetric Set.univ g ∧
      IsKahlerMetric Set.univ gHat ∧
      (∀ z, ricciCurv g z = 0) ∧
      2 * (tensorInner (g z₀) (g z₀)⁻¹
            (lapTensor12 g (psiTensor g gHat) z₀) (psiTensor g gHat z₀)).re ≠ 0) ∧
    (∀ (n : ℕ) (U : Set (Fin n → ℂ))
      (g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
      (ρ : (Fin n → ℂ) → ℝ) (C R : ℝ),
      IsKahlerMetric U g → IsKahlerMetric U gHat →
      (∀ w ∈ U, ricciCurv g w = 0) →
      (∀ w ∈ U, ∀ i j p k, riemannCurv gHat w i j p k = 0) →
      ContDiffOn ℝ 2 ρ U →
      0 ≤ C → 0 < R →
      ∀ z ∈ U,
        gradNormSq g ρ z ≤ C * R⁻¹ ^ 2 →
        lapReal g (fun w => (ρ w) ^ 2) z ≥ -C * R⁻¹ ^ 2 →
        lapReal g (fun w => (ρ w) ^ 2 * calabiS g gHat w) z ≥
          -(9 * C) * R⁻¹ ^ 2 * calabiS g gHat z) ∧
    (∀ (n : ℕ) (U : Set (Fin n → ℂ))
      (g gHat h : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Λ : ℝ),
      IsKahlerMetric U g → IsKahlerMetric U gHat →
      (∀ w ∈ U, ∀ i j p k, riemannCurv gHat w i j p k = 0) →
      (∀ w ∈ U, ricciCurv g w = -g w + h w) →
      ∀ z ∈ U,
        (∀ i p k,
          lapTensor12 g (psiTensor g gHat) z i p k =
            -covHolEndo g (fun w => h w * (g w)⁻¹) z i p k) ∧
        (HermitianBounded (g z) (h z) Λ →
          ricciTerms (g z) (g z)⁻¹ (ricciCurv g z) (psiTensor g gHat z) ≥
            -(1 + Λ) * calabiS g gHat z ∧
          lapReal g (calabiS g gHat) z ≥
            normBarGradPsiSq g gHat z + normGradPsiSq g gHat z
              - (2 + Λ) * calabiS g gHat z
              - tensorNormSq (g z) (g z)⁻¹ (covHolEndo g (fun w => h w * (g w)⁻¹) z))) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ C₁ : ℝ,
      ∃ (U : Set (Fin n → ℂ)) (g gHat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ),
        (0 : Fin n → ℂ) ∈ U ∧
        IsKahlerMetric U g ∧
        IsKahlerMetric U gHat ∧
        (∀ w ∈ U, ∀ i j p k, riemannCurv gHat w i j p k = 0) ∧
        IsPosDefHermitian (ricciCurv g 0 + g 0) ∧
        0 < calabiS g gHat 0 ∧
        ricciTerms (g 0) (g 0)⁻¹ (ricciCurv g 0) (psiTensor g gHat 0) <
          -C₁ * calabiS g gHat 0) := by
  sorry

end

end OMA.S_mo_328246_c2
