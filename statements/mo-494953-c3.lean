-- corrects: mo-494953-c2
import Mathlib

/-!
Explicit analytical solution of the two-point boundary value problem for Jacobi
fields on the real Grassmannian Gr(k, k + q), MathOverflow 494953:
https://mathoverflow.net/questions/494953/two-point-boundary-problem-for-jacobi-fields-on-the-grassmann-manifold

The orthogonal-projector model of Gr(k, k + q) and the parallel-frame Jacobi
equation (`Rect`, `Ambient`, `Phase`, `frame`, `geodesic`, `field`, `curvature`,
`Jacobi`, `generator`, `opExp`, `flow`, `endpoint`) are reused from
`mo-494953-c2`.

What was missing in `mo-494953-c2`:
`mo-494953-c2` proved only abstract existence and uniqueness by reducing the
boundary value problem to the uncomputed operator exponential `opExp (t • generator A)`
and the abstract inverse `(endpoint A).inverse`. The MathOverflow question asks
for an explicit analytical computation of the two-point Jacobi field `J(t)`, the
initial covariant derivative `DₜJ(0)`, and the inversion of the differential of
the exponential map on the Grassmann manifold.

How `mo-494953-c3` fixes this:
1. Proves that every horizontal velocity `A : Rect k q` admits a singular value
   decomposition `A = U * diagRect σ * Vᵀ` with orthogonal `U`, `V` and
   nonnegative singular values `σ : Fin (min k q) → ℝ`.
2. For any SVD `A = U * diagRect σ * Vᵀ`, diagonalizes the curvature operator
   `curvature A` into elementary eigenmodes in SVD coordinates:
   - diagonal entries (`i = j < min k q`) with eigenfrequency `0`,
   - symmetric and skew-symmetric off-diagonal pairs in the top
     `min k q × min k q` block with eigenfrequencies `σ i - σ j` and `σ i + σ j`,
   - remaining rectangular entries (when `k ≠ q`) with eigenfrequencies `σ i`.
3. Gives explicit closed-form `sin`/`cos` formulas (without `exp` or `.inverse`)
   for the parallel frame `frameClosed`, the initial-value propagator `ivpClosed`
   (computing `flow A t (u, w)`), the exponential differential `endpoint A`, its
   explicit inverse `invEndpoint`, the initial covariant derivative `bvpInitDeriv`,
   and the full two-point Jacobi field `bvpClosed` along `geodesic Q A t`.
4. Proves the exact spectral characterization of non-conjugacy: absence of a
   nonzero Jacobi field vanishing at `0` and `1` (equivalently, invertibility of
   `endpoint A`) holds if and only if `NonConjugateSpectrum k q σ`, i.e., no
   nonzero eigenfrequency is a nonzero integer multiple of `π`.
-/
namespace OMA.S_mo_494953_c3
noncomputable section
open Matrix NormedSpace
open scoped Matrix.Norms.Elementwise

abbrev Rect (k q : ℕ) := Matrix (Fin q) (Fin k) ℝ
abbrev Ambient (k q : ℕ) := Matrix (Fin k ⊕ Fin q) (Fin k ⊕ Fin q) ℝ
abbrev Phase (k q : ℕ) := Rect k q × Rect k q
variable {k q : ℕ}

def frame (Q : Ambient k q) (A : Rect k q) (t : ℝ) : Ambient k q :=
  Q * exp (t • (fromBlocks 0 (-Aᵀ) A 0 : Ambient k q))

def geodesic (Q : Ambient k q) (A : Rect k q) (t : ℝ) : Ambient k q :=
  frame Q A t * fromBlocks 1 0 0 0 * (frame Q A t)ᵀ

def field (Q : Ambient k q) (A : Rect k q) (t : ℝ) (X : Rect k q) : Ambient k q :=
  frame Q A t * fromBlocks 0 Xᵀ X 0 * (frame Q A t)ᵀ

def curvature (A X : Rect k q) : Rect k q :=
  X * Aᵀ * A + A * Aᵀ * X - (A * Xᵀ * A + A * Xᵀ * A)

/-- The Grassmann Jacobi equation in parallel coordinates. -/
def Jacobi (A : Rect k q) (Z : ℝ → Phase k q) : Prop :=
  ∀ t, HasDerivAt Z ((Z t).2, -curvature A (Z t).1) t

def generator (A : Rect k q) : Phase k q →L[ℝ] Phase k q :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.2, -curvature A z.1)
    map_add' := by
      intro x y
      simp [curvature, Matrix.add_mul, Matrix.mul_add]
      abel
    map_smul' := by
      intro c x
      simp [curvature, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub] }

def opExp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) :
    E →L[ℝ] E := exp T

def flow (A : Rect k q) (t : ℝ) : Phase k q →L[ℝ] Phase k q :=
  opExp (t • generator A)

def endpoint (A : Rect k q) : Rect k q →L[ℝ] Rect k q :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((flow A 1).comp (ContinuousLinearMap.inr ℝ _ _))

/-- Rectangular diagonal matrix with entries `σ i` on `i = j < min k q` and `0` elsewhere. -/
def diagRect (σ : Fin (min k q) → ℝ) : Rect k q :=
  Matrix.of fun i j =>
    if h : i.1 = j.1 then
      σ ⟨i.1, Nat.lt_min.mpr ⟨h ▸ j.isLt, i.isLt⟩⟩
    else 0

/-- Diagonal cosine block of size `n` with `cos (σ i * t)` on the first `min k q` entries
    and `1` on any remaining entries. -/
def cosBlock (n : ℕ) (σ : Fin (min k q) → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i =>
    if h : i.1 < min k q then Real.cos (σ ⟨i.1, h⟩ * t) else 1

/-- Explicit closed-form parallel frame along the geodesic for `A = U * diagRect σ * Vᵀ`. -/
def frameClosed (Q : Ambient k q) (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (t : ℝ) : Ambient k q :=
  let Ck := cosBlock k σ t
  let Cq := cosBlock q σ t
  let S : Rect k q := diagRect (fun i => Real.sin (σ i * t))
  Q * fromBlocks V 0 0 U * fromBlocks Ck (-Sᵀ) S Cq * fromBlocks Vᵀ 0 0 Uᵀ

/-- Spectral action of an even frequency multiplier `f` in SVD coordinates. -/
def spectralDiag (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) (X : Rect k q) : Rect k q :=
  Matrix.of fun i j =>
    if hi : i.1 < min k q then
      if hj : j.1 < min k q then
        let si := σ ⟨i.1, hi⟩
        let sj := σ ⟨j.1, hj⟩
        let xij := X i j
        let xji := X ⟨j.1, lt_of_lt_of_le hj (Nat.min_le_right k q)⟩
                     ⟨i.1, lt_of_lt_of_le hi (Nat.min_le_left k q)⟩
        f (si - sj) * ((xij + xji) / 2) + f (si + sj) * ((xij - xji) / 2)
      else
        f (σ ⟨i.1, hi⟩) * X i j
    else
      if hj : j.1 < min k q then
        f (σ ⟨j.1, hj⟩) * X i j
      else
        0

/-- Spectral functional calculus of the curvature operator `curvature A` for `A = U * diagRect σ * Vᵀ`. -/
def spectralApply (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) (X : Rect k q) : Rect k q :=
  U * spectralDiag σ f (Uᵀ * X * V) * Vᵀ

/-- Exact spectral non-conjugacy criterion for `γ(0)` and `γ(1)`. -/
def NonConjugateSpectrum (k q : ℕ) (σ : Fin (min k q) → ℝ) : Prop :=
  (∀ i j : Fin (min k q), i < j →
    (σ i - σ j ≠ 0 → Real.sin (σ i - σ j) ≠ 0) ∧
    (σ i + σ j ≠ 0 → Real.sin (σ i + σ j) ≠ 0)) ∧
  (k ≠ q → ∀ i : Fin (min k q), σ i ≠ 0 → Real.sin (σ i) ≠ 0)

def cMode (t ω : ℝ) : ℝ := Real.cos (ω * t)
def dcMode (t ω : ℝ) : ℝ := -ω * Real.sin (ω * t)
def sMode (t ω : ℝ) : ℝ := if ω = 0 then t else Real.sin (ω * t) / ω
def invSinc (ω : ℝ) : ℝ := if ω = 0 then 1 else ω / Real.sin ω
def bvpKernel (t ω : ℝ) : ℝ := if ω = 0 then t else Real.sin (ω * t) / Real.sin ω
def bvpKernelDeriv (t ω : ℝ) : ℝ := if ω = 0 then 1 else ω * Real.cos (ω * t) / Real.sin ω

/-- Explicit closed-form initial-value propagator `(J(t), DₜJ(t))` in parallel coordinates. -/
def ivpClosed (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (u w : Rect k q) (t : ℝ) : Phase k q :=
  (spectralApply U V σ (cMode t) u + spectralApply U V σ (sMode t) w,
   spectralApply U V σ (dcMode t) u + spectralApply U V σ (cMode t) w)

/-- Explicit closed-form inverse of the exponential differential `endpoint A`. -/
def invEndpoint (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (Y : Rect k q) : Rect k q :=
  spectralApply U V σ invSinc Y

/-- Explicit closed-form initial covariant derivative `DₜJ(0)` for boundary values `u, v`. -/
def bvpInitDeriv (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (u v : Rect k q) : Rect k q :=
  invEndpoint U V σ (v - spectralApply U V σ (cMode 1) u)

/-- Explicit closed-form two-point Jacobi field `(J(t), DₜJ(t))` in parallel coordinates
    for boundary values `J(0) = u`, `J(1) = v`. -/
def bvpClosed (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (u v : Rect k q) (t : ℝ) : Phase k q :=
  (spectralApply U V σ (bvpKernel (1 - t)) u + spectralApply U V σ (bvpKernel t) v,
   -spectralApply U V σ (bvpKernelDeriv (1 - t)) u +
     spectralApply U V σ (bvpKernelDeriv t) v)

theorem main : ∀ (k q : ℕ) (Q : Ambient k q) (A : Rect k q), Qᵀ * Q = 1 →
    (∃ (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
       (σ : Fin (min k q) → ℝ),
       Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧ A = U * diagRect σ * Vᵀ) ∧
    (∀ (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
       (σ : Fin (min k q) → ℝ),
       Uᵀ * U = 1 → Vᵀ * V = 1 → A = U * diagRect σ * Vᵀ →
       (∀ t, frame Q A t = frameClosed Q U V σ t) ∧
       (∀ t u w, flow A t (u, w) = ivpClosed U V σ u w t) ∧
       (∀ w, endpoint A w = spectralApply U V σ (sMode 1) w) ∧
       ((∀ Z, Jacobi A Z → (Z 0).1 = 0 → (Z 1).1 = 0 → Z = 0) ↔
         NonConjugateSpectrum k q σ) ∧
       ((endpoint A).IsInvertible ↔ NonConjugateSpectrum k q σ) ∧
       (NonConjugateSpectrum k q σ →
         (∀ y, endpoint A (invEndpoint U V σ y) = y) ∧
         (∀ x, invEndpoint U V σ (endpoint A x) = x) ∧
         ∀ u v : Rect k q,
           let w := bvpInitDeriv U V σ u v
           let Z := bvpClosed U V σ u v
           w = (endpoint A).inverse (v - (flow A 1 (u, 0)).1) ∧
           Jacobi A Z ∧
           Z 0 = (u, w) ∧
           (Z 1).1 = v ∧
           (∀ t, Z t = flow A t (u, w)) ∧
           (∀ t, let P := geodesic Q A t
                 let J := field Q A t (Z t).1
                 Pᵀ = P ∧ P * P = P ∧ Matrix.trace P = (k : ℝ) ∧
                 Jᵀ = J ∧ P * J + J * P = J) ∧
           ∀ Y, Jacobi A Y → (Y 0).1 = u → (Y 1).1 = v → Y = Z)) := by sorry

end
end OMA.S_mo_494953_c3
