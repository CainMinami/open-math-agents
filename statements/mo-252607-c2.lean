-- corrects: mo-252607
import Mathlib

/-!
# Orlicz psi_1 norm and Bernstein concentration for sub-exponential random vectors

Source: https://mathoverflow.net/questions/252607
MathOverflow 252607 (score 3, 0 answers, 2 comments) asks:
1. Whether a random vector `X` in `R^d` can be defined as sub-exponential via boundedness of
   `sup_{v in S^{d-1}} ||<v, X>||_{psi_1}` (analogous to the sub-Gaussian definition, as in
   Vershynin Section 3.4.4, noted in a score-1 comment).
2. If so, whether one obtains a Bernstein-type concentration inequality analogous to the
   univariate case for independent mean-zero sub-exponential random vectors.

The parent statement `mo-252607` (by @faddat, PR #210536; flagged on 2026-12-13) stated
only the finite-dimensional coordinate union bound `P(exists i, t <= |X_i|) <= d B` with no
Orlicz `psi_1` norm, no sub-exponential definition, and no Bernstein inequality.

This corrected edition preserves the parent coordinate union bound verbatim and states:
1. **Orlicz `psi_1` seminorm and sub-exponential random vectors**: `psi1Norm` and
   `vecPsi1Norm` are genuine seminorms (nonnegative, absolutely homogeneous, subadditive,
   and vanishing precisely on almost-everywhere zero random variables/vectors), with
   `IsSubExpVec` equivalent to coordinate-wise `IsSubExpRV`, plus exponential tail bounds
   `P(|Y| >= t) <= 2 exp(-t / K)` and all-order moment bounds `E[|Y|^k] <= 2 k! K^k`.
2. **Univariate Bernstein inequality** (Vershynin Theorem 2.8.1): for independent mean-zero
   sub-exponential real random variables `Y_1, ..., Y_n` with `psi1Norm mu (Y_i) <= K`,
   the MGF satisfies `E[exp(lambda Y_i)] <= exp(4 lambda^2 K^2)` for `|lambda| <= 1/(2K)`,
   and for all `t >= 0`,
   `P(|sum Y_i| >= t) <= 2 exp(-min(t^2 / (16 n K^2), t / (4 K)))`.
3. **Dimension-free directional Bernstein inequality**: for independent mean-zero
   sub-exponential vectors `X_1, ..., X_n` in `EuclideanSpace R (Fin d)` with
   `vecPsi1Norm mu (X_i) <= K`, every unit vector `v` and every `t >= 0` satisfy
   `P(|<v, sum X_i>| >= t) <= 2 exp(-min(t^2 / (16 n K^2), t / (4 K)))`.
4. **Euclidean-norm Bernstein inequality** (via a `1/2`-net of size at most `5^d`): under
   the same hypotheses, every `t >= 0` satisfies
   `P(||sum X_i|| >= t) <= 2 * 5^d * exp(-min(t^2 / (64 n K^2), t / (8 K)))`.
5. **Parent coordinate union bound verbatim**.

Not covered: sharper dimension dependence exploiting coordinate independence or covariance
matrix `E[X X^T]` (effective-rank / Hanson-Wright / matrix Bernstein refinements).

Parent formalization: @faddat (PR #210536).
Credit: @yhay81
-/

open MeasureTheory ProbabilityTheory Set

namespace OMA.S_mo_252607_c2

/-- Admissible scales for the Orlicz `psi_1` norm: `t > 0` with `E[exp(|Y| / t)] <= 2`. -/
def psi1Set {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ Integrable (fun ω => Real.exp (|Y ω| / t)) μ ∧
    ∫ ω, Real.exp (|Y ω| / t) ∂μ ≤ 2}

/-- The Orlicz `psi_1` (sub-exponential) norm `inf {t > 0 : E[exp(|Y| / t)] <= 2}`. -/
noncomputable def psi1Norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  sInf (psi1Set μ Y)

/-- A real random variable is sub-exponential if it is a.e. measurable and has a finite
admissible `psi_1` scale. -/
def IsSubExpRV {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) : Prop :=
  AEMeasurable Y μ ∧ (psi1Set μ Y).Nonempty

/-- A random vector in `R^d` is sub-exponential if every one-dimensional unit projection is
sub-exponential with uniformly bounded `psi_1` norm (Vershynin Section 3.4.4). -/
def IsSubExpVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → IsSubExpRV μ (fun ω => inner ℝ v (X ω))) ∧
  BddAbove {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
    r = psi1Norm μ (fun ω => inner ℝ v (X ω))}

/-- The vector Orlicz `psi_1` norm `sup_{||v|| = 1} ||<v, X>||_{psi_1}`. -/
noncomputable def vecPsi1Norm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
    r = psi1Norm μ (fun ω => inner ℝ v (X ω))}

theorem main :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      (IsSubExpRV μ (fun _ : Ω => (0 : ℝ)) ∧
       psi1Norm μ (fun _ : Ω => (0 : ℝ)) = 0 ∧
       (∀ Y : Ω → ℝ, IsSubExpRV μ Y →
         0 ≤ psi1Norm μ Y ∧
         (psi1Norm μ Y = 0 ↔ Y =ᵐ[μ] 0) ∧
         (∀ a : ℝ, IsSubExpRV μ (fun ω => a * Y ω) ∧
           psi1Norm μ (fun ω => a * Y ω) = |a| * psi1Norm μ Y) ∧
         Integrable Y μ ∧
         (∀ K : ℝ, 0 < K → psi1Norm μ Y ≤ K →
           (∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |Y ω|} ≤ 2 * Real.exp (-t / K)) ∧
           (∀ k : ℕ, Integrable (fun ω => |Y ω| ^ k) μ ∧
             ∫ ω, |Y ω| ^ k ∂μ ≤ 2 * (k.factorial : ℝ) * K ^ k))) ∧
       (∀ Y Z : Ω → ℝ, IsSubExpRV μ Y → IsSubExpRV μ Z →
         IsSubExpRV μ (fun ω => Y ω + Z ω) ∧
         psi1Norm μ (fun ω => Y ω + Z ω) ≤ psi1Norm μ Y + psi1Norm μ Z)) ∧
      (∀ (d : ℕ),
        IsSubExpVec μ (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin d))) ∧
        vecPsi1Norm μ (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin d))) = 0 ∧
        (∀ X : Ω → EuclideanSpace ℝ (Fin d),
          (IsSubExpVec μ X ↔ ∀ i : Fin d, IsSubExpRV μ (fun ω => X ω i)) ∧
          (IsSubExpVec μ X →
            0 ≤ vecPsi1Norm μ X ∧
            (vecPsi1Norm μ X = 0 ↔ X =ᵐ[μ] 0) ∧
            (∀ a : ℝ, IsSubExpVec μ (fun ω => a • X ω) ∧
              vecPsi1Norm μ (fun ω => a • X ω) = |a| * vecPsi1Norm μ X))) ∧
        (∀ X Y : Ω → EuclideanSpace ℝ (Fin d), IsSubExpVec μ X → IsSubExpVec μ Y →
          IsSubExpVec μ (fun ω => X ω + Y ω) ∧
          vecPsi1Norm μ (fun ω => X ω + Y ω) ≤ vecPsi1Norm μ X + vecPsi1Norm μ Y))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (Y : Fin n → Ω → ℝ) (K : ℝ),
      0 < K →
      iIndepFun Y μ →
      (∀ i : Fin n, IsSubExpRV μ (Y i) ∧ ∫ ω, Y i ω ∂μ = 0 ∧ psi1Norm μ (Y i) ≤ K) →
      (∀ i : Fin n, ∀ lam : ℝ, |lam| ≤ 1 / (2 * K) →
        Integrable (fun ω => Real.exp (lam * Y i ω)) μ ∧
        ∫ ω, Real.exp (lam * Y i ω) ∂μ ≤ Real.exp (4 * lam ^ 2 * K ^ 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |∑ i : Fin n, Y i ω|} ≤
          2 * Real.exp (-min (t ^ 2 / (16 * (n : ℝ) * K ^ 2)) (t / (4 * K))))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (d n : ℕ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (K : ℝ),
      0 < K →
      iIndepFun X μ →
      (∀ i : Fin n, IsSubExpVec μ (X i) ∧
        (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → ∫ ω, inner ℝ v (X i ω) ∂μ = 0) ∧
        vecPsi1Norm μ (X i) ≤ K) →
      (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |inner ℝ v (∑ i : Fin n, X i ω)|} ≤
          2 * Real.exp (-min (t ^ 2 / (16 * (n : ℝ) * K ^ 2)) (t / (4 * K))))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (d n : ℕ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (K : ℝ),
      0 < K →
      iIndepFun X μ →
      (∀ i : Fin n, IsSubExpVec μ (X i) ∧
        (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → ∫ ω, inner ℝ v (X i ω) ∂μ = 0) ∧
        vecPsi1Norm μ (X i) ≤ K) →
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ ‖∑ i : Fin n, X i ω‖} ≤
          2 * (5 : ℝ) ^ d *
            Real.exp (-min (t ^ 2 / (64 * (n : ℝ) * K ^ 2)) (t / (8 * K)))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (d : ℕ) (X : Fin d → Ω → ℝ) (t B : ℝ),
      (∀ i, μ.real {ω | t ≤ |X i ω|} ≤ B) →
      μ.real {ω | ∃ i, t ≤ |X i ω|} ≤ (d : ℝ) * B) := by
  sorry

end OMA.S_mo_252607_c2
