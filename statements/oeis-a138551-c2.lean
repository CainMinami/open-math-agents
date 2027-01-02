-- corrects: oeis-a138551
import Mathlib

/-!
OEIS A138551, https://oeis.org/A138551

以亏格三曲线在好素数处的 ζ 数据为输入。曲线族及其“几乎所有”滤子
由调用者给定，因而结论也适用于按高度计数的密度一滤子。
广义 Sato–Tate 假设采用特征多项式系数空间上的推前分布表述。
-/
namespace OMA.S_oeis_a138551_c2

open Filter MeasureTheory
open scoped Matrix
noncomputable section

abbrev Mat := Matrix (Fin 6) (Fin 6) ℂ

def J : Mat := fun i j =>
  if i.val + 3 = j.val then 1 else if j.val + 3 = i.val then -1 else 0

abbrev USp6 := {A : Mat // Aᴴ * A = 1 ∧ Aᵀ * J * A = J}

local instance : MeasurableSpace Mat := borel Mat

def HaarLaw (μ : Measure USp6) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ B : USp6,
    Measure.map (fun A : USp6 => B.val * A.val) μ =
      Measure.map (fun A : USp6 => A.val) μ

/-- 对数求导 ζ(T) = L(T)/((1-T)(1-pT)) 得到的逐项恒等式。
points p r 表示曲线在 F_(p^r) 上的点数。 -/
structure GenusThreeData where
  good : Set ℕ
  cofiniteGood : ∀ᶠ p in atTop, Nat.Prime p → p ∈ good
  points : ℕ → ℕ → ℕ
  L : ℕ → Polynomial ℤ
  constant : ∀ p, Nat.Prime p → p ∈ good → (L p).coeff 0 = 1
  degree : ∀ p, Nat.Prime p → p ∈ good → (L p).natDegree = 6
  zeta : ∀ p, Nat.Prime p → p ∈ good → ∀ r : ℕ, 0 < r →
    (r : ℤ) * (L p).coeff r =
      ∑ i ∈ Finset.range r, (L p).coeff i *
        ((points p (r-i) : ℤ) - 1 - (p : ℤ)^(r-i))

open scoped Classical

def primes (C : GenusThreeData) (N : ℕ) :=
  (Finset.range (N+1)).filter fun p => Nat.Prime p ∧ p ∈ C.good

def avg (C : GenusThreeData) (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ p ∈ primes C N, f p) / ((primes C N).card : ℂ)

abbrev Coeffs := Fin 7 → ℂ

def normalized (C : GenusThreeData) (p : ℕ) : Coeffs :=
  fun i => ((C.L p).coeff i.val : ℂ) / (Real.sqrt p : ℂ)^i.val

def characteristic (A : USp6) : Coeffs :=
  fun i => A.val.charpoly.coeff i.val

def satoTate (μ : Measure USp6) (C : GenusThreeData) : Prop :=
  ∀ F : Coeffs → ℂ, Continuous F →
    Tendsto (avg C fun p => F (normalized C p)) atTop
      (nhds (∫ A : USp6, F (characteristic A) ∂μ))

def a (μ : Measure USp6) (n : ℕ) : ℂ :=
  ∫ A : USp6, (A.val.charpoly.coeff 3)^n ∂μ

theorem main :
    ∀ (μ : Measure USp6), HaarLaw μ →
    ∀ (family : Filter GenusThreeData), family.NeBot →
    (∀ᶠ C in family, satoTate μ C) →
    ∀ᶠ C in family, ∀ n : ℕ,
      Tendsto (avg C fun p =>
        (((C.L p).coeff 3 : ℂ) / (Real.sqrt p : ℂ)^3)^n)
        atTop (nhds (a μ n)) := by sorry

end
end OMA.S_oeis_a138551_c2
