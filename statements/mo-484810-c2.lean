-- corrects: mo-484810
import Mathlib

/-!
MathOverflow 484810。结论适用于包含原始形式在内的归一化尖点 Hecke 特征形式，
无需假设层数最小。在坏素数处保留对称幂的完整局部级数（允许为 1），
不将好素数处的公式套用于分歧情形。
-/

noncomputable section
namespace OMA.S_mo_484810_c2

open ArithmeticFunction CongruenceSubgroup MatrixGroups

/-- 经典归一化下的 Fourier 系数和好素数处有序的 Hecke 根。
当素数整除层数时，Hecke 关系包含 U_p 关系。 -/
structure HeckeData (N k : ℕ) where
  level_pos : 0 < N
  weight_pos : 0 < k
  f : CuspForm (Gamma1 N) k
  χ : DirichletCharacter ℂ N
  normalized : (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1
  hecke : ∀ (p : Nat.Primes) (n : ℕ), 0 < n →
    let a := UpperHalfPlane.qExpansion 1 f
    a.coeff (p.val * n) = a.coeff p.val * a.coeff n -
      if p.val ∣ n then χ p.val * (p.val : ℂ) ^ (k - 1) * a.coeff (n / p.val) else 0
  α : Nat.Primes → ℂ
  β : Nat.Primes → ℂ
  trace_eq : ∀ p : Nat.Primes, ¬ p.val ∣ N →
    α p + β p = (UpperHalfPlane.qExpansion 1 f).coeff p.val
  det_eq : ∀ p : Nat.Primes, ¬ p.val ∣ N →
    α p * β p = χ p.val * (p.val : ℂ) ^ (k - 1)

abbrev SeriesFamily := Nat.Primes → PowerSeries ℂ

def coefficients (A : SeriesFamily) : ArithmeticFunction ℂ :=
  eulerProduct fun p : Nat.Primes => ofPowerSeries p.val (A p)

def geometric (z : ℂ) : PowerSeries ℂ := PowerSeries.mk (fun m => z ^ m)

variable {N k : ℕ} (F : HeckeData N k) (r : ℕ)
  (w : Nat.Primes → ℂ) (bad : SeriesFamily)

/-- w = 1 为经典归一化，w(p) = p^(-(k-1)/2) 为酉归一化。 -/
def symLocal (p : Nat.Primes) : PowerSeries ℂ :=
  if p.val ∣ N then bad p else
    ∏ j ∈ Finset.range (r + 1),
      geometric ((w p * F.α p) ^ (r - j) * (w p * F.β p) ^ j)

def firstLocal (p : Nat.Primes) : PowerSeries ℂ :=
  if p.val ∣ N then 1 else
    geometric ((w p * ((UpperHalfPlane.qExpansion 1 F.f).coeff p.val - F.β p)) ^ r)

def restLocal (p : Nat.Primes) : PowerSeries ℂ :=
  if p.val ∣ N then bad p else
    ∏ i ∈ Finset.range r,
      geometric ((w p * F.α p) ^ (r - (i + 1)) * (w p * F.β p) ^ (i + 1))

/-- 在好素数处拆出第一个根的 r 次幂对应的因子，
给出完整对称幂系数函数的两个显式积性卷积因子。 -/
theorem main : ∀ (N k r : ℕ) (F : HeckeData N k) (w : Nat.Primes → ℂ)
    (bad : SeriesFamily) (hb : ∀ p : Nat.Primes, p.val ∣ N → (bad p).constantCoeff = 1),
    let g := coefficients (firstLocal F r w)
    let h := coefficients (restLocal F r w bad)
    g.IsMultiplicative ∧ h.IsMultiplicative ∧
      coefficients (symLocal F r w bad) = g * h := by sorry

end OMA.S_mo_484810_c2
