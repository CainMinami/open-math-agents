-- corrects: mo-320464
import Mathlib

/-!
# 多元不可约整系数多项式在立方体内的最多整点零点数

原题 https://mathoverflow.net/questions/320464 。按提问者在评论中的确认，
取闭立方体 [-ℓ,ℓ]ⁿ。给出一个有限枚举公式，适用于任意维数和次数。
用 Kronecker 代换后的次数与系数绝对值之和界定因子的搜索范围，
因此公式只需检验有限多个乘法等式。另给出无需枚举的 Schwartz–Zippel 上界。
-/

namespace OMA.S_mo_320464_c2

open MvPolynomial
noncomputable section

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ

def admissible {n : ℕ} (B d D : ℕ) (p : Poly n) : Prop :=
  (∀ e, (coeff e p).natAbs ≤ B) ∧ (∀ i, degreeOf i p ≤ d) ∧
    p.totalDegree = D ∧ Irreducible p

def rootCount {n : ℕ} (ℓ : ℕ) (p : Poly n) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).filter
    fun x => eval x p = 0).card

def exponents (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => d)

def box (n B d : ℕ) : Finset (Poly n) :=
  (Fintype.piFinset fun _ : ↥(exponents n d) => Finset.Icc (-(B : ℤ)) (B : ℤ)).image
    fun a => ∑ e : ↥(exponents n d), monomial e.val (a e)

/-- 以 d+2 为基数，把各变量的指数编码在同一个自然数中。 -/
def pack (n d : ℕ) : Poly n →+* Polynomial ℤ :=
  eval₂Hom Polynomial.C fun i => Polynomial.X ^ ((d + 2) ^ i.val)

def factorBound {n : ℕ} (d : ℕ) (p : Poly n) : ℕ :=
  let q := pack n d p
  2 ^ q.natDegree * ∑ j ∈ q.support, (q.coeff j).natAbs

/-- 从系数表中剔除零、单位以及可分解成两个非单位的多项式。 -/
def candidates (n B d D : ℕ) : Finset (Poly n) :=
  (box n B d).filter fun p =>
    p.totalDegree = D ∧ p ≠ 0 ∧ p ≠ 1 ∧ p ≠ -1 ∧
    (let fs := box n (factorBound d p) d
     ((fs.product fs).filter fun z =>
       p = z.1 * z.2 ∧ z.1 ≠ 1 ∧ z.1 ≠ -1 ∧ z.2 ≠ 1 ∧ z.2 ≠ -1) = ∅)

def answer (n B d D ℓ : ℕ) : ℕ :=
  (candidates n B d D).sup (rootCount ℓ)

/-- 枚举精确识别所有合格多项式。有解时给出可达到的最大值，
无合格多项式时空集的上确界约定为零。 -/
theorem main : ∀ n B d D ℓ : ℕ,
    (∀ p : Poly n, p ∈ candidates n B d D ↔ admissible B d D p) ∧
    ((∃ p : Poly n, admissible B d D p) →
      IsGreatest {k : ℕ | ∃ p : Poly n, admissible B d D p ∧ rootCount ℓ p = k}
        (answer n B d D ℓ)) ∧
    answer n B d D ℓ * (2 * ℓ + 1) ≤ D * (2 * ℓ + 1) ^ n := by sorry

end
end OMA.S_mo_320464_c2
