-- corrects: mo-20106
import Mathlib

/-!
# 多组变量的对角不变量与推广 Dickson 代数
https://mathoverflow.net/questions/20106

原题询问两类不变量环的已有计算。这里对任意素数 p、变量组数 k 和每组的
坐标数 n 分别给出计算方法。对称群情形按轨道求和，每个单项式只计一次，
无需除以稳定子的阶。一般线性群情形对所有矩阵代换与恒等映射之差一起做
列消元。两者都在形式多项式环中计算。

可取 s 为某次齐次单项式的全体，或者次数不超过某个界的全部单项式。
下述公式给出线性无关的不变量、系数判据、展开式与乘法规则。只要 s 包含
某个固定的有限集，这些不变量就生成整个代数。这里没有给出有效次数界，
也不主张代数生成集最小。
-/

namespace OMA.S_mo_20106_c2

open MvPolynomial

noncomputable section

abbrev Vars (k n : ℕ) := Fin k × Fin n
abbrev Exps (k n : ℕ) := Vars k n →₀ ℕ
abbrev Pol (p k n : ℕ) := MvPolynomial (Vars k n) (ZMod p)

variable {p k n : ℕ} [Fact p.Prime]

def invariants {G : Type} (ρ : G → Pol p k n →ₐ[ZMod p] Pol p k n) :
    Subalgebra (ZMod p) (Pol p k n) where
  carrier := {f | ∀ g, ρ g f = f}
  algebraMap_mem' r g := (ρ g).commutes r
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  mul_mem' ha hb g := by rw [map_mul, ha g, hb g]

def permSub (p k : ℕ) (σ : Equiv.Perm (Fin n)) : Pol p k n →ₐ[ZMod p] Pol p k n :=
  rename (fun x => (x.1, σ x.2))

def orbit (d : Exps k n) : Finset (Exps k n) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin n) =>
    Finsupp.mapDomain (fun x : Vars k n => (x.1, σ x.2)) d

def orbitSum (p : ℕ) (d : Exps k n) : Pol p k n :=
  ∑ e ∈ orbit d, monomial e 1

abbrev MatGroup (p n : ℕ) := Matrix.GeneralLinearGroup (Fin n) (ZMod p)

/-- 同一个可逆矩阵作用于每一组变量。 -/
def matrixSub (k : ℕ) (g : MatGroup p n) : Pol p k n →ₐ[ZMod p] Pol p k n :=
  aeval fun x : Vars k n => ∑ j : Fin n, C (g j x.2) * X (x.1, j)

def column (p : ℕ) [Fact p.Prime] (d : Exps k n) (g : MatGroup p n) : Pol p k n :=
  matrixSub k g (monomial d 1) - monomial d 1

def reducedMonomial (b : Finset (Exps k n)) (c : Exps k n → Exps k n → ZMod p)
    (i : Exps k n) : Pol p k n :=
  monomial i 1 - ∑ j ∈ b, c i j • monomial j 1

/-- 以 b 中的指标选取主元列，并将其余各列写成主元列的线性组合。 -/
def Pivots (s b : Finset (Exps k n)) (c : Exps k n → Exps k n → ZMod p) : Prop :=
  b ⊆ s ∧ LinearIndepOn (ZMod p) (column (k := k) (n := n) p) b ∧
    ∀ i ∈ s, ∑ j ∈ b, c i j • column p j = column p i

/-- 直接读取指定单项式的系数即可展开。计算乘积时可放大 s，使其包含乘积的支集。 -/
def Table (A : Subalgebra (ZMod p) (Pol p k n)) (s t : Finset (Exps k n))
    (v : Exps k n → Pol p k n) : Prop :=
  (∀ i ∈ t, v i ∈ A) ∧
  (∀ i ∈ t, ∀ j ∈ t, coeff j (v i) = if i = j then 1 else 0) ∧
  (∀ f : Pol p k n, f.support ⊆ s →
    (f ∈ A ↔ f = ∑ i ∈ t, coeff i f • v i)) ∧
  (∀ f g : Pol p k n, f ∈ A → g ∈ A → (f * g).support ⊆ s →
    f * g = ∑ i ∈ t, (∑ a ∈ Finset.HasAntidiagonal.antidiagonal i, coeff a.1 f * coeff a.2 g) • v i)

/-- 轨道和与矩阵消元分别给出乘法表。当单项式集足够大时，还给出整个代数的生成元。 -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k n : ℕ),
    (∃ s₀ : Finset (Exps k n), ∀ s : Finset (Exps k n),
      ∃ t ⊆ s, Set.InjOn orbit (↑t : Set (Exps k n)) ∧ t.image orbit = s.image orbit ∧
        Table (invariants (permSub (n := n) p k)) s t (orbitSum p) ∧
        (s₀ ⊆ s → Algebra.adjoin (ZMod p) (orbitSum p '' (↑t : Set (Exps k n))) =
          invariants (permSub (n := n) p k))) ∧
    (∃ s₀ : Finset (Exps k n), ∀ s : Finset (Exps k n),
      ∃ (b : Finset (Exps k n)) (c : Exps k n → Exps k n → ZMod p),
        Pivots s b c ∧
        Table (invariants (matrixSub (p := p) (n := n) k)) s (s \ b) (reducedMonomial b c) ∧
        (s₀ ⊆ s → Algebra.adjoin (ZMod p)
          (reducedMonomial b c '' (↑(s \ b) : Set (Exps k n))) =
          invariants (matrixSub (p := p) (n := n) k))) := by
  sorry

end

end OMA.S_mo_20106_c2
