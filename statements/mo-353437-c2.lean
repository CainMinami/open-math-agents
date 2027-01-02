-- corrects: mo-353437
import Mathlib

/-!
# 对抗式平方 Wasserstein 代价
原题 https://mathoverflow.net/questions/353437

用两个坐标块表示总维数 a + b 的立方体。第一部分给出原问题的精确上界判据，
它只涉及连续势和三个给定测度，消去了两层未知耦合。外层上界允许任意正误差。

第二部分给出一般离散求解的复杂性障碍。对 3-Partition 的 3m 个物品，
取两个标准基点集，权重分别为物品质量和均匀质量，第三测度取二者的乘积。
内外层均允许任意实数质量的运输，绝不假设整数性。判定最优值是否达到
2(1 - 1/m) 恰好判定能否等分。构造只有 3m² 个目标点，坐标为零或一，
权重的公分母为 m²B。因而通用多项式时间精确算法将给出 3-Partition
的多项式时间算法。无法等分时，最优值至少比阈值低 2/(m³B²)。

3-Partition 在一元编码下仍为 NP 完全，此时重复点即可写成三份等长等权样本。
这里形式化的是直接的数值归约，不假定 P ≠ NP。

复杂性背景见 Garey & Johnson, Computers and Intractability, §4.2, SP15。
-/

namespace OMA.S_mo_353437_c2
open MeasureTheory

abbrev Cube (d : ℕ) := Fin d → unitInterval
abbrev Blocks (a b : ℕ) := Cube a × Cube b

noncomputable def sq {a b : ℕ} (z : Blocks a b × Blocks a b) : ℝ :=
  (∑ i, ((z.1.1 i : ℝ) - (z.2.1 i : ℝ)) ^ 2) +
  (∑ j, ((z.1.2 j : ℝ) - (z.2.2 j : ℝ)) ^ 2)

def Joint {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (ρ : ProbabilityMeasure (X × Y)) : Prop :=
  (ρ : Measure (X × Y)).map Prod.fst = μ ∧ (ρ : Measure (X × Y)).map Prod.snd = η

noncomputable def avg {X : Type} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (f : X → ℝ) : ℝ := ∫ x, f x ∂(μ : Measure X)

noncomputable def value {a b : ℕ} (μ : ProbabilityMeasure (Cube a))
    (η : ProbabilityMeasure (Cube b)) (τ : ProbabilityMeasure (Blocks a b)) : ℝ :=
  sSup {v | ∃ π, Joint μ η π ∧ v = sInf {t | ∃ ν, Joint π τ ν ∧ t = avg ν sq}}

def DualBound {a b : ℕ} (μ : ProbabilityMeasure (Cube a))
    (η : ProbabilityMeasure (Cube b)) (τ : ProbabilityMeasure (Blocks a b)) (r : ℝ) : Prop :=
  ∀ f g : C(Blocks a b, ℝ), (∀ x y, f x + g y ≤ sq (x,y)) →
    ∀ ε : ℝ, 0 < ε → ∃ (u : C(Cube a, ℝ)) (v : C(Cube b, ℝ)),
      (∀ i j, f (i,j) ≤ u i + v j) ∧ avg μ u + avg η v + avg τ g ≤ r + ε

def Plan {I J : Type} [Fintype I] [Fintype J] (r : I → ℝ) (s : J → ℝ)
    (p : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = r i) ∧ (∀ j, ∑ i, p i j = s j)

noncomputable def finiteValue {n m a b : ℕ} {L : Type} [Fintype L]
    (x : Fin n → Cube a) (y : Fin m → Cube b) (z : L → Blocks a b)
    (r : Fin n → ℝ) (s : Fin m → ℝ) (t : L → ℝ) : ℝ :=
  sSup {v | ∃ p, Plan r s p ∧ v = sInf {d | ∃ q, Plan
    (fun ij : Fin n × Fin m => p ij.1 ij.2) t q ∧
    d = ∑ ij, ∑ k, q ij k * sq ((x ij.1, y ij.2), z k)}}

def basisPt {n : ℕ} (i : Fin n) : Cube n := fun j => if j = i then 1 else 0

def EqualBins {m : ℕ} (B : ℕ) (w : Fin (3*m) → ℕ) : Prop :=
  ∃ σ : Fin (3*m) → Fin m, ∀ j, (∑ i, if σ i = j then w i else 0) = B

theorem main :
    (∀ (a b : ℕ) (μ : ProbabilityMeasure (Cube a)) (η : ProbabilityMeasure (Cube b))
        (τ : ProbabilityMeasure (Blocks a b)) (r : ℝ),
      value μ η τ ≤ r ↔ DualBound μ η τ r) ∧
    (∀ (m B : ℕ), 0 < m → 0 < B → ∀ w : Fin (3*m) → ℕ,
      (∑ i, w i) = m * B → (∀ i, B < 4 * w i ∧ 2 * w i < B) →
      let r := fun i => (w i : ℝ) / ((m : ℝ) * B)
      let u := 1 / (m : ℝ)
      let V := finiteValue basisPt basisPt
        (fun ij : Fin (3*m) × Fin m => (basisPt ij.1, basisPt ij.2))
        r (fun _ : Fin m => u) (fun ij => r ij.1 * u)
      V ≤ 2 * (1 - u) ∧ (V = 2 * (1 - u) ↔ EqualBins B w) ∧
        (¬ EqualBins B w → V ≤ 2 * (1 - u) - 2 * u * (1 / ((m : ℝ) * B)) ^ 2)) := by sorry

end OMA.S_mo_353437_c2
