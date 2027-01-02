-- corrects: mo-317026
import Mathlib

namespace OMA.S_mo_317026_c2

open MeasureTheory

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Edges (n : ℕ) := Fin n → Fin n → Bool
abbrev Point := ℝ × ℝ

def interval : Set ℝ := Set.Icc 0 1

def HasPlanarDrawing {n : ℕ} (E : Edges n) : Prop :=
  ∃ pos : Fin n ⊕ Fin n → Point, Function.Injective pos ∧
    ∃ arc : Fin n → Fin n → ℝ → Point,
      (∀ i j, E i j = true →
        ContinuousOn (arc i j) interval ∧ Set.InjOn (arc i j) interval ∧
        arc i j 0 = pos (Sum.inl i) ∧ arc i j 1 = pos (Sum.inr j) ∧
        ∀ v, v ≠ Sum.inl i → v ≠ Sum.inr j → pos v ∉ (arc i j '' interval)) ∧
      (∀ i j k l, E i j = true → E k l = true → (i, j) ≠ (k, l) →
        Disjoint (arc i j '' Set.Ioo 0 1) (arc k l '' Set.Ioo 0 1))

noncomputable def matchingCount {n : ℕ} (E : Edges n) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // ∀ i, E i (σ i) = true}

def IsSigning {n : ℕ} (E : Edges n) (M : Mat n) : Prop :=
  ∀ i j, |M i j| = if E i j then 1 else 0

noncomputable def cubeVolume {n : ℕ} (M : Mat n) : ℝ :=
  (volume (M.mulVec '' Set.Icc (0 : Fin n → ℝ) 1)).toReal

noncomputable def orientedVolume {n : ℕ} (M : Mat n) : ℝ :=
  if 0 ≤ M.det then cubeVolume M else -cubeVolume M

/-!
MathOverflow 317026，Turbo。曲面部分使用可定向曲面的模二交叉模型。
将两组顶点按编号排列在平行线上，直线边的交叉由逆序给出。
L、R 记录边越过左右顶点的次数模二。每个柄的两条基本环给出
坐标 A、B，两边在柄上的交叉贡献为辛配对。要求每对独立边的
总交叉数为偶数。这一条件也涵盖独立边偶交的图画。
具体地，在一个圆盘中取上述直线边为参考弧。将曲面上的每条边与
其参考弧合成闭链，A、B 是闭链在辛基下的坐标。闭链与圆盘内
参考弧的交数模二只依赖参考弧的两个端点，因而可用顶点标号
L、R 表示。展开两条闭链的交数即得下方独立边条件。
每个柄有四种扭转，系数由扭转本身确定。
-/
abbrev Bit := ZMod 2
abbrev Labels (n : ℕ) := Fin n → Fin n → Bit
abbrev Twist (g : ℕ) := Fin g → Bit × Bit

def EvenDrawing {n g : ℕ} (E : Edges n) (A B : Fin g → Labels n) : Prop :=
  ∃ L R : Fin n → Fin n → Fin n → Bit,
    ∀ i j k l, E i j = true → E k l = true → i < k → j ≠ l →
      (if l < j then (1 : Bit) else 0) =
        ((L i j k + R i j l) + (L k l i + R k l j)) +
        ∑ h, (A h i j * B h k l + A h k l * B h i j)

noncomputable def phase (x : Bit) : ℝ := if x = 0 then 1 else -1

noncomputable def twisted {n g : ℕ} (M : Mat n) (A B : Fin g → Labels n)
    (t : Twist g) : Mat n :=
  fun i j => M i j * phase (∑ h, ((t h).1 * A h i j + (t h).2 * B h i j))

theorem main :
    (∀ (n : ℕ) (E : Edges n), HasPlanarDrawing E →
      ∃ M : Mat n, IsSigning E M ∧ cubeVolume M = (matchingCount E : ℝ)) ∧
    (∀ (n g : ℕ) (E : Edges n) (A B : Fin g → Labels n), EvenDrawing E A B →
      ∃ M : Mat n, IsSigning E M ∧ (∀ t, IsSigning E (twisted M A B t)) ∧
        (∑ t : Twist g, phase (∑ h, (t h).1 * (t h).2) *
          orientedVolume (twisted M A B t)) = (2 : ℝ)^g * (matchingCount E : ℝ)) := by sorry

end OMA.S_mo_317026_c2
