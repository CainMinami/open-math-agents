-- corrects: mo-54589
import Mathlib

/-!
来源 https://mathoverflow.net/questions/54589

原帖询问球面上能得到哪些类似的限制，并在评论中允许增加合理条件。
这里给出三个互补的结果。首先，不要求正则性，分别刻画哪些 f 或 g 能补全为解。
检验只涉及有限个球面点，在每个投影的每个水平集上权重之和须为零。
其次，若各列都有一个仅该列使用的坐标，并且各列都有一个零分量，
则连续解恰好具有下述一次与二次形式。最后给出二维多项式反例，
说明仅凭原帖的列条件，即使要求连续，两侧也都可能超出二次。
所有函数的形状只在实际取值区间上规定。
-/

namespace OMA.S_mo_54589_c2

noncomputable section

variable {n k : ℕ}

def Admissible (u : Fin n → Fin k → ℝ) : Prop :=
  0 < n ∧ 0 < k ∧ LinearIndependent ℝ u ∧
  (∀ i, ∑ j, (u i j)^2 = 1) ∧
  (∀ i, ∃ j l, j ≠ l ∧ u i j ≠ 0 ∧ u i l ≠ 0)

abbrev Sphere (k : ℕ) := {x : Fin k → ℝ // ∑ j, (x j)^2 = 1}

def proj (u : Fin n → Fin k → ℝ) (i : Fin n) (x : Sphere k) : ℝ :=
  ∑ j, u i j * x.val j

def coord (j : Fin k) (x : Sphere k) : ℝ := x.val j

def Solves (u : Fin n → Fin k → ℝ) (f : Fin n → ℝ → ℝ) (g : Fin k → ℝ → ℝ) : Prop :=
  ∀ x : Sphere k, ∑ i, f i (proj u i x) = ∑ j, g j (coord j x)

/-- 每个水平集上的总权重为零。 -/
def Balanced {m : ℕ} (p : Fin m → Sphere k → ℝ) (w : Sphere k →₀ ℝ) : Prop :=
  ∀ j t, ∑ x ∈ w.support, (if p j x = t then w x else 0) = 0

/-- 各列的零分量无需位于同一行。 -/
def Separated (u : Fin n → Fin k → ℝ) : Prop :=
  3 ≤ k ∧ ∀ i, (∃ p, u i p ≠ 0 ∧ ∀ l, l ≠ i → u l p = 0) ∧ ∃ r, u i r = 0

def NormalForm (u : Fin n → Fin k → ℝ) (f : Fin n → ℝ → ℝ) (g : Fin k → ℝ → ℝ) : Prop :=
  ∃ (a b : Fin n → ℝ) (c : Fin k → ℝ) (d : ℝ),
    (∑ i, b i) = (∑ j, c j) + d ∧
    (∀ i, ∀ t ∈ Set.Icc (-1 : ℝ) 1, f i t = a i * t + b i) ∧
    (∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, g j t = d * t^2 + (∑ i, a i * u i j) * t + c j)

def Quadratic (h : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, h t = a * t^2 + b * t + c

theorem main :
    (∀ (n k : ℕ) (u : Fin n → Fin k → ℝ), Admissible u →
      (∀ f : Fin n → ℝ → ℝ, (∃ g, Solves u f g) ↔
        ∀ w : Sphere k →₀ ℝ, Balanced coord w →
          ∑ x ∈ w.support, w x * (∑ i, f i (proj u i x)) = 0) ∧
      (∀ g : Fin k → ℝ → ℝ, (∃ f, Solves u f g) ↔
        ∀ w : Sphere k →₀ ℝ, Balanced (proj u) w →
          ∑ x ∈ w.support, w x * (∑ j, g j (coord j x)) = 0) ∧
      (Separated u → ∀ (f : Fin n → ℝ → ℝ) (g : Fin k → ℝ → ℝ),
        (∀ i, Continuous (f i)) → (∀ j, Continuous (g j)) →
        (Solves u f g ↔ NormalForm u f g))) ∧
    (∃ (u : Fin 2 → Fin 2 → ℝ) (f g : Fin 2 → ℝ → ℝ),
      Admissible u ∧ (∀ i, Continuous (f i)) ∧ (∀ j, Continuous (g j)) ∧
      Solves u f g ∧ (∀ i, ¬ Quadratic (f i)) ∧ (∀ j, ¬ Quadratic (g j))) := by sorry

end
end OMA.S_mo_54589_c2
