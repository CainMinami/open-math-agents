-- corrects: mo-393270
import Mathlib

/-!
# 非零实根的区间分支公式

https://mathoverflow.net/questions/393270

两边分别按 Lebesgue 积分解释，要求绝对收敛。固定常数 c，并选定不含零的
非退化闭区间 [a,b]。对每个自然数 n，将有理数投影到区间上，在所得采样点处取
u + n |L(u) - R(u)| 的下确界。其上确界给出最左根随 s 的显式公式，
适用域也只通过 s、c 和这些采样值判定。公式不要求根处变号，亦非初等闭式。
仅用有理端点所得分支值的闭包去掉零即为全部非零根。最后一项保证非零解确实出现，
并展示原方程不能唯一决定 t。
-/
namespace OMA.S_mo_393270_c2

open MeasureTheory Set Real
noncomputable section

def left (s c t x : ℝ) : ℝ :=
  exp (-s * log x / 2) / sinh (π * x) *
    (sinh (t * (arctan x + c)) * cos (s * (arctan x + c))) * cos (t * log x / 2)

def right (s c t x : ℝ) : ℝ :=
  exp (-s * log x / 2) / sinh (π * x) *
    (cosh (t * (arctan x + c)) * sin (s * (arctan x + c))) * sin (t * log x / 2)

def converges (s c t : ℝ) : Prop :=
  IntegrableOn (left s c t) (Ioi 0) ∧ IntegrableOn (right s c t) (Ioi 0)

def residual (s c t : ℝ) : ℝ :=
  (∫ x in Ioi 0, left s c t x) - ∫ x in Ioi 0, right s c t x

def roots (s c : ℝ) : Set ℝ :=
  {t | t ≠ 0 ∧ converges s c t ∧ residual s c t = 0}

def level (s c a b : ℝ) (n : ℕ) : ℝ :=
  ⨅ q : ℚ, let u := max a (min b (q : ℝ))
           u + (n : ℝ) * |residual s c u|

def branch (c a b s : ℝ) : ℝ := ⨆ n : ℕ, level s c a b n

def samples (c s : ℝ) : Set ℝ :=
  {t | ∃ a b : ℚ, (a : ℝ) < b ∧ (0 : ℝ) ∉ Icc (a : ℝ) (b : ℝ) ∧
    s < (if c = 0 then 2 else 0) ∧ (∀ n, level s c a b n ≤ b) ∧ t = branch c a b s}

theorem main :
    (∀ s c t : ℝ, t ≠ 0 → (converges s c t ↔ s < (if c = 0 then 2 else 0))) ∧
    (∀ s c a b : ℝ, a < b → 0 ∉ Icc a b →
      let S := Icc a b ∩ roots s c
      (S.Nonempty ↔ s < (if c = 0 then 2 else 0) ∧ ∀ n, level s c a b n ≤ b) ∧
      (S.Nonempty → IsLeast S (branch c a b s))) ∧
    (∀ s c : ℝ, roots s c = closure (samples c s) \ {0}) ∧
    (∀ s t : ℝ, s < 0 → t ≠ 0 → ∃ c, t ∈ roots s c ∧ -t ∈ roots s c) := by
  sorry

end
end OMA.S_mo_393270_c2
