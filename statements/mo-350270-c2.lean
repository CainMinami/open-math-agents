-- corrects: mo-350270
import Mathlib

/-!
# 素数阶乘筛猜想的概率解释

原题 https://mathoverflow.net/questions/350270 问概率素数模型与所述猜想有何联系。
这里采用尺度 x 上的修正 Cramér 模型，参见 T. Tao 的
“Probabilistic models and heuristics for the primes” 中关于 W-trick 的讨论。
先筛去含有不超过 q(x) 的素因子的整数，再对剩余的每个整数独立取样。
granvilleRate 由局部筛密度给出，rate 是它的 Mertens 近似。只有比较这两个
取样率时才用到 Mertens 第三定理作为显式前提。取 p = rate 时结论无条件成立。

k + 1 遍历所有正元组长度。T x 是满足指定性质的有限候选族，允许性质依赖 x
（例如给定元组的和）。只对最后一项施加上界。滤子 l 允许沿偶数等子集取极限。
level 是素数阶乘不超过 x 的最大整数指标，q 是不超过该指标的最大素数。

若元组内各项互异，原帖的两种渐近式等价于真实素数计数与模型期望渐近相等。
一般情形中，同一整数的多次出现共享一次试验，excess 给出相应修正。
对所有 (n,n) 组成的族，原式多计一次独立试验，因而不加限制的猜想为假。
-/

namespace OMA.S_mo_350270_c2

open Filter Asymptotics Real Finset
noncomputable section

def level (x : ℝ) : ℕ :=
  Nat.findGreatest (fun n => primorial n ≤ ⌊x⌋₊) ⌊x⌋₊

def q (x : ℝ) : ℕ := Nat.findGreatest Nat.Prime (level x)

def density (n : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))

def granvilleRate (x : ℝ) : ℝ := (density (q x))⁻¹ / log x

def rate (x : ℝ) : ℝ := exp eulerMascheroniConstant * log (q x) / log x

abbrev Tuples (k : ℕ) := Finset (Fin (k + 1) → ℕ)

variable {k : ℕ}

def values (a : Fin (k + 1) → ℕ) : Finset ℕ := univ.image a

def candidates (T : ℝ → Tuples k) (x : ℝ) : Tuples k :=
  (T x).filter fun a => a (Fin.last k) ≤ ⌊x⌋₊

def A (T : ℝ → Tuples k) (x : ℝ) : ℝ :=
  ((candidates T x).filter fun a => ∀ i, (a i).Prime).card

def survivors (T : ℝ → Tuples k) (x : ℝ) : Tuples k :=
  (candidates T x).filter fun a => ∀ i, (a i).Coprime (primorial (q x))

def S (T : ℝ → Tuples k) (x : ℝ) : ℝ := (survivors T x).card

def conjecture (T : ℝ → Tuples k) (l : Filter ℝ) : Prop :=
  (S T ~[l] fun x => A T x *
    ((Nat.primeCounting (q x) : ℝ) * exp (-eulerMascheroniConstant)) ^ (k + 1)) ∧
  (S T ~[l] fun x => A T x * (log x / log (log x)) ^ (k + 1) *
    exp (-((k + 1 : ℕ) : ℝ) * eulerMascheroniConstant))

def mass (p : ℝ) (u t : Finset ℕ) : ℝ := p ^ t.card * (1 - p) ^ (u \ t).card

def meanCount (p : ℝ) (s : Tuples k) : ℝ :=
  let u := s.biUnion values
  ∑ t ∈ u.powerset, mass p u t * ((s.filter fun a => values a ⊆ t).card : ℝ)

def prediction (p : ℝ → ℝ) (T : ℝ → Tuples k) (x : ℝ) : ℝ :=
  meanCount (p x) (survivors T x)

def excess (p : ℝ → ℝ) (T : ℝ → Tuples k) (x : ℝ) : ℝ :=
  ∑ a ∈ survivors T x, (p x ^ (values a).card - p x ^ (k + 1))

def diagonal (x : ℝ) : Tuples 1 :=
  (range (⌊x⌋₊ + 1)).image (fun n _ => n)

theorem main :
    (¬ conjecture diagonal atTop) ∧
    ((fun x => (Nat.primeCounting (q x) : ℝ)) ~[atTop]
      fun x => log x / log (log x)) ∧
    ((density ~[atTop] fun n => exp (-eulerMascheroniConstant) / log n) →
      granvilleRate ~[atTop] rate) ∧
    (∀ p : ℝ → ℝ, p ~[atTop] rate →
      (∀ᶠ x in atTop, 0 < p x ∧ p x < 1 ∧
        ∀ u : Finset ℕ, (∑ t ∈ u.powerset, mass (p x) u t) = 1 ∧
          ∀ t ∈ u.powerset, 0 ≤ mass (p x) u t) ∧
      ∀ (k : ℕ) (T : ℝ → Tuples k) (l : Filter ℝ), l ≤ atTop →
        (∀ x, prediction p T x = ∑ a ∈ survivors T x, p x ^ (values a).card) ∧
        (conjecture T l ↔ (prediction p T - excess p T) ~[l] A T) ∧
        (excess p T =o[l] A T → (conjecture T l ↔ prediction p T ~[l] A T)) ∧
        ((∀ᶠ x in l, ∀ a ∈ survivors T x, Function.Injective a) →
          (conjecture T l ↔ prediction p T ~[l] A T))) := by sorry

end
end OMA.S_mo_350270_c2
