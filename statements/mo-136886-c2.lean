-- corrects: mo-136886
import Mathlib

/-!
# 识别 z 光滑数的试除次数与估计精度

原题 https://mathoverflow.net/questions/136886
参见 Carl Pomerance, The Number Field Sieve, §§4–5，特别是 (4.2) 之后的
指数误差。原题问把两处 z 换成 π(z) 是否改变估计。

按提问者的假设，素数表已备好。完整扫描对每个素数反复试除，
直到一次不整除。每轮有一次失败的测试，成功除法另计。
计数对应朴素试除，不计制表成本，也不计实现除法的位运算。

把 “about g” 精确化为 g^(1+o(1))。最后一项允许 z 随样本上界 x 变化，
T x 可以是提前中止时在 1 到 x 上的平均步数。比较的是同一平均步数的
两种写法，不假定提前中止总能识别所有光滑数，也不推导特定中止规则的均值。
-/

namespace OMA.S_mo_136886_c2

open Filter Topology

/-- 依次除尽表中素数，返回是否除至 1、访问的素数个数、成功除法次数。 -/
def scan : List ℕ → ℕ → Bool × ℕ × ℕ
  | [], n => (decide (n = 1), 0, 0)
  | p :: ps, n =>
    let r := scan ps (n.divMaxPow p)
    (r.1, 1 + r.2.1, padicValNat p n + r.2.2)

def trial (z n : ℕ) : Bool × ℕ × ℕ :=
  scan ((Nat.primesLE z).sort (· ≤ ·)) n

def About (T g : ℕ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < T x) ∧
  Tendsto (fun x => Real.log (T x) / Real.log (g x)) atTop (𝓝 1)

theorem main :
    (∀ z n : ℕ, 0 < n →
      ((trial z n).1 = true ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ z) ∧
      (trial z n).2.1 = Nat.primeCounting z ∧
      (trial z n).2.2 ≤ Nat.log 2 n) ∧
    About (fun z => (Nat.primeCounting z : ℝ)) (fun z => z) ∧
    About (fun z => Real.sqrt (Nat.primeCounting z)) (fun z => Real.sqrt z) ∧
    Tendsto (fun z : ℕ => (Nat.primeCounting z : ℝ) / z) atTop (𝓝 0) ∧
    Tendsto (fun z : ℕ => Real.sqrt (Nat.primeCounting z) / Real.sqrt z) atTop (𝓝 0) ∧
    (∀ z : ℕ → ℕ, Tendsto z atTop atTop → ∀ T : ℕ → ℝ,
      (About T (fun x => z x) ↔ About T (fun x => Nat.primeCounting (z x))) ∧
      (About T (fun x => Real.sqrt (z x)) ↔
       About T (fun x => Real.sqrt (Nat.primeCounting (z x))))) := by sorry

end OMA.S_mo_136886_c2
