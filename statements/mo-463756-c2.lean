-- corrects: mo-463756
import Mathlib

/-!
MathOverflow 463756. Static exceptions for analytic Markov's principle.
https://mathoverflow.net/questions/463756

原题中的否定命题没有指定求值顺序。这里把反证写成 Type 中的 Refute，
保留对假设 ∀ i, ψ i 的每一次实例化。run 用原帖的 static exceptions 解释这个反证。
test i 返回 none 时，normal 给出 ψ i 的证据，反证继续执行。返回 some a 时，
解释器立即抛出 a 并记录触发的下标。查询次数只计算对 test 的调用。

一般实数的表示等价性是命题层面的结论。三个具体例子分别给出可运行的反证和有理近似，
其入口是证明文件中的 sqrtRun、logRun 和 expRun。
-/

namespace OMA.S_mo_463756_c2

open Polynomial

inductive Refute (ψ : ℕ → Prop) : Type where
  | stop (h : False)
  | ask (n : ℕ) (next : ψ n → Refute ψ)

def Refute.pull {ψ χ : ℕ → Prop} (index : ℕ → ℕ)
    (convert : ∀ i, χ (index i) → ψ i) : Refute ψ → Refute χ
  | .stop h => .stop h
  | .ask i k => .ask (index i) (fun h => (k (convert i h)).pull index convert)

def Refute.run {ψ : ℕ → Prop} {A : Type} (test : ℕ → Option A)
    (normal : ∀ n, test n = none → ψ n) : Refute ψ → List ℕ × A
  | .stop h => False.elim h
  | .ask i k =>
    match h : test i with
    | some a => ([i], a)
    | none =>
      let r := (k (normal i h)).run test normal
      (i :: r.1, r.2)

def Near (x y : ℝ) (i : ℕ) : Prop := |x - y| < 1 / (2 : ℝ) ^ i

def Signed (x y : ℝ) (b : Bool) : Prop := if b then x < y else y < x

def Name (x y : ℝ) (u : ℕ → ℚ) : Prop :=
  ∀ i, |x - y - (u i : ℝ)| ≤ 1 / (4 * (2 : ℝ) ^ i)

def probe (u : ℕ → ℚ) (i : ℕ) : Option Bool :=
  let t := 1 / (2 * (2 : ℚ) ^ i)
  let v := u i
  if v < -t then some true else if t < v then some false else none

def Locates (x y : ℝ) (f : ℕ → Option Bool) : Prop :=
  (∀ i, f i = none → Near x y i) ∧ ∀ i b, f i = some b → Signed x y b

/-- 反证的整数步骤只需用一次假设，即可由 z = 0 得到矛盾。 -/
def discrete (z : ℤ) (hz : z ≠ 0) : Refute (fun _ => z = 0) :=
  .ask 0 (fun e => .stop (hz e))

def fromInteger {ψ : ℕ → Prop} {z : ℤ} {m : ℕ} (hz : z ≠ 0)
    (step : ψ m → z = 0) : Refute ψ :=
  (discrete z hz).pull (fun _ => m) (fun _ => step)

/-- 把整数反证所需的证据转换成对实数精度 m 的请求。单元素轨迹同时指定查询次数和触发位置。
结论对所有满足 Locates 的程序都成立。将反证的精度请求增加任意 k，异常的下标也增加 k，
返回的符号保持不变。 -/
def Extract (x y : ℝ) (z : ℤ) (m : ℕ) : Prop :=
  ∃ (hz : z ≠ 0) (step : Near x y m → z = 0),
    let r := fromInteger (ψ := Near x y) hz step
    (¬ ∀ i, Near x y i) ∧ (x < y ∨ y < x) ∧
    ∀ f : ℕ → Option Bool, ∀ hf : Locates x y f,
      ∃ b, r.run f hf.1 = ([m], b) ∧ f m = some b ∧ Signed x y b ∧
        ∀ k : ℕ, ∃ weaken : ∀ i, Near x y (i+k) → Near x y i,
          (r.pull (fun i => i+k) weaken).run f hf.1 = ([m+k], b) ∧ f (m+k) = some b

/-- 在 [0,2] 上二分 i 步，区间半径为 2⁻ⁱ。 -/
def bisect (below : ℚ → Bool) : ℕ → ℚ
  | 0 => 1
  | i+1 =>
    let v := bisect below i
    let h := 1 / (2 : ℚ) ^ (i+1)
    if below v then v+h else v-h

def squareName (q : ℚ) (i : ℕ) : ℚ :=
  bisect (fun v => decide (v ^ 2 < 2)) (i+2) - q

def powerName (q : ℚ) (i : ℕ) : ℚ :=
  bisect (fun v => decide ((2 : ℕ) ^ v.num.toNat < 3 ^ v.den)) (i+2) - q

def bits (B : ℕ) : ℕ := Nat.log 2 B + 1

def squareGap (q : ℚ) : ℤ := 2 * (q.den : ℤ) ^ 2 - q.num ^ 2

def squareCost (q : ℚ) : ℕ := q.den * (2 * q.den + q.num.natAbs)

def powerGap (q : ℚ) : ℤ := 3 ^ q.den - 2 ^ q.num.toNat

def powerCost (q : ℚ) : ℕ := q.den * (3 ^ q.den + 2 ^ q.num.toNat)

/-! 对 e 使用 Hermite 同时逼近。把非零多项式写成 X^s 乘以常数项非零的多项式，
再搜索乘数 n、素数 p、整数向量 g 和 Taylor 截断阶数 t。用有理运算验证每个 n eᵏ
与 p gₖ 的距离上界。搜索只依赖次数和系数预算，无需知道多项式的符号。
枚举可能很慢，单次查询的结论不计入证书搜索和有理运算的成本。 -/

abbrev Ticket (d : ℕ) := ℤ × ℕ × (Fin d → ℤ) × ℕ

def taylor (k t : ℕ) : ℚ := ∑ i ∈ Finset.range t, (k : ℚ) ^ i / i.factorial

def tailBound (k t : ℕ) : ℚ := (k : ℚ) ^ t / t.factorial * 2

/-- 为给定精度单独计算多项式值的近似。停止条件只检查 Taylor 余项。 -/
def errorSum (s : ℕ) {d : ℕ} (a : ℤ) (v : Fin d → ℤ) (t : ℕ) : ℚ :=
  |(a : ℚ)| * tailBound s t +
    ∑ i, |(v i : ℚ)| * tailBound (s + (i.val + 1)) t

def Ready (s : ℕ) {d : ℕ} (a : ℤ) (v : Fin d → ℤ) : Prop :=
  ∀ j : ℕ, ∃ t, 2 * (s + d) ≤ t ∧ errorSum s a v t < 1 / (4 * (2 : ℚ) ^ j)

def expName (s : ℕ) {d : ℕ} (a : ℤ) (v : Fin d → ℤ) (h : Ready s a v) (j : ℕ) : ℚ :=
  let t := Nat.find (h j)
  a * taylor s t + ∑ i, (v i : ℚ) * taylor (s + (i.val + 1)) t

def accepts (d B : ℕ) (w : Ticket d) : Bool :=
  let (n,p,g,t) := w
  decide (B < p ∧ p.Prime ∧ ¬ (p : ℤ) ∣ n ∧ 2 * d ≤ t ∧
    ∀ i : Fin d, (|(n : ℚ) * taylor (i.val + 1) t - (p : ℚ) * (g i : ℚ)| +
      |(n : ℚ)| * tailBound (i.val + 1) t) * (B : ℚ) < 1)

def search (d B : ℕ) (h : ∃ w, accepts d B w = true) : Ticket d :=
  Encodable.choose h

def budget {d : ℕ} (a : ℤ) (v : Fin d → ℤ) : ℕ :=
  2 * (1 + a.natAbs + ∑ i, (v i).natAbs)

def obstruction {d : ℕ} (a : ℤ) (v : Fin d → ℤ) (w : Ticket d) : ℤ :=
  w.1 * a + (w.2.1 : ℤ) * ∑ i, v i * w.2.2.1 i

noncomputable def form (s : ℕ) {d : ℕ} (a : ℤ) (v : Fin d → ℤ) : ℤ[X] :=
  X ^ s * (C a + ∑ i, C (v i) * X ^ (i.val + 1))

theorem main :
    (∀ (ψ : ℕ → Prop) (r : Refute ψ), (¬ ∀ i, ψ i) ∧
      ∀ (A : Type) (f : ℕ → Option A) (hf : ∀ i, f i = none → ψ i),
        ∃ (l : List ℕ) (j : ℕ) (a : A),
          r.run f hf = (l ++ [j], a) ∧ (∀ i ∈ l, f i = none) ∧ f j = some a) ∧
    (∀ x y : ℝ, (x ≠ y ↔ Nonempty (Refute (Near x y))) ∧
      (x ≠ y → x < y ∨ y < x) ∧ (∃ u, Name x y u) ∧
      ∀ u, Name x y u → Locates x y (probe u)) ∧
    (∀ q : ℚ, Name (Real.sqrt 2) q (squareName q) ∧
      Extract (Real.sqrt 2) q (squareGap q) (bits (squareCost q))) ∧
    (∀ q : ℚ, Name (Real.logb 2 3) q (powerName q) ∧
      Extract (Real.logb 2 3) q (powerGap q) (bits (powerCost q))) ∧
    (∀ p : ℤ[X], p ≠ 0 → ∃ (s d : ℕ) (a : ℤ) (v : Fin d → ℤ),
      a ≠ 0 ∧ p = form s a v) ∧
    (∀ (s d : ℕ) (a : ℤ) (v : Fin d → ℤ), a ≠ 0 →
      (∃ ready : Ready s a v,
        Name (aeval (Real.exp 1) (form s a v)) 0 (expName s a v ready)) ∧
      ∃ h : ∃ w, accepts d (budget a v) w = true,
        let w := search d (budget a v) h
        accepts d (budget a v) w = true ∧
        Extract (aeval (Real.exp 1) (form s a v)) 0 (obstruction a v w)
          (bits (2 * w.1.natAbs))) ∧
    (∀ p : ℤ[X], p ≠ 0 →
      aeval (Real.exp 1) p < 0 ∨ 0 < aeval (Real.exp 1) p) := by sorry

end OMA.S_mo_463756_c2
