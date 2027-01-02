-- corrects: mo-220669
import Mathlib

/-!
# 由素数幂余数直接计算另一模数下的余数
https://mathoverflow.net/questions/220669

输入为素数 pᵢ、模数 qᵢ = pᵢ^aᵢ、最小非负余数 rᵢ 和正目标模数 M。
N 和指数 aᵢ 仅见于规格。按题意对不限位数的整数运算计费，比较、分支和
数组访问作为控制操作。每个固定的 α 选取固定的位数 d，算法自行确定基数 b。

P 是所有模数之积，D 是各余因子 P/qᵢ 之和。先求 D 的公共逆元，再求每个加权项。
用比较确定要修正的 P 的倍数，最后在模 M 下合并。程序中没有完整的加权总和。
-/

namespace OMA.S_mo_220669_c2

open Finset

variable {k : ℕ}

/-- 用六次算术运算提取商。第一次取余结果在基数 x+2 下的最低位即为商。 -/
def digitQuot (x y : ℕ) : ℕ :=
  let z := x + 2
  (x * z % (y * z - 1)) % z

def volume (q : Fin k → ℕ) : ℕ := ∏ i, q i

def weight (q : Fin k → ℕ) (i : Fin k) : ℕ := digitQuot (volume q) (q i)

def denom (q : Fin k → ℕ) : ℕ := ∑ i, weight q i

/-- 每行从 1 开始逐次相乘，前一行的末项是下一行的底数。 -/
def row (x b : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => (row x b j) ^ b

def lookupPow (x b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n+1, j, e => (row x b j) ^ (e % b) * lookupPow x b n (j+1) (digitQuot e b)

/-- 由同一张表得到 D 在所有有效素数下的公共逆元初值。 -/
def seed (d b : ℕ) (p q : Fin k → ℕ) : ℕ :=
  ∑ i, weight q i * (lookupPow (denom q) b d 0 (p i - 2)) ^ 2

def liftInv (D : ℤ) (x : ℤ) : ℕ → ℤ
  | 0 => x
  | t+1 => let y := liftInv D x t
           y * (2 - D * y)

def inverse (d b : ℕ) (p q : Fin k → ℕ) : ℕ :=
  (liftInv (denom q) (seed d b p q) (b*d) % (volume q : ℤ)).toNat

/-- 若某个余数已经是 N，检查最大的输入余数就足够了。 -/
def shortcut (q r : Fin k → ℕ) : Prop :=
  let u := univ.sup r
  ∀ i, (if u < q i then u else u % q i) = r i

instance (q r : Fin k → ℕ) : Decidable (shortcut q r) := by
  unfold shortcut
  infer_instance

/-- 从 b = 0 逐一试探。第二个阈值从 2 开始，每轮再平方 d 次。 -/
def stopAt (d : ℕ) (p q r : Fin k → ℕ) (b : ℕ) : Prop :=
  if shortcut q r then b = 0
  else 2 ≤ b ∧ univ.sup p < b ^ d ∧ univ.sup q ≤ 2 ^ (2 ^ (b*d))

def digit (q r : Fin k → ℕ) (v : ℕ) (i : Fin k) : ℕ :=
  ((volume q + v) * r i) % q i

/-- 每项都落在 [P,2P)，所有非空部分和都大于 N。 -/
def term (q r : Fin k → ℕ) (v : ℕ) (i : Fin k) : ℕ :=
  let P := volume q
  let w := weight q i
  (P + digit q r v i) * w - P * (w - 1)

/-- 将首项和其余项分开。只在模 M 下合并这两个寄存器。 -/
def firstBin (q r : Fin k → ℕ) (v : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin k => i.val = 0), term q r v i

def restBin (q r : Fin k → ℕ) (v : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin k => i.val ≠ 0), term q r v i

/-- 用比较确定修正倍数。首项至多为 2P，因此比较的两边均至少为 P。 -/
def level (k P A B : ℕ) : ℕ :=
  Nat.findGreatest (fun j => (j+3)*P - A ≤ B + 3*P) (2*k)

def finish (M P A B j : ℕ) : ℕ :=
  let u := (A % M + B % M) % M
  (((u : ℤ) - ((j * P % M : ℕ) : ℤ)) % (M : ℤ)).toNat

def answer (d b M : ℕ) (p q r : Fin k → ℕ) : ℕ :=
  if shortcut q r then univ.sup r % M
  else
    let v := inverse d b p q
    let A := firstBin q r v
    let B := restBin q r v
    finish M (volume q) A B (level k (volume q) A B)

/-- 现成的输入值和与余数无关的预处理不属于重构。检查所有依赖余数的算术结果，
包括任意次序的非空部分和、比较两端的阈值及最后一次模减法。
最大值和修正倍数仅通过比较选择已有的输入或循环下标。 -/
def avoids (d b M N : ℕ) (p q r : Fin k → ℕ) : Prop :=
  let P := volume q
  let u := univ.sup r
  (∀ i, q i ≤ u → u % q i ≠ N) ∧ answer d b M p q r ≠ N ∧
  (¬ shortcut q r →
    let v := inverse d b p q
    let A := firstBin q r v
    let B := restBin q r v
    let j := level k P A B
    (∀ i, (P + v) * r i ≠ N ∧ digit q r v i < N ∧
      P + digit q r v i > N ∧ (P + digit q r v i) * weight q i > N) ∧
    (∀ s : Finset (Fin k), s.Nonempty → N < ∑ i ∈ s, term q r v i) ∧
    (∀ t : ℕ, N < (t+3)*P - A) ∧ N < B + 3*P ∧
    j * P ≠ N ∧ j * P % M < N ∧ A % M < N ∧ B % M < N ∧
    A % M + B % M < N ∧ (A % M + B % M) % M < N ∧
    (((A % M + B % M) % M : ℕ) : ℤ) - ((j * P % M : ℕ) : ℤ) ≠ (N : ℤ))

/-- 每条记录列出一个单位成本运算和它实际读取的两个整数。 -/
inductive Gate where
  | add (x y : ℤ)
  | sub (x y : ℤ)
  | mul (x y : ℤ)
  | rem (x y : ℤ)

def Gate.eval : Gate → ℤ
  | .add x y => x + y
  | .sub x y => x - y
  | .mul x y => x * y
  | .rem x y => x % y

def pass (n : ℕ) (f : Fin n → List Gate) : List Gate := (List.finRange n).flatMap f

def quotLog (x y : ℕ) : List Gate :=
  let z := x + 2
  [.add x 2, .mul x z, .mul y z, .sub (y*z : ℕ) 1,
   .rem (x*z : ℕ) (y*z-1 : ℕ), .rem (x*z % (y*z-1) : ℕ) z]

/-- 从低到高提取各位，然后倒序乘入表中已存的幂。 -/
def lookupLog (x b : ℕ) : ℕ → ℕ → ℕ → List Gate
  | 0, _, _ => []
  | n+1, j, e =>
    [.rem e b, .add j 1] ++ quotLog e b ++ lookupLog x b n (j+1) (digitQuot e b) ++
    [.mul ((row x b j) ^ (e % b) : ℕ) (lookupPow x b n (j+1) (digitQuot e b))]

/-- 确定 b 的扫描。第 t 轮从上轮留下的阈值开始，再平方 d 次。
这里连最后一轮用不到的下一阈值也计费。 -/
def probeLog (d b : ℕ) : List Gate :=
  pass (b+1) fun t =>
    (pass d fun j => [.mul (t.val ^ j.val : ℕ) t.val]) ++
    (pass d fun j =>
      let z : ℕ := 2 ^ (2 ^ (t.val*d+j.val) : ℕ)
      [.mul z z]) ++ [.add t.val 1]

/-- 记录中的乘积、和、幂均指之前存入的寄存器。用下标小于 i 的项表示
扫描到 i 之前的累积值。每行存 b+1 个幂，首项恒为 1。 -/
def setupLog (d b : ℕ) (p q : Fin k → ℕ) : List Gate :=
  let P := volume q
  let D := denom q
  let f := fun i => weight q i * (lookupPow D b d 0 (p i - 2)) ^ 2
  probeLog d b ++
  (pass k fun i => [.mul (∏ j ∈ univ.filter (· < i), q j : ℕ) (q i)]) ++
  (pass k fun i => quotLog P (q i) ++
    [.add (∑ j ∈ univ.filter (· < i), weight q j : ℕ) (weight q i)]) ++
  (pass d fun j => pass b fun t =>
    [.mul ((row D b j.val) ^ t.val : ℕ) (row D b j.val)]) ++
  (pass k fun i =>
    let z := lookupPow D b d 0 (p i - 2)
    [.sub (p i) 2] ++ lookupLog D b d 0 (p i - 2) ++
    [.mul z z, .mul (weight q i) (z ^ 2 : ℕ),
     .add (∑ j ∈ univ.filter (· < i), f j : ℕ) (f i)]) ++
  [.mul b d] ++
  (pass (b*d) fun t =>
    let y := liftInv D (seed d b p q) t.val
    [.mul D y, .sub 2 (D*y : ℤ), .mul y (2-D*y)]) ++
  [.rem (liftInv D (seed d b p q) (b*d)) P]

def binsLog (q r : Fin k → ℕ) (v : ℕ) : List Gate :=
  let P := volume q
  [.add P v] ++ pass k fun i =>
    let w := weight q i
    let t := digit q r v i
    let s := univ.filter (fun j : Fin k => j < i ∧ j.val ≠ 0)
    [.mul (P+v : ℕ) (r i), .rem ((P+v)*r i : ℕ) (q i),
     .add P t, .mul (P+t : ℕ) w, .sub w 1, .mul P (w-1 : ℕ),
     .sub ((P+t)*w : ℕ) (P*(w-1) : ℕ),
     .add (∑ j ∈ s, term q r v j : ℕ) (term q r v i)]

def closeLog (k M P A B : ℕ) : List Gate :=
  let j := level k P A B
  let u := A % M + B % M
  [.mul 2 k, .mul 3 P, .add B (3*P : ℕ)] ++
  (pass (2*k+1) fun t =>
    [.add t.val 3, .mul (t.val+3 : ℕ) P, .sub ((t.val+3)*P : ℕ) A]) ++
  [.rem A M, .rem B M, .add (A%M : ℕ) (B%M : ℕ), .rem u M,
   .mul j P, .rem (j*P : ℕ) M, .sub (u%M : ℕ) (j*P%M : ℕ),
   .rem (((u%M : ℕ) : ℤ) - ((j*P%M : ℕ) : ℤ)) M]

/-- 只计题目指定的四种算术运算。比较、分支和按下标读写不收算术费用。
在最大输入余数小于模数时，用 0 占据该次取余的位置。 -/
def execution (d b M : ℕ) (p q r : Fin k → ℕ) : List Gate :=
  let u := univ.sup r
  (pass k fun i => [.rem (if u < q i then 0 else (u : ℤ)) (q i)]) ++
  if shortcut q r then [.rem u M] else
    let v := inverse d b p q
    setupLog d b p q ++ binsLog q r v ++ closeLog k M (volume q) (firstBin q r v) (restBin q r v)

/-- 取 c = 0 得到逐点上界。最小停止下标由输入唯一确定，证明同时保证搜索终止。 -/
theorem main : ∀ α : ℝ, 2 < α → ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (N M k : ℕ) (p a q r : Fin k → ℕ),
      0 < N → 0 < M → (M : ℝ) < Real.logb 2 N →
      (k : ℝ) < (Real.logb 2 N) ^ (1 / α) →
      (∀ i, Nat.Prime (p i)) → Function.Injective p →
      (∀ i, (p i : ℝ) < Real.logb 2 N) →
      (∀ i, q i = p i ^ a i) → N < volume q →
      (∀ i, r i = N % q i) →
      ∃ b : ℕ, IsLeast {t | stopAt d p q r t} b ∧
        answer d b M p q r = N % M ∧ avoids d b M N p q r ∧
        ((execution d b M p q r).map Gate.eval).getLast? = some ((N % M : ℕ) : ℤ) ∧
        ((execution d b M p q r).length : ℝ) ≤ C * (Real.logb 2 N) ^ (1 / α) := by sorry

end OMA.S_mo_220669_c2
