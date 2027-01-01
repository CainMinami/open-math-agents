-- corrects: mo-233818
import Mathlib

/-!
MathOverflow 233818，猜想 2 的反例。按预期素数计数将权重修正为 1 / log m。
https://mathoverflow.net/questions/233818
用严格递增的正整数列枚举整个接受集，筛密度按子列的前 N 项计算。

只需在不查询预言机的多带 Turing 机中找出一个反例。以下采用栈带表示。
每个二进制栈低位在顶，空栈为 0，省去高位的零。每个一元栈用高度表示。
控制器只读栈是否为空和栈顶位。每条指令在每条带上只操作常数个符号。
输入可复制到多条带并丢弃固定个低位，这个初始化只需线性时间。
-/
namespace OMA.S_mo_233818_c2
open Filter Finset
open scoped Topology

inductive Load where
  | literal (v : ℕ)
  | input (skip : ℕ)

def Load.read (x : ℕ) : Load → ℕ
  | .literal v => v
  | .input k => x / 2 ^ k

inductive BitOp where
  | stay | pop | pushZero | pushOne | writeOne

def BitOp.apply : BitOp → ℕ → ℕ
  | .stay, v => v
  | .pop, v => v / 2
  | .pushZero, v => 2 * v
  | .pushOne, v => 2 * v + 1
  | .writeOne, v => 2 * (v / 2) + 1

inductive CountOp where
  | stay | dec | inc | twiceInc

def CountOp.apply : CountOp → ℕ → ℕ
  | .stay, v => v
  | .dec, v => v - 1
  | .inc, v => v + 1
  | .twiceInc, v => v + 2

structure Config (Q : Type) where
  state : Q
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  u : ℕ
  v : ℕ

structure Top where
  empty : Bool
  bit : Bool

def top (x : ℕ) : Top := ⟨decide (x = 0), decide (x % 2 = 1)⟩

inductive Instr (Q : Type) where
  | halt (result : Bool)
  | move (q : Q) (a b c d : BitOp) (u v : CountOp)

structure Machine (Q : Type) where
  start : Q
  a : Load
  b : Load
  c : Load
  d : Load
  u : ℕ
  v : ℕ
  control : Q → Top → Top → Top → Top → Bool → Bool → Instr Q

variable {Q : Type}

def Machine.init (M : Machine Q) (x : ℕ) : Config Q :=
  ⟨M.start, M.a.read x, M.b.read x, M.c.read x, M.d.read x, M.u, M.v⟩

def Machine.fetch (M : Machine Q) (s : Config Q) : Instr Q :=
  M.control s.state (top s.a) (top s.b) (top s.c) (top s.d)
    (decide (s.u = 0)) (decide (s.v = 0))

def Machine.step (M : Machine Q) (s : Config Q) : Config Q :=
  match M.fetch s with
  | .halt _ => s
  | .move q a b c d u v =>
    ⟨q, a.apply s.a, b.apply s.b, c.apply s.c, d.apply s.d, u.apply s.u, v.apply s.v⟩

def LinearDecider (A : Set ℕ) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (M : Machine Q) (C : ℕ), ∀ x : ℕ,
    ∃ (t : ℕ) (r : Bool), t ≤ C * (x.size + 1) ∧
      M.fetch (M.step^[t] (M.init x)) = .halt r ∧ (r = true ↔ x ∈ A)

def SieveLaw (a : ℕ → ℕ) : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
    Tendsto (fun N : ℕ =>
      (((range N).filter (fun i => ∀ p ∈ s, ¬ p ∣ a i)).card : ℝ) / N)
      atTop (𝓝 (∏ p ∈ s, (1 - 1 / (p : ℝ))))

noncomputable def expected (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ (range (n + 1)).filter (fun i => 2 ≤ a i ∧ a i ≤ n), 1 / Real.log (a i)

noncomputable def ratio (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (((range n).filter (fun i => a i < n ∧ Nat.Prime (a i))).card : ℝ) / expected a n

/-- 严格递增保证 a i ≥ i，所以比值中的两个有限截断涵盖全部相应项。
分子用严格小于，分母用小于等于，并从 2 开始以避开 log 1。 -/
theorem main :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
      LinearDecider (Set.range a) ∧ SieveLaw a ∧
      (∀ᶠ n in atTop, 0 < expected a n) ∧ ¬ Tendsto (ratio a) atTop (𝓝 1) := by sorry

end OMA.S_mo_233818_c2
