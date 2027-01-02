-- corrects: oeis-a286940
import Mathlib

/-!
OEIS A286940，M. F. Hasler 的三进尺规猜想。
https://oeis.org/A286940 及 https://oeis.org/A282317

按原文检验至最后一段 B 首次截空。下文用长度和二进制数表示字，
保留前导零，最低位是最右边的字母。
-/

namespace OMA.S_oeis_a286940_c2

structure Word where
  len : ℕ
  bits : ℕ

def Word.join (s w : Word) : Word :=
  ⟨s.len + w.len, (s.bits <<< w.len) ||| w.bits⟩

/-- 取前 n-1 位并附加 1，位置从 1 起算。 -/
def Word.inc (s : Word) (n : ℕ) : Word :=
  ⟨n, ((s.bits >>> (s.len - (n - 1))) <<< 1) ||| 1⟩

def Word.canInc (s : Word) (n : ℕ) : Prop :=
  0 < n ∧ n ≤ s.len ∧ s.bits.testBit (s.len - n) = false

/-- 不出现终点在新段内的立方。d 是终点右侧的位数，p 是重复单元的长度。
初始字只有一位，每次检查所有新终点就保证了整个字无立方。 -/
def Safe (s w : Word) : Prop :=
  ∀ d p : ℕ, d < w.len → 0 < p → d + 3 * p ≤ s.len + w.len →
    ¬ ∀ i : ℕ, d ≤ i → i < d + 2 * p →
      (s.join w).bits.testBit i = (s.join w).bits.testBit (i + p)

/-- 先尝试复制整个 s。若失败，取可以把 0 改为 1 的最靠右的合法位置。
这等价于在首个立方的终点往左找 0 并反复截断递增，因为改动终点之后
的字母不能消除已出现的立方。 -/
def Greedy (s w : Word) : Prop :=
  Safe s w ∧ (w = s ∨
    (¬ Safe s s) ∧ s.canInc w.len ∧ w = s.inc w.len ∧
    ∀ n : ℕ, w.len < n → s.canInc n → ¬ Safe s (s.inc n))

/-- 一串预言的追加段，同时记录拼接结果及每一步都符合算法的条件。 -/
structure Plan where
  out : Word
  valid : Word → Prop

def atom (w : Word) : Plan := ⟨w, fun s => Greedy s w⟩

def Plan.seq (u v : Plan) : Plan :=
  ⟨u.out.join v.out, fun s => u.valid s ∧ v.valid (s.join u.out)⟩

def start : Word := ⟨1, 0⟩

/-- 第 0 项是初始字 0，第 1 步追加 0，此后追加段以 1 结尾。 -/
def opening : Plan :=
  [1, 3, 2, 7, 15, 13].foldl
    (fun u n => u.seq (atom ((start.join u.out).inc n))) (atom start)

def seed : Word := start.join opening.out

/-- 此后所有预测长度至多 42，故前 n-1 位均取自已经生成的 43 位。
每段仍须通过 Greedy 对当时整个字的检查。 -/
def chunks (ns : List ℕ) : Plan :=
  ns.foldr (fun n u => (atom (seed.inc n)).seq u) ⟨⟨0, 0⟩, fun _ => True⟩

def A : List ℕ := [1, 42, 39, 42, 39, 42, 28]
def B : List ℕ := [42, 39, 42, 39, 35, 7, 32, 7, 35, 7, 32, 7, 35, 7, 32, 4]

def body (k : ℕ) : Plan :=
  chunks (A ++ A ++ [1] ++ B ++ [39] ++ B ++ [39] ++ B.take (B.length - 2 * k))

def block (k : ℕ) : Plan := (body k).seq (atom (seed.inc 28))

/-- 按 A007949 取第 1 至 3^k - 1 个块。由 3 的整除次数可知
下一层的下标序列为两份「本层序列接 k」再接本层序列，即 0,0,1,0,0,1,0,0,...。 -/
def ruler : ℕ → Plan
  | 0 => ⟨⟨0, 0⟩, fun _ => True⟩
  | k + 1 =>
    let u := (ruler k).seq (block k)
    (u.seq u).seq (ruler k)

/-- 第 3^8 个块的最后一段 B 恰好截去全部 16 项。 -/
theorem main : opening.valid start ∧ ((ruler 8).seq (block 8)).valid seed := by sorry

end OMA.S_oeis_a286940_c2
