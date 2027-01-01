-- corrects: oeis-a266532
import Mathlib

/-!
https://oeis.org/A266532 的两个完整等式。采用 OEIS 给出的独立算术刻画，
不在此证明这些刻画与几何演化规则等价。原条目已注明等式成立。
-/
namespace OMA.S_oeis_a266532_c2

/-- 从最低位开始编号的二进制 1 位集合。 -/
def supportBits (n : ℕ) : Finset ℕ :=
  if h : n = 0 then ∅ else
    let shifted := (supportBits (n / 2)).map (⟨Nat.succ, Nat.succ_injective⟩ : ℕ ↪ ℕ)
    if n % 2 = 1 then insert 0 shifted else shifted
termination_by n
decreasing_by omega

/-- A159912 是奇数下标处 A038573 的部分和。 -/
def a159912 (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (2 ^ (supportBits (2*i+1)).card - 1 : ℕ)

/-- 向外生长的 Y 形牙签总数，采用 A266532 中 Pol 的 A159912 公式。 -/
def a266532 : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 3 * (a159912 (n+1) - (n+1)) / 2

/-- 向外生长的方格自动机，按 A160721 的新增细胞数逐轮累积。 -/
def a160720 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => a160720 (n+1) + 4 * (2 ^ (supportBits (n+1)).card - 1)

/-- A267700 的 Wiseman 二进制包含对。第二个数 i 至多为 n，
第一个正整数用其非空 1 位集合表示，该集合包含于 i 的 1 位集合。 -/
def a267700 (n : ℕ) : ℕ :=
  ((Finset.range (n+1)).sigma fun i =>
    (supportBits i).powerset.erase ∅).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    a266532 n = 1 + 3 * (a160720 n - 1) / 4 ∧
    a266532 n = 1 + 3 * a267700 (n-1) := by sorry

end OMA.S_oeis_a266532_c2
