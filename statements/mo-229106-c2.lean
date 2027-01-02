-- corrects: mo-229106
import Mathlib

/-!
精确均匀采样。随机源为一次均匀的有界整数抽取，抽取范围由 total 计算。
以大整数算术操作计费，包含比较、整除和乘法。binom 的两个连乘各做 k 步，
幂用逐次乘法。每项包括幂的 k 步、两个 binom 的
连乘（下降阶乘每步一次减法和一次乘法，阶乘每步一次乘法），
另计两次整除、两次乘法、一次累加及循环开销。total 同样按较大的 k+1 收费。
搜索每轮算一次 mass，另计 10 次操作。每坐标另算两次 mass 并预留
30 次操作用于分支、下标和输出。初始费用含 total、抽取和半径位长计算。
随机源也可用等长随机位拒绝采样实现，取 total-1 的位长，期望少于两轮。
-/

namespace OMA.S_mo_229106_c2

def binom (n k : ℕ) := n.descFactorial k / k.factorial

def total (d r : ℕ) :=
  ∑ k ∈ Finset.range (d+1), 2^k * binom d k * binom r k

def mass (d n : ℕ) :=
  ∑ k ∈ Finset.range (d+1), 2^k * binom d k * binom n (k+1)

def fee (d : ℕ) :=
  ∑ k ∈ Finset.range (d+1), (k + 3*k + 3*(k+1) + 10)

def search (d u : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | f+1, lo, hi =>
    let m := (lo+hi)/2
    let next := if u < mass d m then search d u f lo m else search d u f m hi
    (next.1, next.2 + fee d + 10)

def split (d r u : ℕ) : ℤ × ℕ × ℕ :=
  let b := mass d r
  let v := if u < b then u else u-b
  let p := search d v r.size 0 (r+1)
  let a : ℤ := ↑(r-p.1)
  (if u < b then -a else a, v - mass d p.1, p.2 + 2 * fee d + 30)

def decode : (d : ℕ) → ℕ → ℕ → (Fin d → ℤ) × ℕ
  | 0, _, _ => (Fin.elim0, 0)
  | d+1, r, u =>
    let p := split d r u
    let q := decode d (r-p.1.natAbs) p.2.1
    (Fin.cons p.1 q.1, p.2.2 + q.2)

def inside {d : ℕ} (r : ℕ) (x : Fin d → ℤ) := (∑ i, (x i).natAbs) ≤ r

/-- 每个合法点恰占均匀种子空间中的一个种子，且所有种子都输出合法点。
给出位长界、随机位单轮接受率大于一半、连乘中间数上界，
以及使用均匀整数源时的最坏情形算术操作数。 -/
theorem main : ∀ d r : ℕ,
    0 < total d r ∧ total d r ≤ 2 ^ ((r.size+2)*d) ∧
    (total d r ≤ 2 ^ (total d r - 1).size ∧
      2 ^ (total d r - 1).size < 2 * total d r) ∧
    (∀ n k : ℕ, n ≤ r+d+1 → k ≤ d+1 →
      n.descFactorial k ≤ 2 ^ ((d+r.size+2)*(d+1)) ∧
      k.factorial ≤ 2 ^ ((d+r.size+2)*(d+1))) ∧
    (∀ u : Fin (total d r), inside r (decode d r u.val).1 ∧
      fee d + r.size + 2 + (decode d r u.val).2 ≤
        (d+1) * (r.size+4) * (20 * (d+2)^2 + 30)) ∧
    ∀ x : Fin d → ℤ, inside r x → ∃! u : Fin (total d r), (decode d r u.val).1 = x := by
  sorry

end OMA.S_mo_229106_c2
