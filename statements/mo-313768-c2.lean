-- corrects: mo-313768
import Mathlib

/-!
# 整数平均数擦除问题的两个极值
https://mathoverflow.net/questions/313768

将每个终局用剩余数字的任意排列补足到 M 位。前段每位权为 u，后段
每位权为 v。固定字母表 A 时允许重复，故转移只需记录位置与前缀和。
对缺失的字母作容斥后，仅保留合法终局及其排列补全，每个补全贡献一次。
以 M! + 1 为底，正向和反向的最高位分别给出最长步数和最短步数的补数。
另给出无需计算容斥和的下界，分别为 ⌊√M⌋ 和 ⌈M/2⌉。
-/

namespace OMA.S_mo_313768_c2

/-- B 是尚未擦去的数字，i 和 s 是此前擦去的个数与总和，末参数为
还要擦去的个数。只有所有剩余数字均不合条件时才允许停止。 -/
inductive Play : Finset ℕ → ℕ → ℕ → ℕ → Prop
  | stop {B i s} (h : ∀ x ∈ B, ¬ (i + 1) ∣ s + x) : Play B i s 0
  | step {B : Finset ℕ} {i s k x : ℕ} (hx : x ∈ B) (hd : (i + 1) ∣ s + x)
      (rest : Play (B.erase x) (i + 1) (s + x) k) : Play B i s (k + 1)

def canStop (M k : ℕ) : Prop := Play (Finset.Icc 1 M) 0 0 k

/-- 固定 A 的带权转移。幂项一次计入整个后段，求和项的字母表不变。 -/
def transfer (A : Finset ℕ) (u v : ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | r + 1, i, s =>
      (v * ((A.filter fun x => ¬ (i + 1) ∣ s + x).card : ℤ)) ^ (r + 1) +
      ∑ x ∈ A, if (i + 1) ∣ s + x then
        u * transfer A u v r (i + 1) (s + x) else 0

def evalSum (M u v : ℕ) : ℕ :=
  let I := Finset.Icc 1 M
  (∑ D ∈ I.powerset, (-1 : ℤ) ^ D.card * transfer (I \ D) u v M 0 0).toNat

def shortest (M : ℕ) : ℕ :=
  let b := M.factorial + 1
  M - Nat.log b (evalSum M 1 b)

def longest (M : ℕ) : ℕ :=
  let b := M.factorial + 1
  Nat.log b (evalSum M b 1)

theorem main : ∀ M : ℕ, 1 < M →
    IsLeast {k | canStop M k} (shortest M) ∧
    IsGreatest {k | canStop M k} (longest M) ∧
    M < (shortest M + 1) ^ 2 ∧ M ≤ 2 * longest M := by sorry

end OMA.S_mo_313768_c2
