-- corrects: mo-151192
import Mathlib

/-!
# 连续说谎次数受限时的最小候选集
原题为 Borislav Stanimirov 的 https://mathoverflow.net/questions/151192 。
叶数刻画源自 Gábor Tardos 在 Minipolymath4 第二讨论串的第 12 条评论
（https://polymathprojects.org/2012/07/13/minipolymath4-project-second-research-thread/）。

Fin N 重新编号了 1 到 N。年龄是从最近一次真话起连续说谎的次数，
超过 k 即永久排除。Wins 表示存在有限自适应策略，允许在不同分支分别停止。

答案用 k+2 个非负整数的向量递推。前 k+1 项依次统计距根至多
0,…,k 的叶数，末项是各结点下方距离至多 k+1 的叶数的最大值。
合并时将两列累积叶数相加并右移，峰值还要计入新根的负荷。
只需合并逐项极小的向量。每项至多 2^(k+1)，故至多有
(2^(k+1)+1)^(k+2) 个向量。递推与候选集大小、问题和答复均无关。
取前 k+1 项全零的最小峰值减一，即为所有 N 的统一最优值。
-/

namespace OMA.S_mo_151192_c2

abbrev State (N : ℕ) := Fin N → ℕ
abbrev Query (N : ℕ) := Fin N → Bool

def move {N : ℕ} (k : ℕ) (a : State N) (q : Query N) (b : Bool) : State N :=
  fun x => if k < a x then a x else if q x = b then 0 else a x + 1

def live {N : ℕ} (k : ℕ) (a : State N) : Finset (Fin N) :=
  Finset.univ.filter fun x => a x ≤ k

inductive Wins (k N s : ℕ) : State N → Prop
  | stop (a) : (live k a).card ≤ s → Wins k N s a
  | ask (a) (q : Query N) : Wins k N s (move k a q false) →
      Wins k N s (move k a q true) → Wins k N s a

abbrev Profile (k : ℕ) := (Fin (k+1) → ℕ) × ℕ

def tip (k : ℕ) : Profile k := (fun _ => 1, 1)

def countAt {k : ℕ} (p : Profile k) (i : ℕ) : ℕ :=
  if h : i ≤ k then p.1 ⟨i, Nat.lt_succ_of_le h⟩ else 0

def fork {k : ℕ} (p q : Profile k) : Profile k :=
  (fun i => if i.val = 0 then 0 else countAt p (i.val-1) + countAt q (i.val-1),
   max (max p.2 q.2) (countAt p k + countAt q k))

def frontier {k : ℕ} (S : Finset (Profile k)) : Finset (Profile k) :=
  S.filter fun p => ∀ q ∈ S, (q.2 ≤ p.2 ∧ ∀ i, q.1 i ≤ p.1 i) → q = p

def expand {k : ℕ} (S : Finset (Profile k)) : Finset (Profile k) :=
  let F := frontier S
  S ∪ (F ×ˢ F).image (fun z => fork z.1 z.2)

def closure {k : ℕ} : ℕ → Finset (Profile k) → Finset (Profile k)
  | 0, S => S
  | n+1, S => let T := expand S
              if T = S then S else closure n T

def profiles (k : ℕ) : Finset (Profile k) :=
  closure ((2^(k+1)+1)^(k+2)) {tip k}

def costs (k : ℕ) : Finset ℕ :=
  ((profiles k).filter fun p => p.1 = 0).image Prod.snd

def answer (k : ℕ) : ℕ := (costs k).min.untopD 0 - 1

theorem main : ∀ k N s : ℕ, Wins k N s 0 ↔ min N (answer k) ≤ s := by sorry

end OMA.S_mo_151192_c2
