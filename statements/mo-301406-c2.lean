-- corrects: mo-301406
import Mathlib

namespace OMA.S_mo_301406_c2
open Finset
noncomputable section
open scoped Classical

abbrev V (n : ℕ) := Finset (Fin n)
abbrev Edge (n : ℕ) := {e : V n // e.card = 2}
variable {n : ℕ}

/-! 每个无序点对独立地以概率 p 加入边表。每对只试一次，故所得图为简单图。 -/
def trials (n : ℕ) : List (Edge n) := (univ : Finset (Edge n)).toList

def mean (p : ℝ) (f : List (Edge n) → ℝ) :
    List (Edge n) → List (Edge n) → ℝ
  | [], g => f g
  | e :: es, g => (1-p) * mean p f es g + p * mean p f es (e :: g)

def hit (B : V n) (e : Edge n) (v : Fin n) : ℕ :=
  if e.val ⊆ B ∧ v ∈ e.val then 1 else 0

def deg (B : V n) : List (Edge n) → Fin n → ℕ
  | [], _ => 0
  | e :: g, v => deg B g v + hit B e v

/-- A 是已固定的顶点，只有 B 中其余顶点需要满足度数下界。 -/
def good (g : List (Edge n)) (A B : V n) (k : ℕ) : Prop :=
  ∀ v ∈ B, v ∉ A → k ≤ deg B g v

/-- S 是非空 k-core，且不存在非空 (k+1)-core。包括无边图的 k=0 情形。 -/
def last (g : List (Edge n)) (k : ℕ) (S : V n) : Prop :=
  S.Nonempty ∧ good g ∅ S k ∧
  (∀ T, good g ∅ T k → T ⊆ S) ∧
  ∀ T, good g ∅ T (k+1) → T = ∅

def mass (n : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  mean p (fun g => if ∃ k S, last g k S ∧ S.card = m then 1 else 0) (trials n) []

/-! 度数向量动态规划。状态只记录 B 内各点的累计度数。 -/
def degrees (p : ℝ) (A B : V n) (l : ℕ) :
    List (Edge n) → (Fin n → ℕ) → ℝ
  | [], d => if ∀ v ∈ B, v ∉ A → l ≤ d v then 1 else 0
  | e :: es, d => (1-p) * degrees p A B l es d +
      p * degrees p A B l es (fun v => d v + hit B e v)

def D (p : ℝ) (A B : V n) (l : ℕ) : ℝ :=
  degrees p A B l (trials n) (fun _ => 0)

/-- 按区间 [A,B] 内最大可扩张集 T 分解。余项只需更小的区间 [T,B]。
    r 是递推步数，l ≤ k。 -/
def residual (p : ℝ) (B : V n) (l k : ℕ) : ℕ → V n → ℝ
  | 0, _ => 0
  | r+1, A => D p A B l -
      ∑ T ∈ B.powerset.filter (fun T => A ⊂ T),
        D p A T k * residual p B l k r T

def law (n : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range ((trials n).length + 1),
    ∑ S ∈ (univ : V n).powerset.filter (fun S => S.Nonempty ∧ S.card = m),
      residual p S k (k+1) (n+1) ∅ * residual p univ 0 k (n+1) S

def outsideMass (n : ℕ) (p : ℝ) (c : ℕ) : ℝ :=
  mean p (fun g => if ∃ k S, last g k S ∧ (univ \ S).card = c then 1 else 0) (trials n) []

/-- 完整分布及恰有 c 个顶点在核外的概率。 -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
    (∀ m, mass n p m = law n p m) ∧
    (∀ c : ℕ, c ≤ n → outsideMass n p c = law n p (n-c)) ∧
    (∑ m ∈ range (n+1), law n p m) = 1 := by sorry

end
end OMA.S_mo_301406_c2
