-- corrects: mo-481906
import Mathlib

namespace OMA.S_mo_481906_c2

/-!
原帖评论澄清为选行。给出从 CLIQUE 到最小秩阈值判定的显式多项式归约。
图用邻接位矩阵表示，团要求不同顶点间双向相邻，涵盖通常的无向图。
行列索引只依赖顶点数。每个输出元素是常数或由一个邻接位选择的常数。
求出最优行集后可用消元判定阈值，因此该归约也适用于搜索问题。
-/

def clique {n : ℕ} (G : Fin n → Fin n → Bool) (k : ℕ) : Prop :=
  ∃ t : Finset (Fin n), t.card = k ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → G i j = true

noncomputable def feasible {I J : Type} [Fintype J] (A : Matrix I J ℚ) (a r : ℕ) : Prop :=
  ∃ s : Finset I, s.card = a ∧
    Module.finrank ℚ (Submodule.span ℚ (A '' (s : Set I))) ≤ r

def copies (n : ℕ) := n * n + 1
abbrev Rows (n : ℕ) := (Fin n × Fin (copies n)) ⊕ (Fin n × Fin n)
abbrev Cols (n : ℕ) := Option (Fin n)

def unitVec {n : ℕ} (i : Cols n) : Cols n → ℚ := Pi.single i 1

def encode {n : ℕ} (G : Fin n → Fin n → Bool) : Matrix (Rows n) (Cols n) ℚ :=
  Sum.elim (fun p => unitVec (some p.1)) (fun p =>
    if p.1 = p.2 then unitVec (some p.1)
    else if G p.1 p.2 then unitVec (some p.1) + unitVec (some p.2)
    else unitVec none)

theorem main : ∀ (n k : ℕ), k ≤ n →
    Fintype.card (Rows n) = n * (n * n + 1) + n * n ∧
    Fintype.card (Cols n) = n + 1 ∧
    k * copies n + k * k ≤ Fintype.card (Rows n) ∧
    (∀ (r : Rows n) (c : Cols n), ∃ (i j : Fin n) (f : Bool → ℚ),
      (∀ b, f b = 0 ∨ f b = 1) ∧
      ∀ G : Fin n → Fin n → Bool, encode G r c = f (G i j)) ∧
    (∀ G : Fin n → Fin n → Bool,
      clique G k ↔ feasible (encode G) (k * copies n + k * k) k) := by
  sorry

end OMA.S_mo_481906_c2
