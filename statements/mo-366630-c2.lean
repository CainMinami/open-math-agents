-- corrects: mo-366630
import Mathlib

/-!
MathOverflow 366630. 对每个偶数长度给出谱矩和大特征值重数的上界。
d 为最大度，B 为每个起点的计数上界。沿游走顺序记录有向边，
判断 trail 时忘掉方向。第二种计数允许任意正的重复段长度阈值。
-/
namespace OMA.S_mo_366630_c2

variable {V : Type}

def edge (e : V × V) : Sym2 V := s(e.1, e.2)

def trail (w : List (V × V)) : Prop := (w.map edge).Nodup

def restricted (l : ℕ) (w : List (V × V)) : Prop :=
  (∀ i (h : i + 1 < w.length), edge w[i] ≠ edge w[i+1]) ∧
  ∀ i j, i < j → j + l ≤ w.length → (w.drop i).take l ≠ (w.drop j).take l

open scoped Classical in
noncomputable def count [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (V × V) → Prop) (x y : V) : ℕ → ℝ
  | 0 => if x = y ∧ P [] then 1 else 0
  | 1 => if G.Adj x y ∧ P [(x,y)] then 1 else 0
  | k + 2 => ∑ z ∈ G.neighborFinset x, count G (fun w => P ((x,z)::w)) z y (k+1)

noncomputable def spectrum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : V → ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues

theorem main :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k d : ℕ) (B : ℝ), 4 ≤ k → Even k → d = G.maxDegree →
      B < (d : ℝ) ^ (k / 2) →
      ((∀ x, count G trail x x k ≤ B) ∨
        (∃ l : ℕ, 0 < l ∧ ∀ x, count G (restricted l) x x k ≤ B)) →
      let M := (Fintype.card V : ℝ) *
        (B + (k : ℝ) * (k - 2 : ℝ) * (d : ℝ) ^ (k - 2))
      (∑ i, |spectrum G i| ^ k) ≤ M ∧
      (0 < Fintype.card V → k * (k - 2) + 1 ≤ d →
        M < (Fintype.card V : ℝ) * (d : ℝ) ^ (k - 1)) ∧
      ∀ t : ℝ, 0 < t →
        ((Finset.univ.filter fun i => t ≤ |spectrum G i|).card : ℝ) * t ^ k ≤ M := by
  sorry

end OMA.S_mo_366630_c2
