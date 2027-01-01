-- corrects: mo-25494
import Mathlib

namespace OMA.S_mo_25494_c2

/-!
正方形均匀网格，每格沿反对角线剖分。每个三角形以直角顶点为起点，
取两条直角边上的节点差。P1 梯度内积乘面积后，网格步长抵消，
每条边的权重为该三角形电导率的一半。共享边分别计入相邻单元。
四边均为空气，电极以外零法向电流为自然边界条件，弱式无额外边界项。
第一边上的点电极用带符号节点电流表示。参考节点仅用于选取电势零点。
-/

abbrev Node (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Edge (n : ℕ) := Cell n × Bool × Bool

def base {n : ℕ} (e : Edge n) : Node n :=
  if e.2.1 then (e.1.1.succ, e.1.2.succ) else (e.1.1.castSucc, e.1.2.castSucc)

def tip {n : ℕ} (e : Edge n) : Node n :=
  if e.2.2 then (e.1.1.succ, e.1.2.castSucc) else (e.1.1.castSucc, e.1.2.succ)

noncomputable def form {n : ℕ} (σ : Cell n → Bool → ℝ)
    (u v : Node n → ℝ) : ℝ :=
  ∑ e : Edge n, σ e.1 e.2.1 / 2 * (u (tip e) - u (base e)) * (v (tip e) - v (base e))

def Solves {n : ℕ} (σ : Cell n → Bool → ℝ) (I : Fin (n+1) → ℝ)
    (u : Node n → ℝ) : Prop :=
  ∀ v : Node n → ℝ, form σ u v = ∑ i, I i * v (i, 0)

theorem main : ∀ (n : ℕ), 0 < n →
    ∀ (σ : Cell n → Bool → ℝ), (∀ t b, 0 < σ t b) →
    ∀ (I : Fin (n+1) → ℝ) (p : Node n),
    ((∃ u, Solves σ I u) ↔ ∑ i, I i = 0) ∧
    ((∑ i, I i = 0) → ∃! u, Solves σ I u ∧ u p = 0) ∧
    ∀ u, Solves σ I u → ∀ w, Solves σ I w ↔ ∃ c : ℝ, ∀ q, w q = u q + c := by
  sorry

end OMA.S_mo_25494_c2
