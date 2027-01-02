-- corrects: mse-4781908
import Mathlib

/-!
https://math.stackexchange.com/questions/4781908
原题要求大图上的近似解。每轮扫描所有顶点，选择闭邻域覆盖剩余顶点最多者，
平局取编号最小者。至多运行 n 轮。允许两个支配集相同，交集照常计费。
对任意可行解比较，给出 3/2 × (⌊log₂ n⌋ + 1) 近似保证。
-/

namespace OMA.S_mse_4781908_c2
open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def dominates (S : Finset (Fin n)) : Prop :=
  ∀ v, ∃ u ∈ S, u = v ∨ G.Adj u v

def hit (U : Finset (Fin n)) (u : Fin n) :=
  U.filter fun v => u = v ∨ G.Adj u v

def pick (U : Finset (Fin n)) (h : U.Nonempty) : Fin n :=
  let score := fun u => (hit G U u).card
  let best := univ.filter fun u => score u = univ.sup score
  best.min' (by
    obtain ⟨x, hx⟩ := h
    obtain ⟨a, ha, hm⟩ := exists_max_image univ score ⟨x, mem_univ x⟩
    exact ⟨a, mem_filter.mpr ⟨ha, le_antisymm (le_sup ha) (Finset.sup_le hm)⟩⟩)

def greedy : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, _ => ∅
  | m+1, U =>
    if h : U.Nonempty then
      let a := pick G U h
      insert a (greedy m (U \ hit G U a))
    else ∅

def approx :=
  let S := greedy G n univ
  (S, S)

def cost (A B : Finset (Fin n)) := A.card + B.card + (A ∩ B).card

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let P := approx G
    dominates G P.1 ∧ dominates G P.2 ∧
    ∀ A B, dominates G A → dominates G B →
      2 * cost P.1 P.2 ≤ 3 * (Nat.log 2 n + 1) * cost A B := by sorry

end OMA.S_mse_4781908_c2
