import OMAStatements.S_mo_234862_c2
import Mathlib

namespace W11Bip

open OMA.S_mo_234862_c2

lemma bi_adj {V : Type} (R : V → V → Prop) (a b : V ⊕ V) :
    (biGraph R).Adj a b ↔ match a, b with
      | .inl i, .inr j => R i j
      | .inr j, .inl i => R i j
      | _, _ => False := by
  rcases a with i | i <;> rcases b with j | j <;> simp [biGraph, SimpleGraph.fromRel_adj]

/-- `V ⊕ V ≃ V × Bool`. -/
def sumEquiv (V : Type) : V ⊕ V ≃ V × Bool where
  toFun a := Sum.elim (fun i => (i, false)) (fun j => (j, true)) a
  invFun p := if p.2 then Sum.inr p.1 else Sum.inl p.1
  left_inv a := by rcases a with i | i <;> simp
  right_inv p := by rcases p with ⟨i, b⟩; cases b <;> simp

def iso1 {V : Type} (G : SimpleGraph V) : biGraph G.Adj ≃g tensor G (⊤ : SimpleGraph Bool) where
  toEquiv := sumEquiv V
  map_rel_iff' := by
    intro a b
    rw [bi_adj]
    rcases a with i | i <;> rcases b with j | j <;>
      simp [sumEquiv, tensor, G.adj_comm]

def iso2 : biGraph (fun i j : Fin 2 => i = j) ≃g biGraph (fun i j : Fin 2 => i ≠ j) where
  toEquiv := Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _)
  map_rel_iff' := by
    intro a b
    rw [bi_adj, bi_adj]
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Equiv.swap_apply_def]

end W11Bip

theorem OMA.solution : type_of% @OMA.S_mo_234862_c2.main := by
  refine ⟨fun V G => ⟨W11Bip.iso1 G⟩, ⟨W11Bip.iso2⟩, ?_⟩
  rintro ⟨σ, hσ⟩
  exact ((hσ 0 0).1 rfl) rfl
