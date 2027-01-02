import OMAStatements.S_mo_326249_c2
import Mathlib
open OMA.S_mo_326249_c2 Finset
lemma transfer {A S : Type} [Fintype A] (step : S → A → S) (finish : S → ℕ)
    (l : ℕ) (s : S) :
    dp step finish l s = ∑ w : Fin l → A, finish (walk step w s) := by
  induction l generalizing s with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ l ih =>
    let e := Fin.consEquiv (n:=l) (fun _ => A)
    rw [←Equiv.sum_comp e, Fintype.sum_prod_type, dp]
    simp only [ih, walk, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

theorem OMA.solution : type_of% @OMA.S_mo_326249_c2.main := by
  intro N
  rw [transfer, card_filter]
  apply sum_congr rfl
  intro a _
  simp only [walk, addRow, done, diff, Fin.sum_univ_four]
  norm_num
  simp only [show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  split_ifs <;> omega
