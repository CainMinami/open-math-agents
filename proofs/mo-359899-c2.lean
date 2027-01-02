import OMAStatements.S_mo_359899_c2
import Mathlib
open OMA.S_mo_359899_c2 Finset
lemma transfer {A S : Type} [Fintype A] (step : S → A → S) (finish : S → ℕ)
    (l : ℕ) (s : S) :
    dp step finish l s = ∑ w : Fin l → A, finish (walk step w s) := by
  induction l generalizing s with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ l ih =>
    let e := Fin.consEquiv (n:=l) (fun _ => A)
    rw [←Equiv.sum_comp e, Fintype.sum_prod_type, dp]
    simp only [ih, walk, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

lemma totalRows {n l : ℕ} (t : Bool) (b : Fin l → Row n) (s : State n) :
    (walk (nextRow t) b s).total = s.total + ∑ i, blacks (b i) := by
  induction l generalizing s with
  | zero => simp [walk]
  | succ l ih =>
    rw [walk, ih, Fin.sum_univ_succ]
    simp only [nextRow, add_assoc]
theorem OMA.solution : type_of% @OMA.S_mo_359899_c2.main := by
  intro n t k
  rw [card_filter, transfer]
  apply sum_congr rfl
  intro b _
  simp only [finish, totalRows, start, zero_add]
  rfl
