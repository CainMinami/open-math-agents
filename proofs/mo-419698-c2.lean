import OMAStatements.S_mo_419698_c2
import Mathlib
open OMA.S_mo_419698_c2 Finset
lemma transfer {A S : Type} [Fintype A] (step : S → A → S) (finish : S → ℕ)
    (l : ℕ) (s : S) :
    dp step finish l s = ∑ w : Fin l → A, finish (walk step w s) := by
  induction l generalizing s with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ l ih =>
    let e := Fin.consEquiv (n:=l) (fun _ => A)
    rw [←Equiv.sum_comp e, Fintype.sum_prod_type, dp]
    simp only [ih, walk, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

lemma seenLetters {n l : ℕ} (w : Fin l → Fin n) (s : State n) (x : Fin n) :
    x ∈ (walk readLetter w s).seen ↔ x ∈ s.seen ∨ ∃ i, w i = x := by
  induction l generalizing s with
  | zero => simp [walk]
  | succ l ih =>
    rw [walk, ih, Fin.exists_fin_succ]
    simp only [readLetter, mem_insert, eq_comm (a:=x)]
    tauto
theorem OMA.solution : type_of% @OMA.S_mo_419698_c2.main := by
  intro n
  have h (D : Finset ℕ) : beta n D = dp readLetter (terminal D) n (start n) := by
    unfold beta
    rw [card_filter, transfer]
    apply sum_congr rfl
    intro w _
    have all : (walk readLetter w (start n)).seen = univ ↔ Function.Bijective w := by
      rw [eq_univ_iff_forall, Fintype.bijective_iff_surjective_and_card]
      simp [seenLetters, start, Function.Surjective]
    simp only [terminal, all]
  simp only [h]
