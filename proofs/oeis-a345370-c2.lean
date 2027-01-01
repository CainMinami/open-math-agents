import OMAStatements.S_oeis_a345370_c2
import Mathlib.Init

open OMA.S_oeis_a345370_c2

private def fourth (i j : Fin 4) : Fin 4 :=
  let rows : List (List (Fin 4)) := [[0,1,2,3],[2,3,0,1],[3,2,1,0],[1,0,3,2]]
  (rows.getD i.val []).getD j.val 0

private theorem noTwo (f : Square 2) (h : diagonal f) : False := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have a : f 0 0 ≠ f 0 1 := fun e => h01 (h.1 0 0 1 e)
  have b : f 0 0 ≠ f 1 1 := fun e => h01 (h.2.2.1 0 1 e)
  have c : f 0 1 ≠ f 1 1 := fun e => h01 (h.2.1 1 0 1 e)
  omega

private theorem noThree (f : Square 3) (h : diagonal f) : False := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have a : f 0 0 ≠ f 1 1 := fun e => h01 (h.2.2.1 0 1 e)
  have b : f 0 1 ≠ f 1 1 := fun e => h01 (h.2.1 1 0 1 e)
  have c : f 0 2 ≠ f 1 1 := fun e => h01 (h.2.2.2 0 1 e)
  have d : f 0 0 ≠ f 0 1 := fun e => h01 (h.1 0 0 1 e)
  have e : f 0 0 ≠ f 0 2 := fun g => h02 (h.1 0 0 2 g)
  have g : f 0 1 ≠ f 0 2 := fun t => h12 (h.1 0 1 2 t)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a345370_c2.main := by
  refine ⟨⟨fun _ _ => 0,?_⟩,⟨fourth,?_⟩,?_,?_⟩
  · unfold diagonal
    decide
  · unfold diagonal
    decide +kernel
  · rintro count k ⟨f,h,_⟩
    exact noTwo f h
  · rintro count k ⟨f,h,_⟩
    exact noThree f h
