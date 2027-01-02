import OMAStatements.S_oeis_a087553_c2
import Mathlib.Init

open OMA.S_oeis_a087553_c2

private def test (r : Nat) : Bool :=
  decide (10 ≤ r*r ∧ r*r % 10 ≠ 0) && scan (r*r) (r*r)

private theorem spec (r : Nat) : test r = true ↔ core r := by
  simp [test, core, and_assoc]

private theorem small : ∀ i : Fin 200,
    test i.val = true ↔ i.val = 11 ∨ i.val = 26 ∨ i.val = 111 := by
  decide +kernel

private theorem large :
    ([1111,11111,105462,111111,1111111,11111111,111111111] : List Nat).all test = true := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a087553_c2.main := by
  constructor
  · intro r hr
    rw [← spec]
    exact small ⟨r,hr⟩
  · intro r hr
    apply (spec r).mp
    exact List.all_eq_true.mp large r hr
