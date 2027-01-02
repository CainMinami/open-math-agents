import OMAStatements.S_oeis_a355461_c2
import Mathlib.Init

open OMA.S_oeis_a355461_c2

private def r (i : Fin 12) : Nat :=
  [1,1,3,1,1,1,3,1,19,3,11,7].getD i.val 0

private def m (i : Fin 12) : Nat :=
  [1,3,1,5,7,13,5,17,1,7,3,5].getD i.val 0

private theorem small : ∀ (i : Fin 12) (d : Fin 36),
    d.val*d.val ∣ listed i → d.val = 1 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a355461_c2.main := by
  have table : ∀ i, 0 < r i ∧ 0 < m i ∧ r i % 2 = 1 ∧ m i % 2 = 1 ∧
      listed i = r i ^ 2 * m i ^ 2 + 4*r i := by decide +kernel
  have sizes : ∀ i, 0 < listed i ∧ listed i ≤ 1253 ∧ listed i % 8 = 5 := by
    decide +kernel
  intro i
  obtain ⟨hp,hl,hc⟩ := sizes i
  refine ⟨⟨r i,m i,table i⟩,hc,?_⟩
  intro d hd
  have hs := Nat.le_of_dvd hp hd
  have hb : d < 36 := by
    by_cases h : 36 ≤ d
    · have he := Nat.mul_le_mul h h
      omega
    · omega
  exact small i ⟨d,hb⟩ hd
