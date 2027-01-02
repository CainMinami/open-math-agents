import OMAStatements.S_oeis_a397806_c2
import Mathlib.Init

open OMA.S_oeis_a397806_c2


private theorem failed (x y z : Rat) (h : valid x y z) :
    ∃ l ∈ outputs x y z, [x,y,z] ≠ l := by
  obtain ⟨_,_,_,xy,xz,yz⟩ := h
  by_cases hy : y < 1/2
  · refine ⟨run x y z, by simp [outputs], ?_⟩
    rw [run, if_pos hy]
    unfold insertThird
    split
    · simp [xz]
    · split <;> simp [xy]
  · refine ⟨run z y x, by simp [outputs], ?_⟩
    rw [run, if_neg hy]
    unfold insertThird
    split
    · simp [yz]
    · split <;> simp [xz]

theorem OMA.solution : type_of% @OMA.S_oeis_a397806_c2.main := by
  constructor
  · intro x y z h
    obtain ⟨l,hl,bad⟩ := failed x y z h
    have hb : (outputs x y z).count [x,y,z] ≤ (outputs x y z).length :=
      List.count_le_length
    have ne : (outputs x y z).count [x,y,z] ≠ (outputs x y z).length := by
      intro e
      exact bad (List.count_eq_length.mp e l hl)
    have len : (outputs x y z).length = 6 := rfl
    omega
  · refine ⟨1/6,1/2,5/6,?_,?_,?_,?_⟩
    · unfold valid
      decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
