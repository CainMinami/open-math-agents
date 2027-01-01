import OMAStatements.S_oeis_a178841_c2
import Mathlib.Init

open OMA.S_oeis_a178841_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a178841_c2.main := by
  constructor
  · refine ⟨fun (a,b,c,d) => (a,c,d,b-c), ?_, ?_⟩
    · rintro ⟨a,b,c,d⟩
      simp [expand3] <;> omega
    · rintro ⟨a,b,c,d⟩
      simp [expand3] <;> omega
  · let extract : V4 → V4 := fun (a,b,c,d,e,f,g,h) =>
      let z := b-c
      (a,c,d-z,g,h,z,f-g-z,e-g-2*z)
    refine ⟨extract, ?_, ?_⟩
    · rintro ⟨a,b,c,d,e,f,g,h⟩
      simp [extract, expand4] <;> omega
    · rintro ⟨a,b,c,d,e,f,g,h⟩
      simp [extract, expand4] <;> omega
