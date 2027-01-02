import OMAStatements.S_mo_103107_c2
import Mathlib

namespace MO103107C2
open OMA.S_mo_103107_c2

theorem ad_val {k : Type} [Field k] (T : Fin 4 → k) :
    Tlin T (ad (e 1) (e 2)) = -T 2 ∧ eps (e 1) * Tlin T (e 2) = T 2 := by
  constructor
  · simp [Tlin, ad, s4, e, mul, antipode, coT, mulT, mulIdx, mulSgn, antT]
  · simp [Tlin, eps, s4, e, epsT]

end MO103107C2

open OMA.S_mo_103107_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_103107_c2.main := by
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_103107_c2.HopfAxioms
    decide +kernel
  · intro k _ h2
    refine ⟨⟨e 2, fun h => by simpa [e] using congrFun h 2, ?_⟩, ?_⟩
    · intro i l
      fin_cases i <;> fin_cases l <;> simp [s4, coT, e]
    · intro T hT0 hT
      have h1 := hT 1 1
      have h3 := hT 3 1
      have h0 := hT 3 3
      simp [s4, coT] at h1 h3 h0
      have hT2 : T 2 ≠ 0 := by
        intro h
        apply hT0
        funext j
        fin_cases j <;> simp_all
      obtain ⟨ha, hb⟩ := MO103107C2.ad_val T
      rw [ha, hb]
      intro h
      apply hT2
      have : (2 : k) * T 2 = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' h2
      · exact h'
