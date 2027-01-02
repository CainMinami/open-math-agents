import OMAReductions.R_oeis_a293663_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a293663_R1_H2_R1.H2 := by
  intro m hm hd hall
  have h47 : IsPrimitiveRoot (10 : ZMod 47) 46 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) ?_
    have h : ∀ i : Fin 46, 0 < i.val → (10 : ZMod 47)^i.val ≠ 1 := by decide +kernel
    exact fun j hj hj' => h ⟨j,hj'⟩ hj
  have h59 : IsPrimitiveRoot (10 : ZMod 59) 58 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) ?_
    have h : ∀ i : Fin 58, 0 < i.val → (10 : ZMod 59)^i.val ≠ 1 := by decide +kernel
    exact fun j hj hj' => h ⟨j,hj'⟩ hj
  have h61 : IsPrimitiveRoot (10 : ZMod 61) 60 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) ?_
    have h : ∀ i : Fin 60, 0 < i.val → (10 : ZMod 61)^i.val ≠ 1 := by decide +kernel
    exact fun j hj hj' => h ⟨j,hj'⟩ hj
  have ha := hall 47 (by decide) (by decide) (by omega) h47
  have hb := hall 59 (by decide) (by decide) (by omega) h59
  have hc := hall 61 (by decide) (by decide) hm h61
  rw [show 36978480 = Nat.lcm (Nat.lcm (Nat.lcm 11088 (47-1)) (59-1)) (61-1) by decide]
  exact Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd hd ha) hb) hc
