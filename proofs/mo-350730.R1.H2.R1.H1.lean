import OMAReductions.R_mo_350730_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_mo_350730_R1_H2_R1.H1 := by
  intro p _ hp
  subst p
  refine ⟨1, 1, by decide, ?_⟩
  change IsPrimitiveRoot (↑(1 * 1 : ℕ) : ZMod 2) 1
  simpa only [one_mul, Nat.cast_one] using (IsPrimitiveRoot.one (M := ZMod 2))
