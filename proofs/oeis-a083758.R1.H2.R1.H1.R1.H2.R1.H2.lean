import OMAReductions.R_oeis_a083758_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! # Residues of decimal factors and their carry into the prefix -/

open OMA.S_oeis_a083758

private lemma otherResidue (p r s : ℕ) (hp : p.Prime) (hl : 150 < p) (hu : p ≤ 300)
    (hs : s < 1000) (he : (r*s)%1000 = p) :
    r.Coprime 1000 ∧ s = ((r:ZMod 1000)⁻¹ * p).val := by
  have hc : p.Coprime 1000 := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    have hd : p ∣ 10^3 := h
    have := Nat.le_of_dvd (by decide : 0 < 10) (hp.dvd_of_dvd_pow hd)
    omega
  have hmod : r*s ≡ p [MOD 1000] := he.trans (Nat.mod_eq_of_lt (by omega : p < 1000)).symm
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [Nat.cast_mul] at hz
  have hun : IsUnit ((r:ZMod 1000)*s) := hz.symm ▸ (ZMod.isUnit_iff_coprime _ _).mpr hc
  have hr : IsUnit (r:ZMod 1000) := isUnit_of_mul_isUnit_left hun
  refine ⟨(ZMod.isUnit_iff_coprime _ _).mp hr,?_⟩
  rw [← hz,← mul_assoc,ZMod.inv_mul_of_unit _ hr,one_mul,ZMod.val_natCast,Nat.mod_eq_of_lt hs]

theorem OMA.solution : OMA.R_oeis_a083758_R1_H2_R1_H1_R1_H2_R1.H2 := otherResidue
