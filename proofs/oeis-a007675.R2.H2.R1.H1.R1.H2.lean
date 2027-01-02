import OMAReductions.R_oeis_a007675_R2_H2_R1_H1_R1
import Mathlib

/-! Fermat quotients at primorial residues. -/

open OMA.S_oeis_a007675

theorem OMA.solution : OMA.R_oeis_a007675_R2_H2_R1_H1_R1.H2 := by
  intro q hq F hmul hshift a ha
  let A : (ZMod q)ˣ := Units.mk0 (a : ZMod q) ha
  let G := fun i : (ZMod q)ˣ => F (i : ZMod q).val
  let T := fun i : (ZMod q)ˣ => ((a * (i : ZMod q).val / q : ℕ) : ZMod q) /
    ((a : ZMod q) * i)
  have step (i : (ZMod q)ˣ) : F a + G i = G (A*i) - T i := by
    have hi : ((i : ZMod q).val : ZMod q) ≠ 0 := by
      rw [ZMod.natCast_zmod_val]
      exact i.ne_zero
    have hprod : ((A*i : (ZMod q)ˣ) : ZMod q) = ↑(a * (i : ZMod q).val) := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val]
      rfl
    have he : a * (i : ZMod q).val =
        ((A*i : (ZMod q)ˣ) : ZMod q).val + q*(a*(i : ZMod q).val / q) := by
      rw [hprod, ZMod.val_natCast, Nat.mod_add_div]
    have hcast : (((A*i : (ZMod q)ˣ) : ZMod q).val : ZMod q) = (a : ZMod q) * i := by
      rw [ZMod.natCast_zmod_val]
      rfl
    have hne : (((A*i : (ZMod q)ˣ) : ZMod q).val : ZMod q) ≠ 0 := by
      rw [ZMod.natCast_zmod_val]
      exact (A*i).ne_zero
    unfold G T
    rw [← hmul a _ ha hi]
    conv_lhs => rw [he]
    rw [hshift _ _ hne, hcast]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => step i)
  have hperm : (∑ i, G (A*i)) = ∑ i, G i := Equiv.sum_comp (Equiv.mulLeft A) G
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hperm,Finset.sum_const,
    Finset.card_univ,ZMod.card_units,nsmul_eq_mul,Nat.cast_sub hq.out.pos,
    ZMod.natCast_self,Nat.cast_one] at hsum
  change F a = ∑ i, T i
  linear_combination -hsum
