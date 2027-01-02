import OMAReductions.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro a b w hw anchors x hx xb
  let z := w * (x/w+1)
  have hz : z + x%w = x+w := by
    unfold z
    rw [mul_add,mul_one]
    have := Nat.mod_add_div x w
    omega
  have rem := Nat.mod_lt x hw
  let y := min z b
  have xy : x < y := lt_min (by omega) xb
  have yu : y ≤ x+w := (min_le_left z b).trans (by omega)
  have grid : w ∣ y ∨ y = b := by
    rcases le_total z b with h|h
    · left
      rw [show y=z from min_eq_left h]
      exact dvd_mul_right _ _
    · exact Or.inr (min_eq_right h)
  obtain ⟨p,q,hp,hq,py,yq,g⟩ := anchors y (hx.trans_lt xy) (min_le_right _ _) grid
  rcases lt_or_ge x p with h|h
  · exact ⟨p,hp,h,py.trans yu⟩
  · exact ⟨q,hq,xy.trans_le yq,by omega⟩
