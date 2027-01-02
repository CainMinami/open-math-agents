import OMAReductions.R_oeis_a377879_R1_H2_R1_H1_R1
import Mathlib

/-! Arithmetic obstructions to a squared largest prime. -/
open ArithmeticFunction Finset

lemma lift_residue (r h u v w : ℕ) (hr : r%24 = u) (hh : h%24 = v)
    (hu : 3 ∣ u+1) (hv : 3 ∣ v) (hw : (v*(u+1)+1)%72 = w) :
    (h*(r+1)+1)%72 = w := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  have h1 := Nat.mod_add_div r 24
  have h2 := Nat.mod_add_div h 24
  have he : h*(r+1)+1 = v*(u+1)+1 + 72*(b*(r/24)+a*(h/24)+8*(h/24)*(r/24)) := by
    rw [hr] at h1
    rw [hh] at h2
    conv_lhs => rw [← h1,← h2]
    calc
      _ = v*(u+1)+1 + 24*(v*(r/24)+(u+1)*(h/24)+24*(h/24)*(r/24)) := by ring
      _ = _ := by rw [ha,hb]; ring
  rw [he, Nat.add_mul_mod_self_left, hw]

lemma residues24 : ∀ r h : Fin 24, r.val%2 = 1 → r.val%3 ≠ 0 →
    (r.val^2+r.val+1)%3 ≠ 0 →
    ((r.val^2+r.val+1)%8 = 1 ∨ (r.val^2+r.val+1)%8 = 7) →
    (h.val*(r.val^2+r.val+1)+r.val)%24 = 8 →
    (r.val = 5 ∧ h.val = 21) ∨ (r.val = 23 ∧ h.val = 9) := by
  decide +kernel

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_oeis_a377879_R1_H2_R1_H1_R1.H2 := by
  intro r h hr h3 hn hf he
  have hφ : (r%24)^2 + r%24 + 1 ≡ r^2+r+1 [MOD 24] :=
    (((Nat.mod_modEq r 24).pow 2).add (Nat.mod_modEq r 24)).add_right 1
  have hm := ((Nat.mod_modEq h 24).mul hφ).add (Nat.mod_modEq r 24)
  have hh3 : ((r%24)^2 + r%24 + 1)%3 = (r^2+r+1)%3 := hφ.of_dvd (by decide : 3 ∣ 24)
  have hh8 : ((r%24)^2 + r%24 + 1)%8 = (r^2+r+1)%8 := hφ.of_dvd (by decide : 8 ∣ 24)
  have hh24 : (h%24*((r%24)^2+r%24+1)+r%24)%24 = 8 := Eq.trans hm he
  rcases residues24 ⟨r%24, Nat.mod_lt _ (by decide)⟩ ⟨h%24, Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 2 ∣ 24)).trans (Nat.odd_iff.mp hr))
    (by dsimp; rw [Nat.mod_mod_of_dvd r (by decide : 3 ∣ 24)]; exact mt Nat.dvd_of_mod_eq_zero h3)
    (by dsimp; rw [hh3]; exact mt Nat.dvd_of_mod_eq_zero hn)
    (by dsimp; rwa [hh8]) hh24 with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨a,b,lift_residue _ _ 5 21 55 a b (by decide) (by decide) (by decide)⟩
  · exact Or.inr ⟨a,b,lift_residue _ _ 23 9 1 a b (by decide) (by decide) (by decide)⟩
