import OMAStatements.S_oeis_a386921_c2
import Mathlib.Init

open OMA.S_oeis_a386921_c2

private theorem monotoneCount (m i j : Nat) (h : i ≤ j) : count m i ≤ count m j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [count]
    omega

private theorem four (q : Nat) (h : 3 ≤ q) : 4 ≤ count (2*q) (2*q) := by
  have h2 : count (2*q) 2 = 2 := by
    simp [count,show 2 ∣ 2*q from ⟨q,rfl⟩]
  have hq : count (2*q) q = count (2*q) (q-1) + 1 := by
    have hv : q ∣ 2*q := ⟨2,Nat.mul_comm _ _⟩
    have hu := count.eq_2 (2*q) (q-1)
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ q),if_pos hv] at hu
    exact hu
  have hm := count.eq_2 (2*q) (2*q-1)
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ 2*q),if_pos (Nat.dvd_refl _)] at hm
  have h1 := monotoneCount (2*q) 2 (q-1) (by omega)
  have h3 := monotoneCount (2*q) q (2*q-1) (by omega)
  omega

private theorem unitBound (p : Nat) (hp : prime p ∧ 5 ≤ p) : term p ≤ 1/4 := by
  have odd : ¬2 ∣ p := by
    intro h
    have := hp.1.2 2 h
    omega
  have hc : 4 ≤ count (p+1) (p+1) := by
    rw [show p+1 = 2*((p+1)/2) by omega]
    exact four _ (by omega)
  have hr : (4 : Rat) ≤ (count (p+1) (p+1) : Rat) := Rat.natCast_le_natCast.mpr hc
  have hz : 0 < (count (p+1) (p+1) : Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_right _ hz
  unfold term
  rw [Rat.div_mul_cancel (by grind)]
  have hm := Rat.mul_le_mul_of_nonneg_left hr (by decide +kernel : (0 : Rat) ≤ 1/4)
  exact Rat.le_trans (by decide +kernel) hm

theorem OMA.solution : type_of% @OMA.S_oeis_a386921_c2.main := by
  refine ⟨by decide +kernel,?_⟩
  intro ps hp
  refine ⟨fun p h => unitBound p (hp p h),?_⟩
  have hs : 4 * total ps ≤ (ps.length : Rat) := by
    induction ps with
    | nil => simp [total]
    | cons p ps ih =>
      have hu := unitBound p (hp p (by simp))
      have ht := ih (fun q hq => hp q (by simp [hq]))
      rw [total,List.length_cons,Rat.natCast_add]
      grind
  have hb : term 2 + term 3 = 5/6 := by decide +kernel
  rw [total,total]
  grind
