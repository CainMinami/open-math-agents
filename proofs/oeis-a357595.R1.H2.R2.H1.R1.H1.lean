import OMAReductions.R_oeis_a357595_R1_H2_R2_H1_R1
import Mathlib

open Finset OMA.S_oeis_a357595 OMA.R_oeis_a357595_R1

private theorem lateD : ∀ N d i : ℕ, 1 < d → N ≤ i → i+1 < 2*N →
    N < a (i+1) → d ∣ i+1+a i →
    ∀ z : ℕ, 0 < z → z ≤ N → d ∣ z → z ∈ pre (2*N) := by
  intro N d i hd hi ht hhigh hj z hz hle hdz
  have hlen := (inv (i+1)).2.2
  have hlast : (pre (i+1)).getLastD 0 = a i := by
    rw [pre_succ]
    exact List.getLastD_concat
  have hne : pre (i+1) ≠ [] := by intro h; simp [h] at hlen
  by_contra hab
  have hsub : ∀ k l : ℕ, k ≤ l → z ∈ pre k → z ∈ pre l := by
    intro k l h
    induction h with
    | refl => exact id
    | step _ ih =>
      rw [pre_succ]
      exact fun h => List.mem_append_left _ (ih h)
  have hmiss : z ∉ pre (i+1) := fun h => hab (hsub _ _ ht.le h)
  have hg : 1 < z.gcd (i+1+a i) := hd.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hz) (Nat.dvd_gcd hdz hj))
  have hv : a (i+1) ≤ z := by
    change OMA.S_oeis_a357595.next (pre (i+1)) ≤ z
    unfold OMA.S_oeis_a357595.next
    rw [if_neg hne,hlen,hlast]
    exact Nat.sInf_le ⟨hz,hmiss,by omega,hg⟩
  omega

theorem OMA.solution : OMA.R_oeis_a357595_R1_H2_R2_H1_R1.H1 := lateD
