import OMAReductions.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Divisor witnesses suffice to certify minimality. -/

open OMA.R_oeis_a307244_R1

theorem certify_step :
    ∀ m d t : ℕ, 0 < d → d = orderOf (3 : ZMod m) →
    m < 1+d*t → 3^(d*t) ≡ 1 [MOD m*(1+d*t)] →
    (∀ j < t, m < 1+d*j → ∃ z : ℕ, z ∣ m*(1+d*j) ∧ ¬ 3^(d*j) ≡ 1 [MOD z]) →
    sInf {k : ℕ | m < k ∧ 3^(k-1) ≡ 1 [MOD m*k]} = 1+d*t := by
  intro m d t hd horder hlt hsol hprev
  let S := {k : ℕ | m < k ∧ 3^(k-1) ≡ 1 [MOD m*k]}
  have hm : 1+d*t ∈ S := ⟨hlt, by simpa only [Nat.add_sub_cancel_left] using hsol⟩
  have hn : S.Nonempty := ⟨_,hm⟩
  apply le_antisymm (Nat.sInf_le hm)
  obtain ⟨hk,hk'⟩ : m < sInf S ∧ 3^(sInf S - 1) ≡ 1 [MOD m * sInf S] :=
    Nat.sInf_mem hn
  have hdiv : d ∣ sInf S - 1 := horder ▸ order_dvd_of_sol hk'
  obtain ⟨j,hj⟩ := hdiv
  have hj' : sInf S = 1+d*j := by omega
  by_cases h : j < t
  · obtain ⟨z,hz,hbad⟩ := hprev j h (by omega)
    rw [hj,hj'] at hk'
    exact (hbad (Nat.ModEq.of_dvd hz hk')).elim
  · change 1 + d*t ≤ sInf S
    rw [hj']
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem OMA.solution : OMA.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := certify_step
