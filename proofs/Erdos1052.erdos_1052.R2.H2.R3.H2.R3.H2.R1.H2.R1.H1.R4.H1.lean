import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R4.H1 := by
  intro a c S ha hc hS u hu
  have ho : ∀ s ∈ S, Odd s := fun s hs => (hS s hs).1.odd_of_ne_two (by
    rintro rfl
    exact (hS 2 hs).2 ((dvd_pow_self 2 ha.ne').mul_right c))
  refine (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 ((Nat.Coprime.pow_left _
    (Nat.coprime_two_left.2 (hc.mul (Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
      ho)))).dvd_of_dvd_mul_right ?_)
  rw [show 2 ^ (a + 1) * (c * ∏ s ∈ S, s) = 2 * (2 ^ a * c) * ∏ s ∈ S, s by ring, ← hu,
    ← Finset.prod_const]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun s hs => (odd_one.add_odd (ho s hs)).two_dvd).mul_left u
