import OMAReductions.R_oeis_a251239_c2_R1_H4_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a251239_c2_R1_H4_R1.H2 := by
  intro L r x pos
  induction L generalizing r with
  | nil =>
    intro d _ _
    simpa using Nat.le_of_dvd pos d
  | cons b L ih =>
    intro d pair h
    obtain ⟨c,nd⟩ := h b List.mem_cons_self
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show Nat.gcd x b ≠ 1 from nd)
    obtain ⟨dx,db⟩ := Nat.dvd_gcd_iff.mp dq
    obtain ⟨hcop,hpair⟩ := List.pairwise_cons.mp pair
    have bound := ih (r*q) ((c.of_dvd_right db).mul_dvd_of_dvd_of_dvd d dx) hpair
      (fun a ha => by
        obtain ⟨ca,na⟩ := h a (List.mem_cons_of_mem _ ha)
        exact ⟨ca.mul_left ((hcop a ha).of_dvd_left db),na⟩)
    rw [List.map_cons,List.prod_cons,← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r
      (Nat.minFac_le_of_dvd hq.two_le db))) bound

