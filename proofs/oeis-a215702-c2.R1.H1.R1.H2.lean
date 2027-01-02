import OMAReductions.R_oeis_a215702_c2_R1_H1_R1
import Mathlib

namespace LocalFermat

lemma root_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (u : (ZMod p)ˣ) :
    (u : ZMod p)^4096 = -1 ↔ orderOf u = 8192 := by
  rw [← orderOf_units]
  constructor
  · intro h
    apply orderOf_eq_prime_pow (p:=2) (n:=12)
    · change (u : ZMod p)^4096 ≠ 1
      rw [h]
      intro e
      have t : 1 + 1 = (0:ZMod p) := by nth_rw 1 [← e]; exact neg_add_cancel _
      exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa [one_add_one_eq_two] using t)))
    · change (u : ZMod p)^8192 = 1
      rw [show 8192 = 4096*2 by decide,pow_mul,h,neg_sq,one_pow]
  · intro ord
    have eq : ((u : ZMod p)^4096)^2 = 1 := by
      rw [← pow_mul,show 4096*2=8192 by decide,← ord]
      exact pow_orderOf_eq_one _
    refine (sq_eq_one_iff.mp eq).resolve_left fun h => ?_
    have dvd := orderOf_dvd_of_pow_eq_one h
    rw [ord] at dvd
    exact (by decide : ¬ 8192 ∣ 4096) dvd

end LocalFermat

theorem OMA.solution : OMA.R_oeis_a215702_c2_R1_H1_R1.H2 := by
  classical
  intro p pr hp
  have : Fact p.Prime := ⟨pr⟩
  simp_rw [LocalFermat.root_iff hp]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  by_cases d : 8192 ∣ p-1
  · have e : 8192 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; exact d
    rw [if_pos d, IsCyclic.card_orderOf_eq_totient e]
    exact (Nat.totient_prime_pow_succ Nat.prime_two 12).trans (by decide)
  · rw [if_neg d,Finset.card_eq_zero]
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    intro eq
    exact d (eq ▸ ZMod.orderOf_units_dvd_card_sub_one u)
