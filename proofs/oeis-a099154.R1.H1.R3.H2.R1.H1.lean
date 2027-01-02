import OMAReductions.R_oeis_a099154_R1_H1_R3_H2_R1
import Mathlib

open ArithmeticFunction Finset OMA.R_oeis_a099154_R1_H1_R3_H2_R1

namespace RightSmallFactor
private lemma minus_one {m : ℕ} (hp : Nat.Prime m) : liouville m = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

private lemma plus_one {m : ℕ} (hm : 1 < m) (hn : ¬ Nat.Prime m)
    (hr : m < m.minFac ^ 3) : liouville m = 1 := by
  obtain ⟨s,hs,_,h⟩ := semiprime_of_rough_composite hm hn hr
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  calc liouville m = liouville (m.minFac * s) := congrArg _ h
       _ = 1 := by rw [liouville_apply_mul, minus_one hp, minus_one hs]; norm_num

lemma identity {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ)
    (good : ∀ n ∈ S, k^2 < n ∧ n < (k+1)^2 ∧ (k+1)^2 < n.minFac^3) :
    (∑ n ∈ S, liouville n) =
      2*(∑ p ∈ k.primesLE, ((S.filter fun n => p ∣ n).card:ℤ)) - S.card := by
  have each (n : ℕ) (hn : n ∈ S) :
      liouville n = 2 * (∑ p ∈ k.primesLE, if p ∣ n then (1:ℤ) else 0) - 1 := by
    obtain ⟨lo,hi,rough⟩ := good n hn
    have h1 : 1 < n := by nlinarith
    have low : k < n := by nlinarith
    rw [← sum_filter]
    by_cases pr : n.Prime
    · have e : k.primesLE.filter (fun p => p ∣ n) = ∅ := by
        ext p
        simp only [mem_filter,Nat.mem_primesLE,notMem_empty,iff_false]
        rintro ⟨⟨hpk,hp⟩,dvd⟩
        have := (Nat.prime_dvd_prime_iff_eq hp pr).mp dvd
        omega
      rw [e,minus_one pr]; simp
    have e : k.primesLE.filter (fun p => p ∣ n) = {n.minFac} := by
      ext p
      simp only [mem_filter,Nat.mem_primesLE,mem_singleton]
      refine ⟨fun h => (fibre hk lo hi rough h.1.2 h.1.1 h.2).1.symm,?_⟩
      rintro rfl
      refine ⟨⟨?_,Nat.minFac_prime (by omega)⟩,Nat.minFac_dvd n⟩
      have h := Nat.minFac_sq_le_self (by omega : 0 < n) pr
      by_contra! hn
      exact hi.not_ge ((Nat.pow_le_pow_left hn 2).trans h)
    rw [e,plus_one h1 pr (hi.trans rough)]; simp
  simp_rw [show ∀ p : ℕ, ((S.filter fun n => p ∣ n).card:ℤ) =
      ∑ n ∈ S, if p ∣ n then (1:ℤ) else 0 by intro p; rw [← sum_filter]; simp]
  rw [sum_comm (s:=k.primesLE), sum_congr rfl each, sum_sub_distrib, ← mul_sum]
  simp

end RightSmallFactor

theorem OMA.solution : OMA.R_oeis_a099154_R1_H1_R3_H2_R1.H1 := by
  intro k hk S hs
  exact RightSmallFactor.identity hk S hs
