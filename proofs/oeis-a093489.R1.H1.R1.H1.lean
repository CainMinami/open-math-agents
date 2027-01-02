import OMAReductions.R_oeis_a093489_R1_H1_R1
import Mathlib

open OMA.S_oeis_a093489

namespace SigScale

lemma sig_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) :
    sig (u*v) = sig u + sig v := by
  unfold sig
  rw [Nat.primeFactors_mul hu.ne' hv.ne', ← Finset.disjUnion_eq_union _ _ hc.disjoint_primeFactors,
    Finset.disjUnion_val, Multiset.map_add]
  congr 1
  · apply Multiset.map_congr rfl
    intro q hq
    have h := Nat.mem_primeFactors.mp hq
    have hn : ¬ q ∣ v := by
      intro h'
      have hd := Nat.dvd_gcd h.2.1 h'
      rw [hc.gcd_eq_one] at hd
      exact h.1.not_dvd_one hd
    simp [Nat.factorization_mul hu.ne' hv.ne', Nat.factorization_eq_zero_of_not_dvd hn]
  · apply Multiset.map_congr rfl
    intro q hq
    have h := Nat.mem_primeFactors.mp hq
    have hn : ¬ q ∣ u := by
      intro h'
      have hd := Nat.dvd_gcd h' h.2.1
      rw [hc.gcd_eq_one] at hd
      exact h.1.not_dvd_one hd
    simp [Nat.factorization_mul hu.ne' hv.ne', Nat.factorization_eq_zero_of_not_dvd hn]

end SigScale

theorem OMA.solution : OMA.R_oeis_a093489_R1_H1_R1.H1 := by
  intro m k _ hk hp
  have hk' : 0 < k := by omega
  unfold a
  refine Set.ncard_le_ncard_of_injOn (fun r => r*k) ?_ ?_ ?_
  · rintro r ⟨hr,hrm,he⟩
    have hc₁ : (m-r).Coprime k := by
      apply Nat.coprime_of_dvd
      intro q hq hd hdk
      have hle := Nat.le_of_dvd (by omega : 0 < m-r) hd
      rcases hp q hq hdk with h | h <;> omega
    have hc₂ : (m+r).Coprime k := by
      apply Nat.coprime_of_dvd
      intro q hq hd hdk
      rcases hp q hq hdk with h | h
      · subst q
        have hdiv : m ∣ r := (Nat.dvd_add_iff_right (dvd_refl m)).mpr hd
        exact hrm.not_ge (Nat.le_of_dvd hr hdiv)
      · have hle := Nat.le_of_dvd (by omega : 0 < m+r) hd
        omega
    refine ⟨Nat.mul_pos hr hk', Nat.mul_lt_mul_of_pos_right hrm hk', ?_⟩
    rw [← Nat.sub_mul, ← Nat.add_mul, SigScale.sig_mul (by omega) hk' hc₁,
      SigScale.sig_mul (by omega) hk' hc₂, he]
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hk' e
  · exact (Set.finite_Iio (m*k)).subset (fun _ h => h.2.1)
