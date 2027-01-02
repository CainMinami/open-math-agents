import OMAReductions.R_oeis_a054906_R1_H2_R2
import Mathlib
open OMA.S_oeis_a054906 Finset ArithmeticFunction
namespace SigmaRecover

lemma sigmaProper (x : ℕ) : sigma 1 x = (∑ d ∈ x.properDivisors, d) + x := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]

end SigmaRecover
open SigmaRecover
theorem OMA.solution : OMA.R_oeis_a054906_R1_H2_R2.H2 := by
  intro q r hp hr hl
  by_cases hd : q ∣ r
  · exact Or.inl (le_antisymm hl (Nat.minFac_le_of_dvd hp.two_le hd))
  right
  have hco : q.Coprime r := hp.coprime_iff_not_dvd.mpr hd
  have hs : sigma 1 q = 1+q := by
    rw [sigmaProper,Nat.sum_properDivisors_eq_one_iff_prime.mpr hp]
  have hprod : sigma 1 (q*r) = (1+q)*sigma 1 r := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hco,hs]
  have hrp : 0 < ∑ d ∈ r.properDivisors, d :=
    Finset.sum_pos (fun _ h => Nat.pos_of_mem_properDivisors h)
      ⟨1,Nat.mem_properDivisors.mpr ⟨one_dvd _,hr⟩⟩
  rw [sigmaProper (q*r),sigmaProper r] at hprod
  have hv : (∑ d ∈ (q*r).properDivisors, d) =
      sigma 1 r + q*(∑ d ∈ r.properDivisors, d) := by
    rw [sigmaProper r]
    nlinarith
  rw [hv,Nat.add_sub_cancel_left,sigmaProper r,Nat.add_sub_cancel,Nat.mul_div_cancel _ hrp]


