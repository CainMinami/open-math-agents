import OMAReductions.R_oeis_a054906_R2_H4_R1
import Mathlib

namespace CoRecover

lemma ambiguity (q r : ℕ) (hq : 1 < q) (hr : 1 < r) :
    q*(r-r.totient)+r.totient ≠ r.minFac*(r-r.totient) := by
  intro he
  let E := r-r.totient
  have hp := Nat.totient_pos.mpr (show 0 < r by omega)
  have ht := Nat.totient_lt r hr
  have hv : 0 < E := by unfold E;omega
  have hs : r = (r.minFac+1-q)*E := by
    rw [Nat.sub_mul,add_mul,one_mul]
    unfold E
    omega
  have hl : 1 < r.minFac+1-q := by
    by_contra! h
    have hu := Nat.mul_le_mul_right E h
    rw [one_mul] at hu
    unfold E at hs hu
    omega
  have hd : r.minFac+1-q ∣ r := ⟨E,hs⟩
  have := Nat.minFac_le_of_dvd hl hd
  omega

end CoRecover

theorem OMA.solution : OMA.R_oeis_a054906_R2_H4_R1.H2 := by
  intro q r hp hr hl D E
  have ht := Nat.totient_lt r hr
  have he : 0 < E := by unfold E;omega
  by_cases hd : q ∣ r
  · have hq := le_antisymm hl (Nat.minFac_le_of_dvd hp.two_le hd)
    have hx : D = r.minFac*E := by
      unfold D E
      rw [Nat.totient_mul_of_prime_of_dvd hp hd,← Nat.mul_sub,hq]
    rw [if_pos hx]
    exact hq
  · have hx : D = q*E+r.totient := by
      unfold D E
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hd,Nat.sub_mul,one_mul,Nat.mul_sub]
      have hs := Nat.mul_le_mul_left q ht.le
      have hu := Nat.le_mul_of_pos_left r.totient hp.pos
      omega
    rw [hx,if_neg (CoRecover.ambiguity q r hp.one_lt hr),Nat.add_sub_cancel,Nat.mul_div_cancel _ he]


