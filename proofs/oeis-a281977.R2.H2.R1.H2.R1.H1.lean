import OMAReductions.R_oeis_a281977_R2_H2_R1_H2_R1
import Mathlib

namespace Cone

lemma parity {T a b D : ℤ}
    (h : 6*D = T^2 + 3*a^2 + 2*b^2) :
    a % 2 = T % 2 ∧ (3 ∣ T + b ∨ 3 ∣ T - b) := by
  have h2 : 2 ∣ (T+a)*(T-a) := by
    rw [← sq_sub_sq]
    omega
  have h3 : 3 ∣ (T+b)*(T-b) := by
    rw [← sq_sub_sq]
    omega
  have p2 : Prime (2 : ℤ) := Int.prime_two
  have p3 : Prime (3 : ℤ) := Int.prime_three
  exact ⟨by rcases p2.dvd_or_dvd h2 with h|h <;> omega, p3.dvd_or_dvd h3⟩

lemma recover {T b D : ℤ} (ht : 0 ≤ T) (hb : b^2 ≤ T^2)
    (hc : T^2 + 2*b^2 ≤ 3*D)
    (hs : IsSquare (18*D-3*(T^2 + 2*b^2))) :
    ∃ A B : ℤ, 6*D = T^2 + 3*A^2 + 2*B^2 ∧
    3 ∣ T+B ∧ A % 2 = T % 2 ∧ 0 ≤ T+B ∧ -3*A ≤ T-2*B ∧ T-2*B ≤ 3*A := by
  obtain ⟨s,hs⟩ := hs
  have p : Prime (3 : ℤ) := Int.prime_three
  have h3 : 3 ∣ s*s := by omega
  obtain ⟨d,hd⟩ := (p.dvd_or_dvd h3).elim id id
  let a := |d|
  have ha : 0 ≤ a := abs_nonneg _
  have he : 6*D = T^2 + 3*a^2 + 2*b^2 := by
    rw [hd] at hs
    dsimp [a]
    rw [sq_abs]
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
    linear_combination hs
  obtain ⟨hp,hq⟩ := parity he
  obtain ⟨B,hB,hcB⟩ : ∃ B : ℤ, B^2 = b^2 ∧ 3 ∣ T+B := by
    rcases hq with hq|hq
    · exact ⟨b,rfl,hq⟩
    · exact ⟨-b,neg_sq _,by rwa [← sub_eq_add_neg]⟩
  have hv : (T-2*B)^2 ≤ (3*a)^2 := by
    rw [← hB] at he hc
    nlinarith only [he,hc,sq_nonneg (T+B)]
  refine ⟨a,B,by rwa [hB],hcB,hp,?_,?_,?_⟩
  · have h : -B ≤ T := le_of_sq_le_sq (by rw [neg_sq,hB]; exact hb) ht
    omega
  · have h : -(T-2*B) ≤ 3*a := le_of_sq_le_sq (by rw [neg_sq]; exact hv) (by omega)
    omega
  · exact le_of_sq_le_sq hv (by omega)

end Cone

theorem OMA.solution : OMA.R_oeis_a281977_R2_H2_R1_H2_R1.H1 := by
  intro T b D ht hb hc hs
  obtain ⟨A,B,hD,h3,h2,hw,hy,hz⟩ := Cone.recover ht hb hc hs
  let W := ((T+B)/3).toNat
  let Y := ((3*A-T+2*B)/6).toNat
  let Z := ((3*A+T-2*B)/6).toNat
  have e1 : T = -(Y:ℤ)+Z+2*W := by unfold Y Z W; omega
  have e2 : A = (Y:ℤ)+Z := by unfold Y Z; omega
  have e3 : B = (Y:ℤ)-Z+W := by unfold Y Z W; omega
  refine ⟨Y,Z,W,?_,e1.symm⟩
  rw [e1,e2,e3] at hD
  apply mul_left_cancel₀ (by norm_num : (6:ℤ) ≠ 0)
  linear_combination -hD

