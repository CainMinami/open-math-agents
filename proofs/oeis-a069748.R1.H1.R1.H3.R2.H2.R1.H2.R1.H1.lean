import OMAReductions.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H2_R1
import Mathlib

namespace TernaryDigit

private theorem lower {a b W : ℕ} (h : a ≤ b) (ha : 7*W ≤ 10*a) :
    147*b*W^2 + 100*a^3 ≤ 147*a*W^2 + 100*b^3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  linarith only [Nat.mul_le_mul_right r (Nat.pow_le_pow_left ha 2),
    Nat.zero_le (a*r^2),Nat.zero_le (r^3)]

private theorem upper {a b W : ℕ} (h : a ≤ b) (hb : 10000*b ≤ 7001*W) :
    1000*b^3+1471*a*W^2 ≤ 1000*a^3+1471*b*W^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  linarith only [Nat.mul_le_mul_right r (Nat.pow_le_pow_left hb 2),
    Nat.zero_le (a*r^2),Nat.zero_le (r^3),Nat.zero_le (r*W^2)]

private theorem slope {a b W i j y z : ℕ}
    (hW : 0 < W) (ha : 7*W ≤ 10*a) (hb : 10000*(a+10) ≤ 7001*W)
    (hi : i < j) (hj : j < 10)
    (i1 : (a+i)^3 < (b+y+1)*W^2) (i2 : (b+y)*W^2 < (a+i+1)^3)
    (j1 : (a+j)^3 < (b+z+1)*W^2) (j2 : (b+z)*W^2 < (a+j+1)^3) :
    147*j+100*y < 147*i+100*z+248 ∧ 100*z+147*i < 100*y+147*j+248 := by
  have hl := lower (W:=W) (show a+i+1 ≤ a+j by omega) (by omega)
  have hu := upper (W:=W) (show a+i ≤ a+j+1 by omega) (by omega)
  have hd := Nat.mul_le_mul_right (W^2) (show j ≤ i+9 by omega)
  have hpos : 0 < W^2 := by positivity
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=W^2)
    linarith only [hl,i2,j1,hpos]
  · apply Nat.lt_of_mul_lt_mul_right (a:=W^2)
    linarith only [hu,i1,j2,hd]

private theorem diff {W a b c i j : ℕ}
    (hW : 0 < W) (ha : 7*W ≤ 10*a) (hb : 10000*(a+10) ≤ 7001*W)
    (hij : i < j) (hj : j < 10)
    (i1 : (a+i)^3 < (b+(c+7*i)%10+1)*W^2) (i2 : (b+(c+7*i)%10)*W^2 < (a+i+1)^3)
    (j1 : (a+j)^3 < (b+(c+7*j)%10+1)*W^2) (j2 : (b+(c+7*j)%10)*W^2 < (a+j+1)^3) :
    i%3 ≠ j%3 := by
  obtain ⟨hl,hu⟩ := slope hW ha hb hij hj i1 i2 j1 j2
  have hs : j-i = 2 ∨ j-i = 4 ∨ j-i = 5 ∨ j-i = 7 := by
    clear * - hij hj hl hu
    omega
  omega

end TernaryDigit

theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro W a b c hW ha hb valid i j hi hj eq
  rcases lt_trichotomy i j with lt|e|gt
  · exact (TernaryDigit.diff hW ha hb lt hj.1 hi.2.1 hi.2.2 hj.2.1 hj.2.2 eq).elim
  · exact e
  · exact (TernaryDigit.diff hW ha hb gt hi.1 hj.2.1 hj.2.2 hi.2.1 hi.2.2 eq.symm).elim

