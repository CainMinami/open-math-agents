import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Following the period observation in @yxchen-leo's reduction.
-- In ZMod w, after scaling by 3^13, J equals an even multiple of itself.
-- Iterating 25 times recovers the power of two missing from the period.

namespace OMA.P_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H1

private lemma descend {R : Type*} [CommRing R] (a b : R)
    (eq : a = 2 * a * b) (n : ℕ) (h : a * 2^n = 0) : a = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    calc
      a * 2^n = 2 * a * b * 2^n := congrArg (· * 2^n) eq
      _ = a * 2^(n+1) * b := by ring
      _ = 0 := by rw [h, zero_mul]

private theorem transfer {w a b c : ℕ} (ha : w ∣ a * 1594323)
    (h : b ≡ c [MOD 5950778711040]) :
    a*b ≡ a*c [MOD 12*w*311040] := by
  apply (h.mul_left' a).of_dvd
  rw [show 12*w*311040 = w*3732480 by ring,
      show a*5950778711040 = a*1594323*3732480 by ring]
  exact mul_dvd_mul ha (dvd_refl _)

theorem main :
    ∀ w J f g i r S X E s x e : ℕ,
      w ∣ 53496602689536 →
      s ≡ S [MOD 5950778711040] → x ≡ X [MOD 5950778711040] →
      e ≡ E [MOD 5950778711040] →
      J*(6*x^2+1)+2*J^3*s^2 ≡
        805306368*e+6*x*J^2*s+4*(f^3+g^3+i^3)*w^3*s^2+
        2*(f+g+i)*w+12*w*r [MOD 12*w*311040] →
      J*(6*X^2+1)+2*J^3*S^2 ≡
        805306368*E+6*X*J^2*S+4*(f^3+g^3+i^3)*w^3*S^2+
        2*(f+g+i)*w+12*w*r [MOD 12*w*311040] := by
  intro w J f g i r S X E s x e hw hs hx he h
  have hw' : w ∣ 12*w*311040 := dvd_mul_of_dvd_left (dvd_mul_left w 12) _
  have h0 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd hw')
  push_cast at h0
  simp only [ZMod.natCast_self, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul,
    add_zero] at h0
  have m : (53496602689536 : ZMod w) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hw
  have hj : w ∣ J * 1594323 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    apply descend _ (3*x*J*s - 3*x^2 - (J : ZMod w)^2*s^2) _ 25
    · linear_combination (J : ZMod w) * m
    · linear_combination 1594323 * h0 + 24 * (e : ZMod w) * m
  have hj3 : w ∣ (2*J^3)*1594323 := by
    rw [show 2*J^3*1594323 = J*1594323*(2*J^2) by ring]
    exact dvd_mul_of_dvd_left hj _
  have hc : w ∣ (6*J^2)*1594323 := by
    rw [show 6*J^2*1594323 = J*1594323*(6*J) by ring]
    exact dvd_mul_of_dvd_left hj _
  have hd : w ∣ (4*(f^3+g^3+i^3)*w^3)*1594323 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _) _
  have he' : w ∣ 805306368 * 1594323 :=
    hw.trans (by decide)
  have cross := transfer hc (hx.mul hs)
  rw [show 6*J^2*(x*s) = 6*x*J^2*s by ring, show 6*J^2*(X*S) = 6*X*J^2*S by ring] at cross
  exact (((transfer hj (((hx.pow 2).mul_left 6).add (Nat.ModEq.refl 1))).add
    (transfer hj3 (hs.pow 2))).symm.trans h).trans
      (((((transfer he' he).add cross).add (transfer hd (hs.pow 2))).add
        (Nat.ModEq.refl _)).add (Nat.ModEq.refl _))

end OMA.P_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H1 :=
  OMA.P_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H1.main
