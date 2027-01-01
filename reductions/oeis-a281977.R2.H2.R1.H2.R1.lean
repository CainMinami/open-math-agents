import OMAReductions.R_oeis_a281977_R2_H2_R1
import Mathlib

/-!
# Odd part at valuation three

The parameter v = u + 2t gives 4T = 7u² + v². For the three remaining
squares write D = 2m - 4u⁴. H1 recovers a nonnegative triple of norm D
with prescribed linear form T from a bounded square test. This uses
the orthogonal coordinates from A281977.R2.reconstruct. Taking either
sign of b preserves the cone bounds, so one can impose the missing
congruence modulo three by the choice of sign. Fourth-power descent
leaves only primitive inputs in H2.
-/

namespace OMA.R_oeis_a281977_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ T b D : ℤ, 0 ≤ T → b^2 ≤ T^2 →
    T^2 + 2*b^2 ≤ 3*D →
    IsSquare (18*D-3*(T^2 + 2*b^2)) →
    ∃ Y Z W : ℕ, (Y:ℤ)^2 + (Z:ℤ)^2 + (W:ℤ)^2 = D ∧
      -(Y:ℤ) + Z + 2*W = T

def H2 : Prop :=
  ∀ m : ℕ, 40000 < m → Odd m → (∀ k : ℕ, 1 < k → ¬ k^4 ∣ m) →
    ∃ u t b : ℤ,
    let T := 2*u^2 + u*t + t^2
    let D := 2*(m:ℤ) - 4*u^4
    let Q := T^2 + 2*b^2
    b^2 ≤ T^2 ∧ Q ≤ 3*D ∧ IsSquare (18*D - 3*Q)

lemma primitive (triple : H1) (search : H2) (m : ℕ) (hm : 40000 < m) (ho : Odd m)
    (hf : ∀ k : ℕ, 1 < k → ¬ k^4 ∣ m) : ∃ u Y Z W : ℕ,
    4*u^4 + Y^2 + Z^2 + W^2 = 2*m ∧
    IsSquare (4*(-(Y:ℤ) + Z + 2*W) - 7*(u:ℤ)^2) := by
  obtain ⟨u,t,b,hb,hc,hs⟩ := search m hm ho hf
  let T := 2*u^2 + u*t + t^2
  have ht : 0 ≤ T := by
    dsimp [T]
    nlinarith only [sq_nonneg (2*t+u),sq_nonneg u]
  obtain ⟨Y,Z,W,hD,hT⟩ := triple T b (2*(m:ℤ)-4*u^4) ht hb hc hs
  refine ⟨u.natAbs,Y,Z,W,?_,u+2*t,?_⟩
  · zify
    rw [show (4:ℕ) = 2*2 by decide, pow_mul,sq_abs]
    linear_combination hD
  · rw [hT,Int.natCast_natAbs,sq_abs]
    dsimp [T]
    ring

theorem main : H1 → H2 → OMA.R_oeis_a281977_R2_H2_R1.H2 := by
  intro triple search m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm ho
    by_cases hf : ∀ k : ℕ, 1 < k → ¬ k^4 ∣ m
    · exact primitive triple search m hm ho hf
    push Not at hf
    obtain ⟨k,hk,d,rfl⟩ := hf
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; subst d; simp at hm)
    have hl : d < k^4*d := lt_mul_of_one_lt_left hd (one_lt_pow₀ hk (by decide))
    have hod := (Nat.odd_mul.mp ho).2
    obtain ⟨u,Y,Z,W,he,v,hv⟩ : ∃ u Y Z W : ℕ, 4*u^4+Y^2+Z^2+W^2 = 2*d ∧
        IsSquare (4*(-(Y:ℤ)+Z+2*W)-7*(u:ℤ)^2) := by
      by_cases h : d ≤ 40000
      · exact OMA.R_oeis_a281977_R2_H2_R1.H1_holds d h hod
      · exact ih d hl (by omega) hod
    refine ⟨k*u,k^2*Y,k^2*Z,k^2*W,?_,(k:ℤ)*v,?_⟩
    · calc
        _ = k^4*(4*u^4+Y^2+Z^2+W^2) := by ring
        _ = 2*(k^4*d) := by rw [he]; ring
    · push_cast
      linear_combination (k:ℤ)^2 * hv

end OMA.R_oeis_a281977_R2_H2_R1_H2_R1

