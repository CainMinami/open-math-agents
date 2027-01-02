import OMAReductions.R_oeis_a246907_R1_H2_R1_H3_R1
import Mathlib

/-!
# Inverting the even divisor sum via a small complementary divisor

For n = A v, v = w², put S = σ(v), m = A v + (2A-1) S and D = 3 A v - m.
An odd exponent 2j+1 of a prime q in m supplies the factor q+1 of σ(m).
Writing m = qt and σ(m) = (q+1)y gives t ≤ y and D = q(y-t) + y.

The search in H3 runs over divisors y of 3 A v strictly below v. Each
determines the prime q and a small correction r = y-t with 3 A r < y.
Removing pairs of q from y-r leaves b ≤ y < v. The remaining divisor
sum is at b, and the test uses no divisor sum at m.
-/

namespace OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R2
open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Even (sigma 1 m) →
    ∃ q j b y : ℕ, q.Prime ∧ 0 < b ∧ q.Coprime b ∧ m=q*(q^(2*j)*b) ∧
      sigma 1 m = (q+1)*y ∧ q^(2*j)*b ≤ y ∧
      (∑ i ∈ range (j+1), q^(2*i)) * sigma 1 b = y

def H2 : Prop :=
  ∀ m A v S q t y : ℕ, 2 ≤ A → v < S →
    m = A*v+(2*A-1)*S → sigma 1 m = 3*A*v →
    q.Prime → m = q*t → t ≤ y → (q+1)*y = 3*A*v →
    let D := 3*A*v - m
    0 < y ∧ y < v ∧ 3*A ≤ q ∧ (t = 1 ∨ 3*A ≤ t) ∧
      y ≤ D ∧ q ∣ D-y ∧ (D-y)/q + t = y ∧ 3*A*((D-y)/q) < y

def H3 : Prop :=
  ∀ k w : ℕ, 1 ≤ k → Odd w → 1 < w → ¬w.Prime → ¬3 ∣ w →
    let A := 2^k
    let v := w^2
    let S := sigma 1 v
    let D := 3*A*v - (A*v+(2*A-1)*S)
    ∀ y : ℕ, 0 < y → y < v → y ∣ 3*A*v → y ≤ D →
      let q := 3*A*v/y-1
      let r := (D-y)/q
      q.Prime → 3*A ≤ q → q ∣ D-y → 3*A*r < y →
      (y-r = 1 ∨ 3*A ≤ y-r) →
      ∀ j b : ℕ, 0 < b → b < v → q.Coprime b → q^(2*j)*b = y-r →
        (∑ i ∈ range (j+1), q^(2*i)) * sigma 1 b ≠ y

lemma twoSum (k : ℕ) : sigma 1 (2 ^ k) + 1 = 2 * 2 ^ k := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246907_R1_H2_R1_H3_R1.H2 := by
  intro split pack reject k w hk hw hw' wc nw _ sol
  let A := 2^k
  let v := w^2
  let S := sigma 1 v
  let m := A*v + (2*A-1)*S
  have ha : 2 ≤ A := Nat.one_lt_pow (by omega) (by decide)
  have hv : 1 < v := Nat.one_lt_pow (by decide) hw'
  have hS : v < S := OMA.R_oeis_a246907_R1_H2_R1.succ_le_sigma hv
  have cop : Nat.Coprime A v := (Nat.coprime_two_left.mpr hw).pow_left k |>.pow_right 2
  have eq : sigma 1 A = 2*A-1 := by
    have h : sigma 1 A + 1 = 2*A := twoSum k
    omega
  have he : sigma 1 m = 3*A*v := by
    change sigma 1 (A*v + sigma 1 (A*v)) = 3*(A*v) at sol
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,eq,← mul_assoc] at sol
    exact sol
  have ev : Even (sigma 1 m) := by
    rw [he]
    rw [even_iff_two_dvd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow (dvd_refl 2) (by omega : k ≠ 0)) _) _
  have hm : 0 < m := by
    unfold m
    exact Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _
  obtain ⟨q,j,b,y,hq,hb,cb,mt,div,ty,ys⟩ := split m hm ev
  have de := div.symm.trans he
  obtain ⟨yp,yl,ql,tl,yd,dv,tr,rl⟩ := pack m A v S q (q^(2*j)*b) y ha hS rfl he hq mt ty de
  have hh := reject k w hk hw hw' wc nw y yp yl ⟨q+1,de.symm.trans (mul_comm _ _)⟩ yd
  have qe : 3*A*v/y-1 = q := by rw [← de,Nat.mul_div_cancel _ yp]; omega
  dsimp only at hh
  have rq : 3*2^k*w^2/y-1 = q := qe
  rw [rq] at hh
  let D := 3*A*v - m
  have rt : y - (D-y)/q = q^(2*j)*b := by
    change (D-y)/q + q^(2*j)*b = y at tr
    omega
  have bl : b < v := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pow_pos hq.pos _)) (ty.trans_lt yl)
  exact hh hq ql dv rl (rt.symm ▸ tl) j b hb bl cb rt.symm ys

end OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R2

