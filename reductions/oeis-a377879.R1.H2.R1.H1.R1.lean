import OMAReductions.R_oeis_a377879_R1_H2_R1
import Mathlib

/-! Arithmetic obstructions to a squared largest prime.

H1 uses the two divisors x and x/d to bound each prime from below.
H2 recovers the only possible residue classes modulo 24 and 72.
H3 changes the recovery equation into a divisor test on B²+B+1.
H4 ranges over the resulting restricted cyclotomic divisors. -/
open ArithmeticFunction Finset

namespace OMA.R_oeis_a377879_R1_H2_R1_H1_R1

def H1 : Prop := ∀ A x : ℕ, 2 ≤ A → 0 < x → (A-1) * sigma 1 x < A*x →
    ∀ d : ℕ, 1 < d → d ∣ x → A ≤ d

def H2 : Prop := ∀ r h : ℕ, Odd r → ¬ 3 ∣ r → ¬ 3 ∣ r^2+r+1 →
    ((r^2+r+1)%8 = 1 ∨ (r^2+r+1)%8 = 7) →
    (h*(r^2+r+1)+r)%24 = 8 →
    (r%24 = 5 ∧ h%24 = 21 ∧ (h*(r+1)+1)%72 = 55) ∨
    (r%24 = 23 ∧ h%24 = 9 ∧ (h*(r+1)+1)%72 = 1)

def H3 : Prop := ∀ B D r h : ℕ, 1 < D → 1 < r → 0 < h → B = D*r+h → h ∣ D-1 →
    (D-1)/h*(r-1)+1 = r^2 →
    D = h*(r+1)+1 ∧ B = h*(r^2+r+1)+r ∧
    r^2+r+1 ∣ B^2+B+1 ∧ B/(r^2+r+1) = h ∧ B%(r^2+r+1) = r ∧
    h*B < D^2

def H4 : Prop := ∀ (t j r : ℕ), 1 < t → Odd t → 2 ≤ t.primeFactors.card →
    3 ≤ j → Odd j → r.Prime → (∀ p : ℕ, p.Prime → p ∣ t^2 → 2^j ≤ p ∧ p+2 ≤ r) →
    let B := 2^j*t^2
    let F := r^2+r+1
    let h := B/F
    let D := B-(2^j-1)*sigma 1 (t^2)
    F ∣ B^2+B+1 → B%F = r → 9*B < D^2 →
    ((r%24 = 5 ∧ h%24 = 21 ∧ D%72 = 55) ∨
     (r%24 = 23 ∧ h%24 = 9 ∧ D%72 = 1)) →
    (∀ d, d ∣ sigma 1 (t^2*r^2) → d%8=1 ∨ d%8=7) →
    (2^j-1)*sigma 1 (t^2)+1 ≠ h*r^2+r

lemma residue_of_scale (j t : ℕ) (hj : 3 ≤ j) (ho : Odd j) (ht : ¬ 3 ∣ t^2) :
    (2^j*t^2)%24 = 8 := by
  have h8 : 8 ∣ 2^j*t^2 := dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) _
  have hs : t^2 ≡ 1 [MOD 3] := by
    have ht3 : t%3 ≠ 0 := fun h => ht (dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide))
    have he := (Nat.mod_modEq t 3).pow 2
    rcases (show t%3 = 1 ∨ t%3 = 2 by omega) with h | h <;> rw [h] at he <;>
      exact he.symm.trans (by decide)
  have hj3 : 2^j ≡ 2 [MOD 3] := by
    obtain ⟨a,rfl⟩ := ho
    rw [pow_succ, pow_mul]
    have hc := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow a
    simpa using hc.mul_right 2
  have hm : (2^j*t^2)%3 = 2 := by
    have he := hj3.mul hs
    rw [mul_one] at he
    exact he
  omega

lemma cyclotomic_factor {t r : ℕ} (hr : r.Prime)
    (hp : ∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) :
    r^2+r+1 ∣ sigma 1 (t^2*r^2) := by
  have hnot : ¬ r ∣ t^2 := fun h => by have := hp r hr h; omega
  have hc : (t^2).Coprime (r^2) :=
    (Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mpr (hr.coprime_iff_not_dvd.mpr hnot).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hr]
  apply dvd_mul_of_dvd_right
  have he : (∑ i ∈ range (2+1), r^i) = r^2+r+1 := by
    simp [sum_range_succ]
    ring
  rw [he]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a377879_R1_H2_R1.H1 := by
  intro lower classes reconstruct obstruct t ht hot hcount k S j A B D r h V
    hj hoj hD hh hd hr hor hp _ hall hV
  have hA : 8 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hgt : (A-1)*S < B := by unfold D at hD; omega
  have hsum : (A-1)*S + D = B := Nat.add_sub_of_le hgt.le
  have hB : B = D*r+h := (Nat.add_sub_of_le (Nat.mul_div_le B D)).symm
  obtain ⟨hed,heb,hdv,hq,hemod,hlt⟩ := reconstruct B D r h hD hr.one_lt hh hB hd hV
  have small : ∀ p : ℕ, p.Prime → p ∣ t^2 → A ≤ p ∧ p+2 ≤ r := fun p pp pd =>
    ⟨lower A (t^2) (by omega) (by positivity) hgt p pp.one_lt pd,hp p pp pd⟩
  have ht3 : ¬ 3 ∣ t^2 := fun hc => by have := (small 3 (by decide) hc).1; omega
  have hmod : B%24 = 8 := residue_of_scale j t hj hoj ht3
  rw [hV] at hall
  have hf := cyclotomic_factor hr hp
  have hm := hall _ hf
  have hn3 : ¬ 3 ∣ r^2+r+1 := by
    intro hc
    have hb := hall 3 (dvd_trans hc hf)
    norm_num at hb
  have hr3 : ¬ 3 ∣ r := by
    intro hc
    have he := (Nat.dvd_prime hr).mp hc
    rcases he with he | he
    · omega
    · rw [← he] at hm
      norm_num at hm
  have hcl := classes r h hor hr3 hn3 hm (heb ▸ hmod)
  have h9 : 9 ≤ h := by omega
  have hlt' := (Nat.mul_le_mul_right B h9).trans_lt hlt
  have hc := obstruct t j r ht hot hcount hj hoj hr small hdv hemod hlt'
  change ((r%24 = 5 ∧ B/(r^2+r+1)%24 = 21 ∧ D%72 = 55) ∨
    (r%24 = 23 ∧ B/(r^2+r+1)%24 = 9 ∧ D%72 = 1)) →
    (∀ d, d ∣ sigma 1 (t^2*r^2) → d%8=1 ∨ d%8=7) →
    (A-1)*S+1 ≠ B/(r^2+r+1)*r^2+r at hc
  rw [hq,hed] at hc
  apply hc hcl hall
  nlinarith only [hsum,hed,heb]

end OMA.R_oeis_a377879_R1_H2_R1_H1_R1
