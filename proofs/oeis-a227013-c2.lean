import OMAStatements.S_oeis_a227013_c2

/- Adapted from Blake Stone, A227013 (2026), Apache-2.0
https://github.com/blakestone-x/math/tree/main/A227013
Combined modules, moved source definitions, updated Mathlib API and
added the explicit shifted identity and OMA endpoint. -/
open OMA.S_oeis_a227013_c2

open Finset
namespace QuarticHarmonic


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem power_sum_1 (d : ℕ) :
    (∑ j ∈ range d, (j : ℚ)^1) = (d : ℚ)^2/2 - (d : ℚ)/2 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem power_sum_2 (d : ℕ) :
    (∑ j ∈ range d, (j : ℚ)^2) = (d : ℚ)^3/3 - (d : ℚ)^2/2 + (d : ℚ)/6 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem power_sum_3 (d : ℕ) :
    (∑ j ∈ range d, (j : ℚ)^3) = (d : ℚ)^4/4 - (d : ℚ)^3/2 + (d : ℚ)^2/4 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem power_sum_4 (d : ℕ) :
    (∑ j ∈ range d, (j : ℚ)^4) = (d : ℚ)^5/5 - (d : ℚ)^4/2 + (d : ℚ)^3/3 - (d : ℚ)/30 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem power_sum_5 (d : ℕ) :
    (∑ j ∈ range d, (j : ℚ)^5) = (d : ℚ)^6/6 - (d : ℚ)^5/2 + 5*(d : ℚ)^4/12 - (d : ℚ)^2/12 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem power_sum_6 (d : ℕ) :
    (∑ j ∈ range d, (j : ℚ)^6) = (d : ℚ)^7/7 - (d : ℚ)^6/2 + (d : ℚ)^5/2 - (d : ℚ)^3/6 + (d : ℚ)/42 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem central_moment_2 (d : ℕ) :
    (∑ j ∈ range d, ((j : ℚ) - ((d : ℚ)-1)/2)^2) = (d : ℚ)^3/12 - (d : ℚ)/12 := by
  have h (j : ℕ) : ((j : ℚ) - ((d : ℚ)-1)/2)^2 = (1) * (j : ℚ)^2 + (1 - (d : ℚ)) * (j : ℚ)^1 + ((d : ℚ)^2/4 - (d : ℚ)/2 + 1/4) * (j : ℚ)^0 := by ring
  simp_rw [h]
  simp only [sum_add_distrib, ← mul_sum]
  simp only [power_sum_1, power_sum_2, pow_zero, sum_const, card_range, nsmul_eq_mul]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem central_moment_4 (d : ℕ) :
    (∑ j ∈ range d, ((j : ℚ) - ((d : ℚ)-1)/2)^4) = (d : ℚ)^5/80 - (d : ℚ)^3/24 + 7*(d : ℚ)/240 := by
  have h (j : ℕ) : ((j : ℚ) - ((d : ℚ)-1)/2)^4 = (1) * (j : ℚ)^4 + (2 - 2*(d : ℚ)) * (j : ℚ)^3 + (3*(d : ℚ)^2/2 - 3*(d : ℚ) + 3/2) * (j : ℚ)^2 + (-(d : ℚ)^3/2 + 3*(d : ℚ)^2/2 - 3*(d : ℚ)/2 + 1/2) * (j : ℚ)^1 + ((d : ℚ)^4/16 - (d : ℚ)^3/4 + 3*(d : ℚ)^2/8 - (d : ℚ)/4 + 1/16) * (j : ℚ)^0 := by ring
  simp_rw [h]
  simp only [sum_add_distrib, ← mul_sum]
  simp only [power_sum_1, power_sum_2, power_sum_3, power_sum_4, pow_zero, sum_const, card_range, nsmul_eq_mul]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem central_moment_6 (d : ℕ) :
    (∑ j ∈ range d, ((j : ℚ) - ((d : ℚ)-1)/2)^6) = (d : ℚ)^7/448 - (d : ℚ)^5/64 + 7*(d : ℚ)^3/192 - 31*(d : ℚ)/1344 := by
  have h (j : ℕ) : ((j : ℚ) - ((d : ℚ)-1)/2)^6 = (1) * (j : ℚ)^6 + (3 - 3*(d : ℚ)) * (j : ℚ)^5 + (15*(d : ℚ)^2/4 - 15*(d : ℚ)/2 + 15/4) * (j : ℚ)^4 + (-5*(d : ℚ)^3/2 + 15*(d : ℚ)^2/2 - 15*(d : ℚ)/2 + 5/2) * (j : ℚ)^3 + (15*(d : ℚ)^4/16 - 15*(d : ℚ)^3/4 + 45*(d : ℚ)^2/8 - 15*(d : ℚ)/4 + 15/16) * (j : ℚ)^2 + (-3*(d : ℚ)^5/16 + 15*(d : ℚ)^4/16 - 15*(d : ℚ)^3/8 + 15*(d : ℚ)^2/8 - 15*(d : ℚ)/16 + 3/16) * (j : ℚ)^1 + ((d : ℚ)^6/64 - 3*(d : ℚ)^5/32 + 15*(d : ℚ)^4/64 - 5*(d : ℚ)^3/16 + 15*(d : ℚ)^2/64 - 3*(d : ℚ)/32 + 1/64) * (j : ℚ)^0 := by ring
  simp_rw [h]
  simp only [sum_add_distrib, ← mul_sum]
  simp only [power_sum_1, power_sum_2, power_sum_3, power_sum_4, power_sum_5, power_sum_6, pow_zero, sum_const, card_range, nsmul_eq_mul]
  ring

end QuarticHarmonic


open Finset
namespace QuarticHarmonic


def pair (c t : ℚ) : ℚ := ((c+t)⁻¹+(c-t)⁻¹)/2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower_pair (c t : ℚ) (hc : 0 < c) (ht : t^2 < c^2) :
    1/c+t^2/c^3+t^4/c^5+t^6/c^7 ≤ pair c t := by
  have hm : c-t ≠ 0 := by intro h; have : c=t := sub_eq_zero.mp h; nlinarith
  have hp : c+t ≠ 0 := by intro h; nlinarith [sq_nonneg (c+t)]
  have hd : 0 < c^2-t^2 := sub_pos.mpr ht
  have he : pair c t - (1/c+t^2/c^3+t^4/c^5+t^6/c^7) =
      t^8/(c^7*(c^2-t^2)) := by
    unfold pair
    field_simp
    <;> ring
  have hh : 0 ≤ t^8/(c^7*(c^2-t^2)) := by positivity
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upper_pair (c r t : ℚ) (hc : 0 < c)
    (hr : r^2 < c^2) (ht : t^2 ≤ r^2) :
    pair c t ≤ 1/c+t^2/c^3+t^4/(c^3*(c^2-r^2)) := by
  have htc : t^2 < c^2 := lt_of_le_of_lt ht hr
  have hm : c-t ≠ 0 := by intro h; have : c=t := sub_eq_zero.mp h; nlinarith
  have hp : c+t ≠ 0 := by intro h; nlinarith [sq_nonneg (c+t)]
  have hd : 0 < c^2-t^2 := sub_pos.mpr htc
  have hd' : 0 < c^2-r^2 := sub_pos.mpr hr
  have ht' : 0 ≤ r^2-t^2 := sub_nonneg.mpr ht
  have he : (1/c+t^2/c^3+t^4/(c^3*(c^2-r^2))) - pair c t =
      t^4*(r^2-t^2)/(c^3*(c^2-r^2)*(c^2-t^2)) := by
    unfold pair
    field_simp
    <;> ring
  have hh : 0 ≤ t^4*(r^2-t^2)/(c^3*(c^2-r^2)*(c^2-t^2)) := by positivity
  linarith

def center (a : ℚ) (d : ℕ) : ℚ := a+((d:ℚ)+1)/2
def radius (d : ℕ) : ℚ := ((d:ℚ)-1)/2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_sum (a : ℚ) (d : ℕ) :
    reciprocalSum a d = ∑ j ∈ range d, pair (center a d) ((j:ℚ)-radius d) := by
  have hp (j : ℕ) : center a d+((j:ℚ)-radius d) = a+1+(j:ℚ) := by
    unfold center radius; ring
  have hm : (∑ j ∈ range d, (center a d-((j:ℚ)-radius d))⁻¹) = reciprocalSum a d := by
    unfold reciprocalSum
    rw [← sum_range_reflect (fun j => (a+1+(j:ℚ))⁻¹)]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hjd : j+1 ≤ d := by omega
    rw [Nat.sub_sub, Nat.cast_sub (show 1+j ≤ d by omega), Nat.cast_add, Nat.cast_one]
    congr 1
    unfold center radius
    ring
  unfold pair
  rw [← sum_div, sum_add_distrib]
  simp_rw [hp]
  rw [hm]
  change reciprocalSum a d = (reciprocalSum a d + reciprocalSum a d)/2
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem center_bounds (a : ℚ) (d : ℕ) (ha : 0 ≤ a) (hd : 1 ≤ d) :
    0 < center a d ∧ (radius d)^2 < (center a d)^2 := by
  have hd' : (1:ℚ) ≤ d := by exact_mod_cast hd
  unfold center radius
  constructor
  · linarith
  · nlinarith [mul_nonneg ha (show 0 ≤ a+(d:ℚ)+1 by linarith)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem radius_bounds (d j : ℕ) (hj : j ∈ range d) :
    ((j:ℚ)-radius d)^2 ≤ (radius d)^2 := by
  have hj' : (j:ℚ)+1 ≤ d := by exact_mod_cast (mem_range.mp hj)
  have hj0 : (0:ℚ) ≤ j := Nat.cast_nonneg j
  unfold radius
  nlinarith [mul_nonneg hj0 (show 0 ≤ (d:ℚ)-1-j by linarith)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower_sum (a : ℚ) (d : ℕ) (ha : 0 ≤ a) (hd : 1 ≤ d) :
    (d:ℚ) * (1/center a d + ((d:ℚ)^2-1)/(12*(center a d)^3) +
      (((d:ℚ)^2-1)*(3*(d:ℚ)^2-7))/(240*(center a d)^5) +
      (((d:ℚ)^2-1)*(3*(d:ℚ)^4-18*(d:ℚ)^2+31))/(1344*(center a d)^7))
      ≤ reciprocalSum a d := by
  obtain ⟨hc,hr⟩ := center_bounds a d ha hd
  have hb := sum_le_sum (s := range d) (f := fun j : ℕ =>
      1/center a d + ((j:ℚ)-radius d)^2/(center a d)^3 +
      ((j:ℚ)-radius d)^4/(center a d)^5 + ((j:ℚ)-radius d)^6/(center a d)^7)
    (g := fun j : ℕ => pair (center a d) ((j:ℚ)-radius d)) (by
      intro j hj
      exact lower_pair _ _ hc (lt_of_le_of_lt (radius_bounds d j hj) hr))
  rw [← paired_sum] at hb
  simp only [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul,
    radius, central_moment_2, central_moment_4, central_moment_6] at hb
  unfold radius at *
  refine le_trans (le_of_eq ?_) hb
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upper_sum (a : ℚ) (d : ℕ) (ha : 0 ≤ a) (hd : 1 ≤ d) :
    reciprocalSum a d ≤ (d:ℚ) * (1/center a d + ((d:ℚ)^2-1)/(12*(center a d)^3) +
      (((d:ℚ)^2-1)*(3*(d:ℚ)^2-7))/(240*(center a d)^3*((center a d)^2-(radius d)^2))) := by
  obtain ⟨hc,hr⟩ := center_bounds a d ha hd
  have hb := sum_le_sum (s := range d) (f := fun j : ℕ => pair (center a d) ((j:ℚ)-radius d))
    (g := fun j : ℕ => 1/center a d + ((j:ℚ)-radius d)^2/(center a d)^3 +
      ((j:ℚ)-radius d)^4/((center a d)^3*((center a d)^2-(radius d)^2))) (by
        intro j hj
        exact upper_pair _ _ _ hc hr (radius_bounds d j hj))
  rw [← paired_sum] at hb
  simp only [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul,
    radius, central_moment_2, central_moment_4] at hb
  unfold radius at *
  refine le_trans hb (le_of_eq ?_)
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end QuarticHarmonic


namespace QuarticHarmonic


def dVal (n : ℚ) : ℚ := n^4-(n-1)^4
def cVal (n : ℚ) : ℚ := (n^2-n+1)^2
def rVal (n : ℚ) : ℚ := (dVal n-1)/2
def qVal (n : ℚ) : ℚ := n*(n-1)*(3*n^2-3*n+2)/3

def lowerVal (n : ℚ) : ℚ :=
  1/cVal n + ((dVal n)^2-1)/(12*(cVal n)^3) +
  (((dVal n)^2-1)*(3*(dVal n)^2-7))/(240*(cVal n)^5) +
  (((dVal n)^2-1)*(3*(dVal n)^4-18*(dVal n)^2+31))/(1344*(cVal n)^7)

def upperVal (n : ℚ) : ℚ :=
  1/cVal n + ((dVal n)^2-1)/(12*(cVal n)^3) +
  (((dVal n)^2-1)*(3*(dVal n)^2-7))/(240*(cVal n)^3*((cVal n)^2-(rVal n)^2))

def lowerNumerator (t : ℚ) : ℚ :=
  28*t^24 + 3024*t^23 + 156572*t^22 + 5172156*t^21 + 122369371*t^20 + 2206424754*t^19 + 31496055869*t^18 + 364973853078*t^17 + 3492525189361*t^16 + 27925808790492*t^15 + 188059104987530*t^14 + 1071825627742992*t^13 + 5182093657336537*t^12 + 21253816999367298*t^11 + 73776484843852949*t^10 + 215711119121472558*t^9 + 527200074613081231*t^8 + 1064965904311292064*t^7 + 1749657582705865988*t^6 + 2284392530671416108*t^5 + 2290486550158893280*t^4 + 1671930872839271052*t^3 + 810572143783759280*t^2 + 216472755572592948*t + 18186223121964135

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower_identity (t : ℚ) (ht : 0 ≤ t) :
    (qVal (t+5)+2/3)*lowerVal (t+5)-1 = lowerNumerator t / (315*(t^2+9*t+21)^14) := by
  have hs : 0 < t^2+9*t+21 := by positivity
  have hsp : (t+5)^2-(t+5)+1 = t^2+9*t+21 := by ring
  have hct : (cVal (t+5))^2-(rVal (t+5))^2 = (t+5)^4*((t+4)^4+1) := by
    unfold cVal rVal dVal; ring
  have hct0 : (cVal (t+5))^2-(rVal (t+5))^2 ≠ 0 := by rw [hct]; positivity
  unfold lowerVal qVal
  skip
  unfold cVal dVal lowerNumerator
  rw [hsp]
  field_simp
  <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower_strict (t : ℚ) (ht : 0 ≤ t) :
    0 < (qVal (t+5)+2/3)*lowerVal (t+5)-1 := by
  rw [lower_identity t ht]
  unfold lowerNumerator
  positivity

def upperNumerator (t : ℚ) : ℚ :=
  26*t^14 + 1612*t^13 + 46362*t^12 + 819836*t^11 + 9958385*t^10 + 87898188*t^9 + 581403224*t^8 + 2927810658*t^7 + 11280438711*t^6 + 33094892742*t^5 + 72791311130*t^4 + 116416933660*t^3 + 128020606587*t^2 + 86680806370*t + 27278343429

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upper_identity (t : ℚ) (ht : 0 ≤ t) :
    1-qVal (t+5)*upperVal (t+5) = upperNumerator t / (45*(t+5)^2*(t^2+9*t+21)^6*((t+4)^4+1)) := by
  have hs : 0 < t^2+9*t+21 := by positivity
  have hsp : (t+5)^2-(t+5)+1 = t^2+9*t+21 := by ring
  have hct : (cVal (t+5))^2-(rVal (t+5))^2 = (t+5)^4*((t+4)^4+1) := by
    unfold cVal rVal dVal; ring
  have hct0 : (cVal (t+5))^2-(rVal (t+5))^2 ≠ 0 := by rw [hct]; positivity
  unfold upperVal qVal
  rw [hct]
  unfold cVal dVal upperNumerator
  rw [hsp]
  field_simp
  <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upper_strict (t : ℚ) (ht : 0 ≤ t) :
    0 < 1-qVal (t+5)*upperVal (t+5) := by
  rw [upper_identity t ht]
  unfold upperNumerator
  positivity

end QuarticHarmonic


open Finset
namespace QuarticHarmonic


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem blockLen_pos (n : ℕ) (hn : 1 ≤ n) : 0 < blockLen n := by
  unfold blockLen
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by decide))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem blockLen_cast (n : ℕ) (hn : 1 ≤ n) : (blockLen n:ℚ) = dVal n := by
  unfold blockLen dVal
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le n 1) 4)]
  push_cast [Nat.cast_sub hn]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem center_cast (n : ℕ) (hn : 1 ≤ n) :
    center (((n-1)^4:ℕ):ℚ) (blockLen n) = cVal n := by
  unfold center cVal
  rw [blockLen_cast n hn]
  unfold dVal
  push_cast [Nat.cast_sub hn]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem radius_cast (n : ℕ) (hn : 1 ≤ n) : radius (blockLen n) = rVal n := by
  unfold radius rVal
  rw [blockLen_cast n hn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reciprocalSum_pos (a : ℚ) (d : ℕ) (ha : 0 ≤ a) (hd : 0 < d) :
    0 < reciprocalSum a d := by
  unfold reciprocalSum
  apply sum_pos
  · intro j hj
    apply inv_pos.mpr
    have : (0:ℚ) ≤ j := Nat.cast_nonneg j
    linarith
  · exact ⟨0, mem_range.mpr hd⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quartic_sum_bounds (n : ℕ) (hn : 1 ≤ n) :
    (blockLen n:ℚ)*lowerVal n ≤ reciprocalSum (((n-1)^4:ℕ):ℚ) (blockLen n) ∧
    reciprocalSum (((n-1)^4:ℕ):ℚ) (blockLen n) ≤ (blockLen n:ℚ)*upperVal n := by
  have hd := blockLen_pos n hn
  have ha : (0:ℚ) ≤ ((n-1)^4:ℕ) := Nat.cast_nonneg _
  have hl := lower_sum (((n-1)^4:ℕ):ℚ) (blockLen n) ha hd
  have hu := upper_sum (((n-1)^4:ℕ):ℚ) (blockLen n) ha hd
  rw [center_cast n hn, blockLen_cast n hn] at hl
  rw [center_cast n hn, radius_cast n hn, blockLen_cast n hn] at hu
  rw [blockLen_cast n hn]
  exact ⟨hl,hu⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem qVal_pos (n : ℕ) (hn : 2 ≤ n) : 0 < qVal n := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n:ℚ)-1 := by linarith
  have h2 : 0 < 3*(n:ℚ)^2-3*n+2 := by nlinarith [sq_nonneg ((n:ℚ)-1)]
  unfold qVal
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- A strict rational sandwich valid for every quartic block from index five. -/
theorem harmonic_sandwich (n : ℕ) (hn : 5 ≤ n) :
    qVal n < OMA.S_oeis_a227013_c2.harmonic n ∧ OMA.S_oeis_a227013_c2.harmonic n < qVal n+2/3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hnk : 1 ≤ 5+k := by omega
  have hq := qVal_pos (5+k) (by omega)
  have hd : (0:ℚ) < blockLen (5+k) := by exact_mod_cast blockLen_pos (5+k) hnk
  have hs := reciprocalSum_pos (((5+k-1)^4:ℕ):ℚ) (blockLen (5+k))
    (Nat.cast_nonneg _) (blockLen_pos (5+k) hnk)
  obtain ⟨hl,hu⟩ := quartic_sum_bounds (5+k) hnk
  have hcL := lower_strict (k:ℚ) (Nat.cast_nonneg k)
  have hcU := upper_strict (k:ℚ) (Nat.cast_nonneg k)
  have he : ((5+k:ℕ):ℚ) = (k:ℚ)+5 := by push_cast; ring
  rw [← he] at hcL hcU
  constructor
  · unfold OMA.S_oeis_a227013_c2.harmonic
    apply (lt_div_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_left hu hq.le
    have hh' := mul_pos hd hcU
    nlinarith
  · unfold OMA.S_oeis_a227013_c2.harmonic
    apply (div_lt_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ qVal ((5+k:ℕ):ℚ)+2/3 by linarith)
    have hh' := mul_pos hd hcL
    nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem source_one : source 1 = 1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem source_two : source 2 = 6 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem source_three : source 3 = 40 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem source_four : source 4 = 152 := by decide +kernel


end QuarticHarmonic


namespace QuarticHarmonic

private def p0 (k : ℤ) : ℤ := 81*k^4-54*k^3+15*k^2-2*k
private def p1 (k : ℤ) : ℤ := 81*k^4+54*k^3+15*k^2+2*k
private def p2 (k : ℤ) : ℤ := 81*k^4+162*k^3+123*k^2+42*k+5

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem qVal_mod0 (k : ℕ) : qVal ((3*k : ℕ) : ℚ) = (p0 k : ℚ) := by
  unfold qVal p0
  push_cast
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem qVal_mod1 (k : ℕ) : qVal ((3*k+1 : ℕ) : ℚ) = (p1 k : ℚ) := by
  unfold qVal p1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem qVal_mod2 (k : ℕ) : qVal ((3*k+2 : ℕ) : ℚ) = (p2 k : ℚ) + 1/3 := by
  unfold qVal p2
  push_cast
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem floor_qVal_mod0 (k : ℕ) : ⌊qVal ((3*k : ℕ) : ℚ)⌋ = p0 k := by
  rw [qVal_mod0]
  simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem floor_qVal_mod1 (k : ℕ) : ⌊qVal ((3*k+1 : ℕ) : ℚ)⌋ = p1 k := by
  rw [qVal_mod1]
  simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem floor_qVal_mod2 (k : ℕ) : ⌊qVal ((3*k+2 : ℕ) : ℚ)⌋ = p2 k := by
  rw [qVal_mod2]
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma qVal_floor_fraction (n : ℕ) :
    qVal (n : ℚ) = (⌊qVal (n : ℚ)⌋ : ℚ) ∨
    qVal (n : ℚ) = (⌊qVal (n : ℚ)⌋ : ℚ) + 1/3 := by
  have hmod := Nat.mod_lt n (by decide : 0 < 3)
  have hn := Nat.mod_add_div n 3
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h
  · have he : n=3*(n/3) := by omega
    rw [he, floor_qVal_mod0, qVal_mod0]
    exact Or.inl rfl
  · have he : n=3*(n/3)+1 := by omega
    rw [he, floor_qVal_mod1, qVal_mod1]
    exact Or.inl rfl
  · have he : n=3*(n/3)+2 := by omega
    rw [he, floor_qVal_mod2, qVal_mod2]
    exact Or.inr rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma qVal_floor_upper (n : ℕ) :
    qVal (n : ℚ) + 2/3 ≤ (⌊qVal (n : ℚ)⌋ : ℚ) + 1 := by
  rcases qVal_floor_fraction n with h|h <;> linarith

noncomputable def closedTerm (n : ℕ) : ℤ :=
  if n=1 then 1 else if n=2 then 6 else ⌊qVal (n : ℚ)⌋

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma closedTerm_eq_floor (n : ℕ) (hn : 3 ≤ n) :
    closedTerm n = ⌊qVal (n : ℚ)⌋ := by
  simp [closedTerm, show n≠1 by omega, show n≠2 by omega]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma floor_qVal_recurrence (n : ℕ) :
    ⌊qVal ((n+7 : ℕ) : ℚ)⌋ =
      4*⌊qVal ((n+6 : ℕ) : ℚ)⌋ - 6*⌊qVal ((n+5 : ℕ) : ℚ)⌋ +
      5*⌊qVal ((n+4 : ℕ) : ℚ)⌋ - 5*⌊qVal ((n+3 : ℕ) : ℚ)⌋ +
      6*⌊qVal ((n+2 : ℕ) : ℚ)⌋ - 4*⌊qVal ((n+1 : ℕ) : ℚ)⌋ +
      ⌊qVal (n : ℚ)⌋ := by
  have hmod := Nat.mod_lt n (by decide : 0 < 3)
  have hn := Nat.mod_add_div n 3
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h
  · obtain ⟨k,rfl⟩ : ∃ k, n=3*k := ⟨n/3, by omega⟩
    rw [show 3*k+7=3*(k+2)+1 by omega,
      show 3*k+6=3*(k+2) by omega,
      show 3*k+5=3*(k+1)+2 by omega,
      show 3*k+4=3*(k+1)+1 by omega,
      show 3*k+3=3*(k+1) by omega]
    simp only [floor_qVal_mod0, floor_qVal_mod1, floor_qVal_mod2, p0, p1, p2]
    push_cast
    ring
  · obtain ⟨k,rfl⟩ : ∃ k, n=3*k+1 := ⟨n/3, by omega⟩
    rw [show 3*k+1+7=3*(k+2)+2 by omega,
      show 3*k+1+6=3*(k+2)+1 by omega,
      show 3*k+1+5=3*(k+2) by omega,
      show 3*k+1+4=3*(k+1)+2 by omega,
      show 3*k+1+3=3*(k+1)+1 by omega,
      show 3*k+1+2=3*(k+1) by omega,
      show 3*k+1+1=3*k+2 by omega]
    simp only [floor_qVal_mod0, floor_qVal_mod1, floor_qVal_mod2, p0, p1, p2]
    push_cast
    ring
  · obtain ⟨k,rfl⟩ : ∃ k, n=3*k+2 := ⟨n/3, by omega⟩
    rw [show 3*k+2+7=3*(k+3) by omega,
      show 3*k+2+6=3*(k+2)+2 by omega,
      show 3*k+2+5=3*(k+2)+1 by omega,
      show 3*k+2+4=3*(k+2) by omega,
      show 3*k+2+3=3*(k+1)+2 by omega,
      show 3*k+2+2=3*(k+1)+1 by omega,
      show 3*k+2+1=3*(k+1) by omega]
    simp only [floor_qVal_mod0, floor_qVal_mod1, floor_qVal_mod2, p0, p1, p2]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma closedTerm_recurrence (n : ℕ) (hn : 3 ≤ n) :
    closedTerm (n+7) = 4*closedTerm (n+6)-6*closedTerm (n+5)+
      5*closedTerm (n+4)-5*closedTerm (n+3)+6*closedTerm (n+2)-
      4*closedTerm (n+1)+closedTerm n := by
  rw [closedTerm_eq_floor (n+7) (by omega), closedTerm_eq_floor (n+6) (by omega),
    closedTerm_eq_floor (n+5) (by omega), closedTerm_eq_floor (n+4) (by omega),
    closedTerm_eq_floor (n+3) (by omega), closedTerm_eq_floor (n+2) (by omega),
    closedTerm_eq_floor (n+1) (by omega), closedTerm_eq_floor n hn]
  exact floor_qVal_recurrence n


end QuarticHarmonic


namespace QuarticHarmonic

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem source_eq_floor_large (n : ℕ) (hn : 5 ≤ n) :
    source n = ⌊qVal (n:ℚ)⌋ := by
  obtain ⟨hl,hu⟩ := harmonic_sandwich n hn
  unfold source
  apply Int.floor_eq_iff.mpr
  constructor
  · exact (Int.floor_le (qVal (n:ℚ))).trans hl.le
  · exact hu.trans_le (qVal_floor_upper n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem source_eq_floor (n : ℕ) (hn : 3 ≤ n) :
    source n = ⌊qVal (n:ℚ)⌋ := by
  by_cases h : 5 ≤ n
  · exact source_eq_floor_large n h
  have hn' : n = 3 ∨ n = 4 := by omega
  rcases hn' with rfl|rfl
  · rw [source_three]; norm_num [qVal]
  · rw [source_four]; norm_num [qVal]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Identification of the independently defined OMA.S_oeis_a227013_c2.harmonic-mean sequence. -/
theorem source_eq_closedTerm (n : ℕ) (hn : 1 ≤ n) :
    source n = closedTerm n := by
  by_cases h1 : n=1
  · subst n; rw [source_one]; norm_num [closedTerm]
  by_cases h2 : n=2
  · subst n; rw [source_two]; norm_num [closedTerm]
  have h3 : 3 ≤ n := by omega
  rw [source_eq_floor n h3, closedTerm_eq_floor n h3]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Same-index corrected explicit formula for all indices from three. -/
theorem corrected_formula (n : ℕ) (hn : 3 ≤ n) :
    source n = ⌊(n:ℚ)^4-2*(n:ℚ)^3+5*(n:ℚ)^2/3-2*(n:ℚ)/3⌋ := by
  rw [source_eq_floor n hn]
  congr 1
  unfold qVal
  ring


end QuarticHarmonic


namespace QuarticHarmonic
open PowerSeries

/-- Coefficient n is the source's positive-index value at n+1. -/
noncomputable def closedSeries : PowerSeries ℤ := PowerSeries.mk (fun n => closedTerm (n+1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma closedSeries_coeff (n : ℕ) : coeff n closedSeries = closedTerm (n+1) := by
  simp [closedSeries]

noncomputable def recurrenceDenominator : PowerSeries ℤ :=
  1-C 4*X^1+C 6*X^2-C 5*X^3+C 5*X^4-
    C 6*X^5+C 4*X^6-X^7

noncomputable def recurrenceNumerator : PowerSeries ℤ :=
  1+C 2*X^1+C 22*X^2+C 23*X^3+C 20*X^4+
    C 4*X^5-C 2*X^6+C 3*X^7-X^8

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma numerator_coeff (n : ℕ) :
    coeff n recurrenceNumerator =
      (if n=0 then 1 else 0)+(if n=1 then 2 else 0)+
      (if n=2 then 22 else 0)+(if n=3 then 23 else 0)+
      (if n=4 then 20 else 0)+(if n=5 then 4 else 0)-
      (if n=6 then 2 else 0)+(if n=7 then 3 else 0)-(if n=8 then 1 else 0) := by
  simp only [recurrenceNumerator, map_add, map_sub, coeff_one,
    coeff_X_pow, coeff_C_mul_X_pow]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma product_coeff (n : ℕ) :
    coeff n (recurrenceDenominator*closedSeries) =
      closedTerm (n+1)-4*(if 1≤n then closedTerm (n-1+1) else 0)+
      6*(if 2≤n then closedTerm (n-2+1) else 0)-
      5*(if 3≤n then closedTerm (n-3+1) else 0)+
      5*(if 4≤n then closedTerm (n-4+1) else 0)-
      6*(if 5≤n then closedTerm (n-5+1) else 0)+
      4*(if 6≤n then closedTerm (n-6+1) else 0)-
      (if 7≤n then closedTerm (n-7+1) else 0) := by
  simp only [recurrenceDenominator, sub_mul, add_mul, one_mul,
    mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul',
    closedSeries, coeff_mk]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma recurrence_generating_function :
    recurrenceDenominator*closedSeries = recurrenceNumerator := by
  ext n
  rw [product_coeff, numerator_coeff]
  by_cases hn : n < 9
  · interval_cases n <;> norm_num [closedTerm, qVal]
  · have h1 : 1≤n := by omega
    have h2 : 2≤n := by omega
    have h3 : 3≤n := by omega
    have h4 : 4≤n := by omega
    have h5 : 5≤n := by omega
    have h6 : 6≤n := by omega
    have h7 : 7≤n := by omega
    have h0ne : n≠0 := by omega
    have h1ne : n≠1 := by omega
    have h2ne : n≠2 := by omega
    have h3ne : n≠3 := by omega
    have h4ne : n≠4 := by omega
    have h5ne : n≠5 := by omega
    have h6ne : n≠6 := by omega
    have h7ne : n≠7 := by omega
    have h8ne : n≠8 := by omega
    simp only [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos h5,
      if_pos h6, if_pos h7, if_neg h0ne, if_neg h1ne, if_neg h2ne,
      if_neg h3ne, if_neg h4ne, if_neg h5ne, if_neg h6ne, if_neg h7ne, if_neg h8ne]
    have hr := closedTerm_recurrence (n-6) (by omega)
    rw [show n-6+7=n+1 by omega, show n-6+6=n-1+1 by omega,
      show n-6+5=n-2+1 by omega, show n-6+4=n-3+1 by omega,
      show n-6+3=n-4+1 by omega, show n-6+2=n-5+1 by omega] at hr
    rw [show n-7+1=n-6 by omega]
    linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma denominator_factorization : sourceDenominator = -recurrenceDenominator := by
  unfold sourceDenominator recurrenceDenominator
  norm_num only [map_ofNat]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma numerator_normalization : sourceNumerator = -recurrenceNumerator := by
  unfold sourceNumerator recurrenceNumerator
  norm_num only [map_ofNat]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma closed_generating_function : sourceDenominator*closedSeries = sourceNumerator := by
  rw [denominator_factorization, numerator_normalization, neg_mul,
    recurrence_generating_function]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma sourceDenominator_constant : coeff 0 sourceDenominator = -1 := by
  norm_num [sourceDenominator]


end QuarticHarmonic


namespace QuarticHarmonic
open PowerSeries

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sourceSeries_coeff (n : ℕ) : coeff n sourceSeries = source (n+1) := by
  simp [sourceSeries]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sourceSeries_eq_closedSeries : sourceSeries = closedSeries := by
  ext n
  rw [sourceSeries_coeff, closedSeries_coeff, source_eq_closedTerm (n+1) (by omega)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- The exact conjectured numerator and denominator from A227013. -/
theorem source_generating_function : sourceDenominator * sourceSeries = sourceNumerator := by
  rw [sourceSeries_eq_closedSeries]
  exact closed_generating_function

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem source_recurrence (n : ℕ) (hn : 3 ≤ n) :
    source (n+7) = 4*source (n+6)-6*source (n+5)+5*source (n+4)-
      5*source (n+3)+6*source (n+2)-4*source (n+1)+source n := by
  rw [source_eq_closedTerm (n+7) (by omega), source_eq_closedTerm (n+6) (by omega),
    source_eq_closedTerm (n+5) (by omega), source_eq_closedTerm (n+4) (by omega),
    source_eq_closedTerm (n+3) (by omega), source_eq_closedTerm (n+2) (by omega),
    source_eq_closedTerm (n+1) (by omega), source_eq_closedTerm n (by omega)]
  exact closedTerm_recurrence n hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem recurrence_fails_at_nine :
    source 9 ≠ 4*source 8-6*source 7+5*source 6-5*source 5+
      6*source 4-4*source 3+source 2 := by
  rw [source_eq_closedTerm 9 (by decide), source_eq_closedTerm 8 (by decide),
    source_eq_closedTerm 7 (by decide), source_eq_closedTerm 6 (by decide),
    source_eq_closedTerm 5 (by decide), source_eq_closedTerm 4 (by decide),
    source_eq_closedTerm 3 (by decide), source_eq_closedTerm 2 (by decide)]
  norm_num [closedTerm, qVal]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem shifted (n : ℕ) (hn : 1 ≤ n) : (source (n+2) : ℚ) = proposed n := by
  rw [source_eq_floor _ (by omega)]
  unfold proposed
  let k := n / 3
  rcases (show n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 by unfold k; omega) with h|h|h
  · rw [if_pos (show n%3 = 0 by omega), h, floor_qVal_mod2]
    unfold p2
    push_cast
    ring
  · rw [if_neg (show n%3 ≠ 0 by omega), show n+2 = 3*(k+1) by omega, floor_qVal_mod0, h]
    unfold p0
    push_cast
    ring
  · rw [if_neg (show n%3 ≠ 0 by omega), show n+2 = 3*(k+1)+1 by omega, floor_qVal_mod1, h]
    unfold p1
    push_cast
    ring

end QuarticHarmonic

open QuarticHarmonic in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227013_c2.main :=
  ⟨source_one, source_two, shifted, source_recurrence, recurrence_fails_at_nine,
    source_generating_function⟩

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.


-/
