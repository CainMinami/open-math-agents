import OMAReductions.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A weighted short interval criterion for two primes. In the upper half of
(0,y], each prime occurs as the base of at most one power. The contribution
of all powers of exponent at least two is therefore bounded by the first
Chebyshev function at the square root of y. It suffices to beat this
error in the second Chebyshev function on one interval ending at y.
The combination of two successive gaps and the boundary estimates are
from the checkpoint by worker x.
-/

open Finset
open scoped ArithmeticFunction
namespace OMA.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private def Gap : Prop :=
  ∀ y : ℕ, 100000 < y → ∃ q : ℕ, q.Prime ∧ q ≤ y ∧ 10 * (y - q)^5 ≤ y^3

private theorem band (y : ℕ) (h1 : 99000 ≤ y) (h2 : y ≤ 100000) :
    ∃ q : ℕ, q.Prime ∧ q ≤ y ∧ 10 * (y - q)^5 ≤ y^3 := by
  have hy : (99000 : ℕ)^3 ≤ y^3 := Nat.pow_le_pow_left h1 3
  by_cases h : y < 99497
  · refine ⟨98999, by norm_num, by omega, ?_⟩
    have hg : (y - 98999)^5 ≤ 498^5 := Nat.pow_le_pow_left (by omega) 5
    norm_num at hy hg ⊢
    linarith
  · refine ⟨99497, by norm_num, by omega, ?_⟩
    have hg : (y - 99497)^5 ≤ 503^5 := Nat.pow_le_pow_left (by omega) 5
    norm_num at hy hg ⊢
    linarith

/-- Two gaps of size at most `(X/10)^(1/5)` and one unit step fit in `(4X)^(1/5)`. -/
private theorem combine (a b X : ℕ) (ha : 10 * a^5 ≤ X) (hb : 10 * b^5 ≤ X) (hX : 10^15 ≤ X) :
    (a + 1 + b)^5 ≤ 4 * X := by
  have hm : 10 * (max a b)^5 ≤ X := by
    rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
  have hab : (a + 1 + b)^5 ≤ (2 * max a b + 1)^5 :=
    Nat.pow_le_pow_left (by have := le_max_left a b; have := le_max_right a b; omega) 5
  by_cases small : max a b < 12
  · have hs : (2 * max a b + 1)^5 ≤ 23^5 := Nat.pow_le_pow_left (by omega) 5
    norm_num at hs hX
    linarith
  · have hk : (12 * (2 * max a b + 1))^5 ≤ (25 * max a b)^5 :=
      Nat.pow_le_pow_left (by omega) 5
    rw [mul_pow, mul_pow] at hk
    norm_num at hk
    linarith

/-- A prime within the gap bound of `x > 100000` exceeds `99000`. -/
private theorem far {x r : ℕ} (hx : 100000 < x) (hr : r ≤ x) (h : 10 * (x - r)^5 ≤ x^3) :
    99000 < r := by
  by_contra hc
  set a := x - r with ha
  have h1 : 1001 ≤ a := by omega
  have h2 : x ≤ 100 * a := by omega
  have h3 : x^3 ≤ (100 * a)^3 := Nat.pow_le_pow_left h2 3
  have h4 : 1001 * 1001 ≤ a^2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
  have h5 : 0 < a^3 := by positivity
  have h6 : a^5 = a^2 * a^3 := by ring
  rw [mul_pow] at h3
  rw [h6] at h
  nlinarith [Nat.mul_le_mul_right (a^3) h4]

private theorem of_gap (h1 : Gap) : OMA.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro x hx
  obtain ⟨r, hr, hrx, hra⟩ := h1 x hx
  have hr0 := far hx hrx hra
  have gap : ∀ y : ℕ, 99000 ≤ y → ∃ q : ℕ, q.Prime ∧ q ≤ y ∧ 10 * (y - q)^5 ≤ y^3 := by
    intro y hy
    by_cases hb : y ≤ 100000
    · exact band y hy hb
    · exact h1 y (by omega)
  obtain ⟨p, hp, hps, hpb⟩ := gap (r - 1) (by omega)
  refine ⟨p, r, hp, hr, by omega, hrx, ?_⟩
  have hs : (r - 1)^3 ≤ x^3 := Nat.pow_le_pow_left (by omega) 3
  have hX : (100000 : ℕ)^3 ≤ x^3 := Nat.pow_le_pow_left hx.le 3
  have e : x - p = (x - r) + 1 + (r - 1 - p) := by omega
  rw [e]
  exact combine _ _ _ hra (hpb.trans hs) (by norm_num at hX ⊢; exact hX)

def H1 : Prop :=
  ∀ (s : Finset ℕ) (y : ℕ), (∀ n ∈ s, y < 2*n ∧ n ≤ y ∧ ¬ n.Prime) →
    (∑ n ∈ s, Λ n) ≤ Real.log 4 * Real.sqrt y

def H2 : Prop :=
  ∀ y : ℕ, 100000 < y → ∃ m : ℕ, y ≤ 2*m ∧ m < y ∧ 10 * (y-(m+1))^5 ≤ y^3 ∧
    Real.log 4 * Real.sqrt y < Chebyshev.psi y - Chebyshev.psi m



theorem main : H1 → H2 → OMA.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bound growth
  apply of_gap
  intro y hy
  obtain ⟨m,hl,hu,hw,hm⟩ := growth y hy
  have hsum : Chebyshev.psi y - Chebyshev.psi m = ∑ i ∈ Ioc m y, Λ i := by
    simp only [Chebyshev.psi,Nat.floor_natCast]
    have hd : Disjoint (Ioc 0 m) (Ioc m y) := by
      simp only [disjoint_left,mem_Ioc]
      intros
      omega
    have he : Ioc 0 m ∪ Ioc m y = Ioc 0 y := by
      ext i
      simp only [mem_union,mem_Ioc]
      omega
    rw [← he,sum_union hd]
    ring
  have hex : ∃ q ∈ Ioc m y, q.Prime := by
    by_contra! hn
    rw [hsum] at hm
    apply hm.not_ge
    apply bound
    intro n h
    exact ⟨by have := mem_Ioc.mp h; omega,(mem_Ioc.mp h).2,hn _ h⟩
  obtain ⟨q,hq,hp⟩ := hex
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hq
  exact ⟨q,hp,hhi,(Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left
    (show y-q ≤ y-(m+1) by omega) 5)).trans hw⟩

end OMA.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

