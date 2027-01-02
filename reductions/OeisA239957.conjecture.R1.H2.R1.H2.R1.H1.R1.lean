import OMAReductions.R_OeisA239957_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Detecting a seed prime by power sums

Use the square box of side the integer fourth root of p minus two.
Each sum of two squares in the box is positive and below p. Euler's
criterion detects a nonsquare if the binomial convolution differs from
the area. Factoring off a square and applying reciprocity gives a prime
in the required interval.
-/
namespace OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → (p % 8 = 1 ∨ p % 8 = 7) →
    ∀ x y : ℕ, ¬ IsSquare ((x : ZMod p)^2 + (y : ZMod p)^2) →
      ∃ r : ℕ, r.Prime ∧ r % 4 = 1 ∧ r ≤ x^2 + y^2 ∧ ¬ IsSquare (p : ZMod r)

def H2 : Prop :=
  ∀ p L e : ℕ, (∑ x ∈ Icc 1 L, ∑ y ∈ Icc 1 L, ((x : ZMod p)^2 + (y : ZMod p)^2)^e) =
    ∑ j ∈ range (e+1), (e.choose j : ZMod p) *
      (∑ x ∈ Icc 1 L, ((x : ZMod p)^2)^j) * (∑ y ∈ Icc 1 L, ((y : ZMod p)^2)^(e-j))

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2551 < p →
    (∀ a : ℕ, p ≠ 2^a+1) →
    (∀ r q : ℕ, q.Prime → Odd q → p ≠ 2^(r+1)*q+1) →
    p % 8 = 1 ∨ p % 8 = 7 →
    let L := (p-2).sqrt.sqrt
    let M (j : ℕ) := ∑ x ∈ Icc 1 L, ((x : ZMod p)^2)^j
    (∑ j ∈ range (p/2+1), ((p/2).choose j : ZMod p) * M j * M (p/2-j)) ≠ (L : ZMod p)^2

theorem main : H1 → H2 → H3 → OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ p hp hb ha hq h8
  let _ : Fact p.Prime := ⟨hp⟩
  let L := (p-2).sqrt.sqrt
  have bound : 2 * (p-2).sqrt < p := by
    have h := Nat.sqrt_le (p-2)
    by_cases hle : (p-2).sqrt ≤ 1
    · omega
    have hmul := Nat.mul_le_mul_right (p-2).sqrt (show 2 ≤ (p-2).sqrt by omega)
    omega
  by_contra hn
  have ones (x : ℕ) (hx : x ∈ Icc 1 L) (y : ℕ) (hy : y ∈ Icc 1 L) :
      ((x : ZMod p)^2 + (y : ZMod p)^2)^(p/2) = 1 := by
    have hx' := Nat.le_sqrt.mp (mem_Icc.mp hx).2
    have hy' := Nat.le_sqrt.mp (mem_Icc.mp hy).2
    have hl : x^2 + y^2 ≤ 2 * (p-2).sqrt := by rw [sq,sq]; omega
    have hz : (x : ZMod p)^2 + (y : ZMod p)^2 ≠ 0 := by
      intro he
      have hd : p ∣ x^2 + y^2 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact he)
      have hx0 := (mem_Icc.mp hx).1
      exact (not_le_of_gt (hl.trans_lt bound)) (Nat.le_of_dvd (by positivity) hd)
    apply (ZMod.euler_criterion p hz).mp
    by_contra hns
    obtain ⟨r,hr,h4,hlt,hs⟩ := h₁ p hp (by omega) h8 x y hns
    exact hn ⟨r,hr,h4,by omega,hs⟩
  have ht := h₃ p hp hb ha hq h8
  apply ht
  refine (h₂ p L (p/2)).symm.trans ?_
  calc
    _ = ∑ _x ∈ Icc 1 L, ∑ _y ∈ Icc 1 L, (1 : ZMod p) :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => ones x hx y hy
    _ = (L : ZMod p)^2 := by simp [sq]

end OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H1_R1
