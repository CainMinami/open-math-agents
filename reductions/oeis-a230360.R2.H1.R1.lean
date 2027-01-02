import OMAReductions.R_oeis_a230360_R2
import Mathlib

/-! The digit-generating polynomials factor over positions. Orthogonality
at the 4^(3k)-th roots of unity counts exactly the matches, with multiplicity
on the ternary side. The zero frequency contributes 2^(8k). A one-sided
estimate on the remaining real sum, allowing a loss of half this amount,
would give at least 4^k / 2 matches at each sufficiently large scale. -/

open OMA.S_oeis_a230360 Finset

namespace OMA.R_oeis_a230360_R2_H1_R1

private lemma linear_cost (k : ℕ) (hk : 6 ≤ k) : 8*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

def H1 : Prop := ∀ (b n : ℕ), 2 ≤ b → ∀ z : ℂ,
    (∑ m ∈ (range (b^n)).filter (BinaryIn b), z^m) =
      ∏ i ∈ range n, (1 + z^(b^i))

def H2 : Prop := ∀ (M : ℕ), M ≠ 0 → ∀ w : ℂ, IsPrimitiveRoot w M →
    ∀ s t : Finset ℕ, (∀ y ∈ t, y < M) →
    (∑ j ∈ range M, (∑ m ∈ s, (w^j)^m) * (∑ y ∈ t, ((w^j)⁻¹)^y)) =
      (M:ℂ) * #(s.filter fun m => m%M ∈ t)

def H3 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ w : ℂ, IsPrimitiveRoot w (4^(3*k)) →
    let F (j : ℕ) := (∏ i ∈ range (5*k), (1 + (w^j)^(3^i))) *
      (∏ i ∈ range (3*k), (1 + ((w^j)⁻¹)^(4^i)));
    -(2:ℝ)^(8*k) ≤ 2 * (∑ j ∈ (range (4^(3*k))).erase 0, F j).re

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230360_R2.H1 := by
  rintro hprod hsum ⟨K,hK⟩
  refine ⟨max K 6, fun k hk => ?_⟩
  let M := 4^(3*k)
  let w := Complex.exp (2 * Real.pi * Complex.I / M)
  have hm : 0 < M := by unfold M; positivity
  have hw : IsPrimitiveRoot w M := Complex.isPrimitiveRoot_exp M hm.ne'
  let F (j : ℕ) := (∏ i ∈ range (5*k), (1 + (w^j)^(3^i))) *
      (∏ i ∈ range (3*k), (1 + ((w^j)⁻¹)^(4^i)))
  let s := (range (3^(5*k))).filter (BinaryIn 3)
  let t := (range M).filter (BinaryIn 4)
  let c := #((range (3^(5*k))).filter fun m => BinaryIn 3 m ∧ BinaryIn 4 (m % M))
  have ct : s.filter (fun m => m%M ∈ t) =
      (range (3^(5*k))).filter (fun m => BinaryIn 3 m ∧ BinaryIn 4 (m%M)) := by
    ext m
    simp [s,t, Nat.mod_lt _ hm, and_assoc]
  have total : (∑ j ∈ range M, F j) = (M:ℂ) * c := by
    have h := hsum M hm.ne' w hw s t (fun y hy => mem_range.mp (mem_filter.mp hy).1)
    rw [ct] at h
    refine Eq.trans ?_ h
    refine sum_congr rfl fun j _ => ?_
    exact congrArg₂ (· * ·) (hprod 3 (5*k) (by decide) (w^j)).symm
      (hprod 4 (3*k) (by decide) ((w^j)⁻¹)).symm
  have f0 : F 0 = (2:ℂ)^(8*k) := by
    simp [F, ← pow_add, show 5*k + 3*k = 8*k by omega]
    ring
  rw [← add_sum_erase _ _ (mem_range.mpr hm), f0] at total
  have realpart := congrArg Complex.re total
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at realpart
  have r2 : ((2:ℂ)^(8*k)).re = (2:ℝ)^(8*k) := by
    exact_mod_cast Complex.ofReal_re ((2:ℝ)^(8*k))
  rw [r2] at realpart
  have estimate : -(2:ℝ)^(8*k) ≤ 2 * (∑ j ∈ (range M).erase 0, F j).re :=
    hK k (by omega) w hw
  have lower : 2^(8*k) ≤ 2 * (M*c) := by
    exact_mod_cast (show (2:ℝ)^(8*k) ≤ 2 * ((M:ℝ)*c) by linarith)
  have small := linear_cost k (by omega)
  have hid : 2^(8*k) = M * (2^k * 2^k) := by
    unfold M
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [hid, mul_left_comm 2 M] at lower
  have hh := Nat.le_of_mul_le_mul_left lower hm
  change 4 * (2^k * k) ≤ c
  nlinarith [Nat.mul_le_mul_left (2^k) small]

end OMA.R_oeis_a230360_R2_H1_R1
