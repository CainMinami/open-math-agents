-- corrects: mo-266781
import Mathlib

open Finset

namespace OMA.S_mo_266781_c2

def weight (n k : ℕ) := (n + k).choose k * n.choose k

def alternating (n : ℕ) (g : ℕ → ℂ) :=
  ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (weight n k : ℂ) * g k

def scale (n p : ℕ) : ℕ :=
  2 * ((∑ k ∈ range (n + 1), weight n k) + 1) * 2 ^ p

def accum (n : ℕ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => accum n a k + (-1 : ℤ) ^ k * weight n k * a k

noncomputable def digit (d : ℕ) (x : ℝ) : ℤ := ⌊(d : ℝ) * x⌋

noncomputable def evaluate (n p : ℕ) (a b : ℕ → ℤ) : ℂ :=
  ⟨(accum n a (n+1) : ℝ) / scale n p, (accum n b (n+1) : ℝ) / scale n p⟩

/-- Fixed-point summation with p bits of absolute accuracy. Floor gives one
valid input encoding. Any supplied integers within one unit of the scaled
components work, so certified approximations suffice even near a grid boundary.
Only the final exact rational pair needs decoding. -/
theorem main : ∀ (n p : ℕ) (g : ℕ → ℂ),
    (∀ x : ℝ, |(digit (scale n p) x : ℝ) - scale n p * x| ≤ 1) ∧
    ∀ a b : ℕ → ℤ,
      (∀ k ≤ n, |(a k : ℝ) - scale n p * (g k).re| ≤ 1) →
      (∀ k ≤ n, |(b k : ℝ) - scale n p * (g k).im| ≤ 1) →
      ‖evaluate n p a b - alternating n g‖ ≤ 1 / (2 : ℝ)^p := by sorry

end OMA.S_mo_266781_c2
