-- corrects: mo-27738
import Mathlib

/-! MathOverflow 27738. Signed ordered tuples are lists of length n.
For positive dimension, the final flatMap performs one square-root
completion per partial tuple. The bound counts these calls, not bit operations. -/
namespace OMA.S_mo_27738_c2

def energy (xs : List ℤ) : ℤ := (xs.map (fun x => x ^ 2)).sum

def radius (b : ℤ) : ℕ := Nat.sqrt b.toNat

def choices (b : ℤ) : List ℤ :=
  let r := radius b
  (List.range (2*r+1)).map (fun j : ℕ => (j : ℤ) - r)

def partials (b : ℤ) : ℕ → List (List ℤ)
  | 0 => if 0 ≤ b then [[]] else []
  | k+1 => (partials b k).flatMap fun xs =>
      (choices (b - energy xs)).map (fun z => z :: xs)

def roots (b : ℤ) : List ℤ :=
  let r : ℤ := radius b
  if r^2 = b then (if r = 0 then [0] else [r, -r]) else []

def solve (n : ℕ) (a : ℤ) : List (List ℤ) :=
  match n with
  | 0 => if a^2 = 1 then [[]] else []
  | k+1 => (partials (a^2-1) k).flatMap fun xs =>
      (roots (a^2-1-energy xs)).map (fun z => z :: xs)

theorem main : ∀ (n : ℕ) (a : ℤ),
    (∀ xs : List ℤ, xs ∈ solve n a ↔ xs.length = n ∧ a^2 = 1 + energy xs) ∧
    (solve n a).Nodup ∧
    (∀ k : ℕ, n = k+1 →
      (partials (a^2-1) k).length ≤ (2 * a.natAbs + 1)^k) := by
  sorry

end OMA.S_mo_27738_c2
