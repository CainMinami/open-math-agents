-- corrects: mo-435190
import Mathlib

/-!
Is there any approach to solving statements about the natural numbers which are just true by
chance?, https://mathoverflow.net/questions/435190
Credit: @pankajarm
Partial answer, about Marco Ripà's example (OEIS A353025: perfect powers that concatenate a
permutation of 1, ..., n). The parent only tested the least such power for each n; here every
permutation is covered. `main` proves: (1) if n is 2, 3, 5 or 6 mod 9, no permutation of 1, ..., n
concatenates to a perfect power, so A353025 has no term for these n; (2) the list `T` of residues
in the answer is exactly the list of residues mod 100 that contain no cube; (3) the answer's claim
that no cube arises by concatenating distinct members of `T` is false, since 15, 6, 2, 5 give
15625 = 25 ^ 3; (4) the claim becomes true, for all perfect powers, when the last block has two
digits. Ripà's conjecture for the other n and the unprovability questions are not covered.
-/

namespace OMA.S_mo_435190_c2

/-- The number whose decimal expansion is that of the entries of the list, written in order. -/
def concat (l : List ℕ) : ℕ :=
  l.foldl (fun a k => 10 ^ (Nat.digits 10 k).length * a + k) 0

/-- `m = b ^ j` for some `j ≥ 2`. -/
def PerfectPower (m : ℕ) : Prop := ∃ b j : ℕ, 2 ≤ j ∧ m = b ^ j

/-- The residues listed in Ripà's answer. -/
def T : Finset ℕ :=
  {2, 5, 6, 10, 14, 15, 18, 20, 22, 26, 30, 34, 35, 38, 40, 42, 45, 46, 50, 54, 55, 58, 60, 62,
    65, 66, 70, 74, 78, 80, 82, 85, 86, 90, 94, 95, 98}

theorem main :
    (∀ (n : ℕ) (l : List ℕ), n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 5 ∨ n % 9 = 6 →
      l.Perm (List.range' 1 n) → ¬ PerfectPower (concat l)) ∧
    (∀ r < 100, r ∈ T ↔ ∀ b : ℕ, b ^ 3 % 100 ≠ r) ∧
    (∃ l : List ℕ, l.Nodup ∧ (∀ k ∈ l, k ∈ T) ∧ concat l = 25 ^ 3) ∧
    (∀ (l : List ℕ) (k : ℕ), k ∈ T → 10 ≤ k → ¬ PerfectPower (concat (l ++ [k]))) := by sorry

end OMA.S_mo_435190_c2
