-- corrects: oeis-a324248
import Mathlib

/-!
OEIS A324248 (https://oeis.org/A324248), with dropping time as in A122458.
The residue test is unconditional. Convergence of the odd-to-odd iteration
ensures that the first strict drop actually exists.
-/
namespace OMA.S_oeis_a324248_c2

def oddPart (n : ℕ) : ℕ :=
  if h : 0 < n ∧ n % 2 = 0 then oddPart (n / 2) else n
termination_by n
decreasing_by omega

def step (n : ℕ) := oddPart (3 * n + 1)

def Collatz : Prop := ∀ n : ℕ, n % 2 = 1 → ∃ k : ℕ, step^[k] n = 1

def residues : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255]

def firstDrop (n k : ℕ) : Prop :=
  step^[k] n < n ∧ ∀ j < k, n ≤ step^[j] n

theorem main : ∀ n : ℕ, 1 < n → n % 2 = 1 →
    ((∀ j : ℕ, j ≤ 5 → n ≤ step^[j] n) ↔ n % 256 ∈ residues) ∧
    (Collatz → ((∃ k : ℕ, 5 < k ∧ firstDrop n k) ↔ n % 256 ∈ residues)) := by sorry

end OMA.S_oeis_a324248_c2
