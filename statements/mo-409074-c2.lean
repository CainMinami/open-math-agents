-- corrects: mo-409074
import Mathlib

/-!
MathOverflow 409074, https://mathoverflow.net/questions/409074
We test the proposed limit itself. The reported counts for 4, 7 and 10
are motivation. In particular the posted program counts both exchanges
of the two copies of 1 at n = 10, whereas the question defines a set.
The fixed list length permits leading zeros. The least significant
digit comes first, which does not affect the set of all permutations.
-/
namespace OMA.S_mo_409074_c2

open Filter Topology

def digitsUpTo (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => Nat.digits 10 (i + 1)

def D (n : ℕ) : ℕ := (digitsUpTo n).length

def S (n : ℕ) : Set ℕ :=
  {m | ∃ L : List ℕ, L.Perm (digitsUpTo n) ∧ m = Nat.ofDigits 10 L}

def P (n : ℕ) : Set ℕ := {m | m ∈ S n ∧ m.Prime}

theorem main : Tendsto (fun k : ℕ =>
    (Nat.factorial (D (3*k+1) - 1) : ℝ) / (P (3*k+1)).ncard)
    atTop (𝓝 1) := by sorry

end OMA.S_mo_409074_c2
