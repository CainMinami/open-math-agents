-- corrects: oeis-a345938
import Mathlib.Init

/-!
Unitary totient quotients, https://oeis.org/A345938
Credit: @pankajarm
Partial answer to Antti Karttunen's comment using a supplied factorization.
Each pair (p,e) represents p^(e+1). The products for the ordinary and
unitary totients agree when all exponents are one. If the ordinary product
divides n−1, all exponents are one and the A345938 quotient is one. The
algebra works for bases above one, without proving a factorization theorem.
-/

namespace OMA.S_oeis_a345938_c2

abbrev Blocks := List (Nat × Nat)

def number : Blocks → Nat
  | [] => 1
  | (p,e)::xs => p^(e+1) * number xs

def phi : Blocks → Nat
  | [] => 1
  | (p,e)::xs => (p^e * (p-1)) * phi xs

def uphi : Blocks → Nat
  | [] => 1
  | (p,e)::xs => (p^(e+1)-1) * uphi xs

def quotient (xs : Blocks) := uphi xs / Nat.gcd (number xs - 1) (uphi xs)

theorem main : ∀ xs : Blocks, (∀ b ∈ xs, 1 < b.1) →
    ((∀ b ∈ xs, b.2 = 0) → uphi xs = phi xs) ∧
    (phi xs ∣ number xs - 1 → (∀ b ∈ xs, b.2 = 0) ∧ quotient xs = 1) := by sorry

end OMA.S_oeis_a345938_c2
