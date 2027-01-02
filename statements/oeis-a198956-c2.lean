-- corrects: oeis-a198956
import Mathlib

/-!
Andrew Howroyd's conjecture as printed at https://oeis.org/A198956.
We use the convolution of A004016 and A106402 listed by Michael Somos.
Their generating functions (https://oeis.org/A004016 and https://oeis.org/A106402)
are 1 + 6 ∑ R(q^k) and ∑ k² R(q^k), respectively, over positive k,
where R(t) = t/(1+t+t²) = (t-t²)/(1-t³).
The second series starts at degree one, so its constant coefficient is zero.
The offset-zero table https://oeis.org/A198956/b198956.txt starts 0,1,9,27.
-/

namespace OMA.S_oeis_a198956_c2

/-- Coefficient of degree n in R(q^k), for positive k. -/
def term (n k : ℕ) : ℤ :=
  if n % k = 0 then
    match (n / k) % 3 with
    | 1 => 1
    | 2 => -1
    | _ => 0
  else 0

def psi (n : ℕ) : ℤ :=
  if n = 0 then 1 else 6 * ((List.range n).map fun i => term n (i+1)).sum

def cube (n : ℕ) : ℤ :=
  ((List.range n).map fun i => ((i+1 : ℕ) : ℤ)^2 * term n (i+1)).sum

def a (n : ℕ) : ℤ :=
  ((List.range (n+1)).map fun i => psi i * cube (n-i)).sum

theorem main :
    a 1 = 1 ∧
    (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → a (m*n) = a m * a n) ∧
    (∀ e : ℕ, 1 ≤ e → a (3^e) = (3 : ℤ)^e) ∧
    (∀ p : ℕ, p.Prime → p ≠ 3 → ∀ e : ℕ, 1 ≤ e →
      a (p^e) = ((ArithmeticFunction.sigma 3 (p^e) : ℕ) : ℤ)) := by sorry

end OMA.S_oeis_a198956_c2
