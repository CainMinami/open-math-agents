-- corrects: oeis-a252505
import Mathlib

/-!
OEIS A252505, final Sequence Machine conjecture reported by Antti Karttunen
(14 May 2025). We use the prime exponent formulas in A252505 and A018892
and the formula A140773 = (A007425 + A046951) / 2.
-/
namespace OMA.S_oeis_a252505_c2

def eulerProd (f : ℕ → ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (fun _ k => f k), by simp⟩

/-- Number of fourth-power-free divisors, with exponents from zero to min(k,3). -/
def a252505 := eulerProd (fun k => ↑(min k 3) + 1)

/-- Unordered two-unit-fraction count, (τ(n²)+1)/2 for positive n. -/
def a018892 : ArithmeticFunction ℤ :=
  ⟨fun n => (eulerProd (fun k => 2 * k + 1) n + 1) / 2, by norm_num⟩

/-- Ordered triple factorizations and square divisors give the two terms. -/
def a140773 (n : ℕ) : ℤ :=
  (eulerProd (fun k => ((k : ℤ) + 1) * (k + 2) / 2) n +
   eulerProd (fun k => ↑(k / 2) + 1) n) / 2

def a369255 : ArithmeticFunction ℤ :=
  ⟨fun n => a140773 n % 2, by simp [a140773]⟩

def a378214 : ArithmeticFunction ℤ :=
  ArithmeticFunction.dirichletInverse a369255
    (by have h : a369255 1 = 1 := by norm_num [a369255, a140773, eulerProd]
        exact ⟨1, by rw [h, one_mul], by rw [h, one_mul]⟩)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      a252505 n = ∑ d ∈ n.divisors, a018892 d * a378214 (n / d) := by sorry

end OMA.S_oeis_a252505_c2
