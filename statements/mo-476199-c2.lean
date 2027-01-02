-- corrects: mo-476199
import Mathlib

/-!
Solving a system of exponential Diophantine equations, https://mathoverflow.net/questions/476199
Credit: @pankajarm
Partial answer: restrictions on solutions of p^x + q = q^y + r = r^z + p with p, q, r prime and x, y, z > 2.
Either p = q = r and x = y = z (a trivial solution), or p, q, r are pairwise distinct odd primes and x, y, z are
pairwise coprime; if moreover x, y, z are all odd then p, q, r are at least 5 and congruent modulo 24. This
strengthens the two remarks in the question (at most one even exponent; one residue class modulo 24).
Whether a nontrivial solution exists is left open here.
-/

namespace OMA.S_mo_476199_c2

theorem main :
    ∀ p q r x y z : ℕ, p.Prime → q.Prime → r.Prime → 2 < x → 2 < y → 2 < z →
      p ^ x + q = q ^ y + r → q ^ y + r = r ^ z + p →
      (p = q ∧ q = r ∧ x = y ∧ y = z) ∨
      ((p ≠ q ∧ q ≠ r ∧ r ≠ p) ∧ (Odd p ∧ Odd q ∧ Odd r) ∧
        (x.Coprime y ∧ y.Coprime z ∧ z.Coprime x) ∧
        (Odd x → Odd y → Odd z →
          (5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r) ∧ p ≡ q [MOD 24] ∧ q ≡ r [MOD 24])) := by sorry

end OMA.S_mo_476199_c2
