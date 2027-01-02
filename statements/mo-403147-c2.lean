-- corrects: mo-403147
import Mathlib

/-!
Smallest prime p such that 2 ∣ ord_p(q), https://mathoverflow.net/questions/403147
Credit: @pankajarm
Background result: the reductions behind the question, proved for a prime q and an odd prime p ≠ q, with
ord_p(q) = orderOf (q : ZMod p).
(1) ord_p(q) is even iff p divides q^k + 1 for some k ≥ 1 (the equivalent form in the question);
(2) if q is a quadratic non-residue mod p then ord_p(q) is even;
(3) if p ≡ 3 (mod 4) the converse holds, so the condition is exactly q being a non-residue (Terry Tao's comment);
(4) the reciprocity step: if q ≡ 1 (mod 4) and p is a non-residue mod q, then ord_p(q) is even; if q ≡ 3 (mod 4), the
same holds for p ≡ 1 (mod 4) a non-residue mod q and for p ≡ 3 (mod 4) a residue mod q.
So the least odd prime with ord_p(q) even is at most the least odd prime non-residue mod q when q ≡ 1 (mod 4).
No bound better than q^(1/(4√e)+ε), the actual question, is proved here.
-/

namespace OMA.S_mo_403147_c2

theorem main :
    ∀ q p : ℕ, q.Prime → p.Prime → p ≠ 2 → p ≠ q →
      (Even (orderOf (q : ZMod p)) ↔ ∃ k : ℕ, 1 ≤ k ∧ p ∣ q ^ k + 1) ∧
      (¬ IsSquare (q : ZMod p) → Even (orderOf (q : ZMod p))) ∧
      (p % 4 = 3 → (Even (orderOf (q : ZMod p)) ↔ ¬ IsSquare (q : ZMod p))) ∧
      (q % 4 = 1 → ¬ IsSquare (p : ZMod q) → Even (orderOf (q : ZMod p))) ∧
      (q % 4 = 3 → p % 4 = 1 → ¬ IsSquare (p : ZMod q) → Even (orderOf (q : ZMod p))) ∧
      (q % 4 = 3 → p % 4 = 3 → IsSquare (p : ZMod q) → Even (orderOf (q : ZMod p))) := by sorry

end OMA.S_mo_403147_c2
