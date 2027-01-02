-- corrects: mse-4969667
import Mathlib

/-!
Can Dickson's conjecture with b_i = 1 be proven for one n?, https://math.stackexchange.com/questions/4969667
Credit: @pankajarm
The question: for offsets a_1, ..., a_k with no obvious divisibility obstruction, is there one n with all
a_i + n prime? For k ≥ 2 this contains the twin prime problem and stays open; it is not covered.
Partial answer: (1) the obstruction is a finite check: a finite set of offsets (naturals) is admissible
(for every prime p some shift t makes no a + t divisible by p) if and only if for every prime p ≤ k
the residues of the offsets mod p miss at least one class, where k is the number of offsets;
(2) the case k = 1: every a has a + n prime for arbitrarily large n (Euclid).
Both facts are standard. The definition of admissibility is the parent's (by @Genbox); the parent
proved only that one translate for all families gives arbitrarily large ones, a reformulation.
-/

namespace OMA.S_mse_4969667_c2

/-- For every prime `p` some shift `t` makes no `a + t` (with `a` an offset) divisible by `p`. -/
def admissible (offsets : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ a ∈ offsets, ¬ p ∣ a + t

theorem main :
    (∀ offsets : Finset ℕ, admissible offsets ↔
      ∀ p : ℕ, p.Prime → p ≤ offsets.card → (offsets.image (· % p)).card < p) ∧
    (∀ a B : ℕ, ∃ n > B, (a + n).Prime) := by sorry

end OMA.S_mse_4969667_c2
