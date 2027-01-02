-- corrects: mo-402900
import Mathlib

/-!
Is it intractable to locate a sequence of prime/not-prime bits?, https://mathoverflow.net/questions/402900
Credit: @pankajarm
This is a partial answer: it proves the general principle behind Aaron Meyerowitz's answer.
If m + s is a prime larger than the prime p, then m is not ≡ -s (mod p); hence if the set S
of offsets with a prime bit meets p - 1 residue classes mod p, the bit pattern determines
m mod p: any two starts m, m' whose numbers m + s (s ∈ S) are all primes above p satisfy
m ≡ m' (mod p). The complexity question itself is not covered.
-/

namespace OMA.S_mo_402900_c2

theorem main : ∀ (p : ℕ), p.Prime → ∀ (S : Finset ℕ),
    (∀ m : ℕ, ∀ s ∈ S, (m + s).Prime → p < m + s → (m : ZMod p) ≠ -(s : ZMod p)) ∧
    ((S.image (fun s : ℕ => (s : ZMod p))).card = p - 1 →
      ∀ m m' : ℕ, (∀ s ∈ S, (m + s).Prime ∧ p < m + s) →
        (∀ s ∈ S, (m' + s).Prime ∧ p < m' + s) → m ≡ m' [MOD p]) := by
  sorry

end OMA.S_mo_402900_c2
