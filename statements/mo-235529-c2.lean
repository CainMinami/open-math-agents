-- corrects: mo-235529
import Mathlib

/-!
MathOverflow 235529. Take positive j as in the example. Supply the modular
inverse a of k (computable once by extended Euclid). The recursion reverses
the progression when needed so the next modulus is at most half as large.
The variable-k question is given both for canonical k and for unrestricted
integer k > m. In the latter case require invertibility explicitly.
-/
namespace OMA.S_mo_235529_c2

def step (recFn : ℤ → ℤ → ℤ → ℤ → ℤ) (p a b n : ℤ) : ℤ :=
  let q := (a*n+b) / p
  if q ≤ 0 then b else min b (recFn a (-p) (b-p) (q-1))

def solve : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ
  | 0, _, _, b, _ => b
  | f+1, p, a, b, n =>
    let r := a % p
    if 2*r ≤ p then step (solve f) p r (b % p) n
    else step (solve f) p (p-r) ((a*n+b) % p) n

def feasible (p m : ℤ) (allowed : ℤ → Prop) : Set ℤ :=
  {i | 0 ≤ i ∧ i < p ∧ ∃ k j : ℤ, m < k ∧ allowed k ∧
    1 ≤ j ∧ j ≤ m ∧ k*i ≡ j [ZMOD p]}

theorem main : ∀ (P : ℕ), P.Prime → ∀ m : ℤ, 1 ≤ m →
    (∀ k t a : ℤ, m < k → k*a ≡ 1 [ZMOD (P : ℤ)] →
      IsLeast {i : ℤ | ∃ j : ℤ, 1 ≤ j ∧ j ≤ m ∧ i = (a*(j-t)) % (P : ℤ)}
        (solve P P a (a*(1-t)) (m-1))) ∧
    (m+1 < (P : ℤ) → IsLeast (feasible P m (fun k => k < P)) 2) ∧
    IsLeast (feasible P m (fun k => ∃ a : ℤ, k*a ≡ 1 [ZMOD (P : ℤ)]))
      (if (P : ℤ) ≤ m then 0 else 1) := by sorry

end OMA.S_mo_235529_c2
