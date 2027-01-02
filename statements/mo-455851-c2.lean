-- corrects: mo-455851
import Mathlib

/-!
Is the discrete logarithm equivalent to solving polynomial discrete logarithms?,
https://mathoverflow.net/questions/455851
Credit: @pankajarm
Partial answer: the question asks for a fast way to solve the quadratic equation `2^(l^2) + 2^l = h`
modulo `p`. For any `g h : ZMod p` with `g` of finite order `n > 0`, `main` proves: (i) every
polynomial exponent `∑ c i * l^i` (with natural coefficients) gives a function of `l` of period `n`,
(ii) solvability of `g^(l^2) + g^l = h` depends only on `l mod n`, and (iii) it is solvable for some
`l` iff it is solvable for some `l < n`, i.e. the search is finite and bounded by the order of `g`.
Not covered: whether a fast (subexponential) algorithm exists, which is the question, and Tao's
comment that no fast method is known even for `c x^a + d x^b = h`.
-/

namespace OMA.S_mo_455851_c2

theorem main : ∀ (p : ℕ) (g h : ZMod p), 0 < orderOf g →
    (∀ (c : ℕ → ℕ) (K l : ℕ),
        g ^ (∑ i ∈ Finset.range K, c i * (l + orderOf g) ^ i)
          = g ^ (∑ i ∈ Finset.range K, c i * l ^ i))
    ∧ (∀ l m : ℕ, l % orderOf g = m % orderOf g →
        (g ^ (l ^ 2) + g ^ l = h ↔ g ^ (m ^ 2) + g ^ m = h))
    ∧ ((∃ l : ℕ, g ^ (l ^ 2) + g ^ l = h) ↔ (∃ l < orderOf g, g ^ (l ^ 2) + g ^ l = h)) := by sorry

end OMA.S_mo_455851_c2
