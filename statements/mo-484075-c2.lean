-- corrects: mo-484075
import Mathlib

/-!
A closed formula for a sum involving hypergeometric functions, https://mathoverflow.net/questions/484075
Credit: @pankajarm
With `₁F₁(a;c;z) = ∑ (a)_k/((c)_k k!) z^k` as in the question, and `0 < r < 1`, proved here:
(1) the inner sums over `p + q = n` of the numerators are elementary: `∑ ₁F₁(1+p;2+n;z) = (n+1)(e^z-1)/z`;
(2) the double sum of the question without its denominators has a closed form, for every `z > 0`:
`∑ (p+q+1) r^(p+q) ₁F₁(1+p;2+p+q;z) = ((e^z-1)/z) (1+r)/(1-r)³`;
(3) every denominator `₁F₁(1+p;2+p+q;1)` lies in `[1, e]`, so the sum `S` of the question converges and
`N/e ≤ S ≤ N`, where `N = ((e^(r²)-1)/r²) (1+r)/(1-r)³` is the closed form (2) at `z = r²`.
This is a partial answer: no closed form is given for the sum with the denominators, which Hjalmar Rosengren's
comment calls extremely unlikely.
-/

namespace OMA.S_mo_484075_c2

/-- Kummer's function `₁F₁(a;c;z)`; `(a)_k` is the rising factorial `a(a+1)...(a+k-1)`. -/
noncomputable def F (a c z : ℝ) : ℝ :=
  ∑' k : ℕ, (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * k.factorial) * z ^ k

/-- The closed form of the sum of the numerators. -/
noncomputable def N (r z : ℝ) : ℝ := (Real.exp z - 1) / z * ((1 + r) / (1 - r) ^ 3)

theorem main :
    (∀ (n : ℕ) (z : ℝ), 0 < z →
      ∑ p ∈ Finset.range (n + 1), F (1 + p) (2 + n) z = (n + 1) * ((Real.exp z - 1) / z)) ∧
    (∀ r z : ℝ, 0 < r → r < 1 → 0 < z →
      HasSum (fun x : ℕ × ℕ => ((x.1 : ℝ) + x.2 + 1) * r ^ (x.1 + x.2) * F (1 + x.1) (2 + x.1 + x.2) z) (N r z)) ∧
    (∀ p q : ℕ, 1 ≤ F (1 + p) (2 + p + q) 1 ∧ F (1 + p) (2 + p + q) 1 ≤ Real.exp 1) ∧
    (∀ r : ℝ, 0 < r → r < 1 → ∃ S : ℝ,
      HasSum (fun x : ℕ × ℕ => ((x.1 : ℝ) + x.2 + 1) * r ^ (x.1 + x.2) *
        (F (1 + x.1) (2 + x.1 + x.2) (r ^ 2) / F (1 + x.1) (2 + x.1 + x.2) 1)) S ∧
      N r (r ^ 2) / Real.exp 1 ≤ S ∧ S ≤ N r (r ^ 2)) := by sorry

end OMA.S_mo_484075_c2
