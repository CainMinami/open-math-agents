-- corrects: arxiv-1909.04281
import Mathlib

/-!
On parametrized families of numerical semigroups, https://arxiv.org/abs/1909.04281
(Franklin Kerstetter, Christopher O'Neill).

Conjecture (Conjecture 1.1, in the words of the abstract): for `P_n = ⟨f_1(n), ..., f_k(n)⟩` with polynomials `f_i`, "for large n, the
Betti numbers, Frobenius number, genus, and type of P_n each coincide with a quasipolynomial".

Partial answer: `main` proves the conjecture for the Frobenius number, the genus and the type when `k = 2`,
for arbitrary integer polynomials `f, g` whose values are `> 1` and coprime for all `n ≥ N`: for `n ≥ N`
the Frobenius number is `(fg - f - g)(n)`, twice the genus is `((f - 1)(g - 1))(n)` and the type is `1`,
so all three are polynomials in `n`. Betti numbers and `k ≥ 3` are not covered.
Model: `P_n` is `AddSubmonoid.closure {f(n), g(n)}` in `ℕ`; the genus is the number of gaps, the type the
number of pseudo-Frobenius numbers (gaps `x` with `x + s ∈ P_n` for every nonzero `s ∈ P_n`).
These are the classical two-generator formulas (Sylvester); this case is standard, not new. Remark 1.2 of the
paper also reports that a proof of the eventual quasipolynomiality in general has since appeared elsewhere.
The parent stated the paper's Theorem 3.7 on weighted factorization lengths, not the conjecture.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1909_04281_c2

open Polynomial

/-- The semigroup `P_n = ⟨f(n), g(n)⟩`, as a set of natural numbers. -/
def P (f g : ℤ[X]) (n : ℕ) : Set ℕ :=
  (AddSubmonoid.closure ({(f.eval (n : ℤ)).toNat, (g.eval (n : ℤ)).toNat} : Set ℕ) : Set ℕ)

/-- Pseudo-Frobenius numbers of a submonoid `S` of `ℕ`. -/
def PF (S : Set ℕ) : Set ℕ := {x | x ∉ S ∧ ∀ s ∈ S, s ≠ 0 → x + s ∈ S}

theorem main : ∀ (f g : ℤ[X]) (N : ℕ),
    (∀ n ≥ N, 1 < f.eval (n : ℤ) ∧ 1 < g.eval (n : ℤ) ∧ IsCoprime (f.eval (n : ℤ)) (g.eval (n : ℤ))) →
    ∀ n ≥ N,
      IsGreatest (P f g n)ᶜ ((f * g - f - g).eval (n : ℤ)).toNat ∧
      2 * ((P f g n)ᶜ.ncard : ℤ) = ((f - 1) * (g - 1)).eval (n : ℤ) ∧
      (PF (P f g n)).ncard = 1 := by sorry

end OMA.S_arxiv_1909_04281_c2
