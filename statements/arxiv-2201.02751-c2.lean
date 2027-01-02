-- corrects: arxiv-2201.02751
import Mathlib

/-!
# Primes that are norms from ℤ[2^(1/n)], and the congruence x^n ≡ 2

Source: https://arxiv.org/abs/2201.02751 (version 2), Problem 1.9: "Let n > 2 and p a prime such
that p ≡ 1 (mod n). Are the following statements equivalent? (1) The equation x^n ≡ 2 (mod p) has a
solution. (2) The equation D_n^2(x_0, …, x_{n−1}) = p has an integer solution."

**What was wrong.** The statement was quadratic reciprocity, a classical theorem. Problem 1.9 was
not stated.

**What changed.** Problem 1.9 is stated, for all n > 2.

Notes.
* The source asks a question and expects no answer explicitly; it says "We do not have any
  counter-example". The positive form is taken here.
* D_n^2(x_0, …, x_{n−1}) is the norm of x_0 + x_1 θ + … + x_{n−1} θ^{n−1}, where θ^n = 2. It is
  taken here as the norm over ℤ of this element of ℤ[X]/(X^n − 2), which is the same integer, since
  X^n − 2 is irreducible.
* The case n = 2 is classical (p = x² − 2y²), and the source says that n = 3 should follow from the
  arithmetic of ℤ[2^(1/3)].
* (2) implies (1) in general: if the norm of z is p, then ℤ[θ]/(z) is the field with p elements, and
  the image of θ is a solution. The question is (1) implies (2), which holds for every n such that
  all the ideals of norm p of ℤ[θ] are principal. It is thus close to the question whether the field
  ℚ(2^(1/n)) always has class number 1, which is open.
-/

namespace OMA.S_arxiv_2201_02751_c2

open Polynomial

/-- The form D_n^2(x_0, …, x_{n−1}): the norm of ∑ x_i θ^i, where θ is the class of X in
ℤ[X]/(X^n − 2). -/
noncomputable def normForm (n : ℕ) (x : Fin n → ℤ) : ℤ :=
  Algebra.norm ℤ (∑ i : Fin n, x i • AdjoinRoot.root (X ^ n - C 2 : ℤ[X]) ^ (i : ℕ))

/-- **Problem 1.9, positive form.** For n > 2 and a prime p ≡ 1 (mod n), the congruence
x^n ≡ 2 (mod p) has a solution if and only if p is a value of the norm form. -/
theorem main : ∀ n p : ℕ, 2 < n → p.Prime → p ≡ 1 [MOD n] →
    ((∃ x : ℤ, x ^ n ≡ 2 [ZMOD p]) ↔ ∃ x : Fin n → ℤ, normForm n x = p) := by
  sorry

end OMA.S_arxiv_2201_02751_c2
