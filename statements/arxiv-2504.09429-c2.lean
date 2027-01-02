-- corrects: arxiv-2504.09429
import Mathlib

/-!
# Uniformity of the Galois groups of the reductions modulo p of a D-finite series

Source: https://arxiv.org/abs/2504.09429 (version 2; Xavier Caruso, Florian Fürnsinn and Daniel
Vargas-Montoya, "Galois groups of reductions modulo p of D-finite series"), Section 2.2.2,
Conjecture 2.2.6: "Let f(x) ∈ ℚ[[x]] be a D-finite series and let n be the minimal order of a
differential operator that annihilates f(x). Then, there exist a number field K and a family
(G_1, ..., G_t) of subgroups of GL_n(K) such that the following holds: for almost all rational
primes p for which f(x) mod p is well defined and algebraic over 𝔽_p(x), and for any prime 𝔭 of K
above p, there exists an index i ∈ {1, ..., t} such that (a) the residual splitting field of f(x)
mod p is contained in k_𝔭, and (b) there exists an (abstract) isomorphism of groups
Gal(f(x) | k_𝔭(x)) ≃ image(G_i ∩ GL_n(O_(𝔭)) → GL_n(k_𝔭))".

**What was wrong.** The statement was a list of congruences for central binomial coefficients, which
are classical. Galois groups did not appear.

**What changed.** Conjecture 2.2.6 is stated.

Notes.
* f is given by its coefficients a : ℕ → ℚ. A differential operator of order n is
  p_0 + p_1 D + ... + p_n D^n with polynomials p_i ∈ ℚ[x] and p_n ≠ 0. The i-th derivative of
  ∑ a_m x^m is ∑ (m + 1) ... (m + i) a_(m + i) x^m.
* A prime 𝔭 of K above p with its residue field is a surjective ring homomorphism from the ring of
  integers of K to a field k of characteristic p.
* f mod p is well defined if p divides no denominator of a coefficient. It is taken in k[[x]], and
  it is algebraic over 𝔽_p(x) exactly if it is algebraic over k(x).
* Gal(f | k(x)) is the Galois group of the splitting field of the minimal polynomial of f over k(x).
* The residual splitting field (Definition 2.2.4) is the field of constants of the splitting field
  over 𝔽_p(x). By the proof of Lemma 2.2.5 the splitting field S' over k(x) is its compositum with
  k(x). So (a) says that all elements of S' that are algebraic over k are in k.
* An isomorphism onto the image in (b) is an injective homomorphism to GL_n(k) with this range.
-/

namespace OMA.S_arxiv_2504_09429_c2

open Polynomial

/-- A differential operator of order n over ℚ[x] annihilates the series with coefficients a. -/
def HasOperator (a : ℕ → ℚ) (n : ℕ) : Prop :=
  ∃ p : Fin (n + 1) → ℚ[X], p (Fin.last n) ≠ 0 ∧
    ∑ i : Fin (n + 1), (p i : PowerSeries ℚ) *
      PowerSeries.mk (fun m : ℕ =>
        ((m + (i : ℕ)).descFactorial (i : ℕ) : ℚ) * a (m + (i : ℕ))) = 0

/-- The reduction of the series in k((x)), for a field k of characteristic p. -/
noncomputable def reduction (k : Type) [Field k] (a : ℕ → ℚ) : LaurentSeries k :=
  HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk (fun m : ℕ => ((a m : ℚ) : k)))

open scoped RatFunc in
/-- The minimal polynomial over k(x) of the reduction. -/
noncomputable def minimalPolynomial (k : Type) [Field k] (a : ℕ → ℚ) : (RatFunc k)[X] :=
  minpoly (RatFunc k) (reduction k a)

open scoped RatFunc in
/-- The reduction is algebraic over k(x). -/
def ReductionIsAlgebraic (k : Type) [Field k] (a : ℕ → ℚ) : Prop :=
  IsAlgebraic (RatFunc k) (reduction k a)

/-- z lies in the localization of the ring of integers at the kernel of red, and y is its image in
the residue field. -/
def ReducesTo {K k : Type} [Field K] [Field k] (red : NumberField.RingOfIntegers K →+* k)
    (z : K) (y : k) : Prop :=
  ∃ b c : NumberField.RingOfIntegers K, red c ≠ 0 ∧ z * (c : K) = (b : K) ∧ y * red c = red b

/-- The image of G ∩ GL_n(O_(𝔭)) in GL_n(k). -/
def reducedGroup {K k : Type} [Field K] [Field k] (red : NumberField.RingOfIntegers K →+* k)
    {n : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Set (Matrix.GeneralLinearGroup (Fin n) k) :=
  {h | ∃ g ∈ G, ∀ i j : Fin n,
    ReducesTo red ((g : Matrix (Fin n) (Fin n) K) i j) ((h : Matrix (Fin n) (Fin n) k) i j) ∧
    ReducesTo red (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) i j)
      (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) i j)}

/-- k contains all constants of the splitting field over k(x). -/
def ContainsConstants (k : Type) [Field k] (a : ℕ → ℚ) : Prop :=
  ∀ z : (minimalPolynomial k a).SplittingField,
    (∃ q : k[X], q ≠ 0 ∧
      eval₂ ((algebraMap (RatFunc k) (minimalPolynomial k a).SplittingField).comp
        (algebraMap k (RatFunc k))) z q = 0) →
    ∃ c : k, algebraMap (RatFunc k) (minimalPolynomial k a).SplittingField
      (algebraMap k (RatFunc k) c) = z

/-- The Galois groups of the reductions come from finitely many groups over one number field. -/
theorem main : ∀ (a : ℕ → ℚ) (n : ℕ), IsLeast {m : ℕ | HasOperator a m} n →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (t : ℕ)
      (G : Fin t → Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (B : Finset ℕ),
      ∀ p : ℕ, p.Prime → p ∉ B → (∀ m : ℕ, ¬ p ∣ (a m).den) →
        ∀ (k : Type) [Field k] [CharP k p] (red : NumberField.RingOfIntegers K →+* k),
          Function.Surjective red → ReductionIsAlgebraic k a →
          ContainsConstants k a ∧
          ∃ (i : Fin t) (φ : (minimalPolynomial k a).Gal →*
              Matrix.GeneralLinearGroup (Fin n) k),
            Function.Injective φ ∧ Set.range φ = reducedGroup red (G i) := by
  sorry

end OMA.S_arxiv_2504_09429_c2
