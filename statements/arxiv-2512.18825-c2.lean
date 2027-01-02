-- corrects: arxiv-2512.18825
import Mathlib

/-!
# Arboreal Galois images with dimension zero

Source: https://arxiv.org/abs/2512.18825 (version 3), Introduction, Conjecture 2: "Let f : P¹ → P¹
be a rational map defined over a number field K, and let α ∈ P¹(K) be any non-exceptional point for
f. If dim(G_{f,α}) = 0, then f is K̄-conjugate to a power map, a Chebyshev map, or a Lattès map."

**What was wrong.** The statement was Conjecture 1 of the source (the dimension exists) over every
field. It is false for some infinite extensions of function fields, and it says nothing on dimension
zero.

**What changed.** Conjecture 2 is stated, over number fields.

Notes.
* f = p / q with coprime polynomials p, q, and the degree d ≥ 2 is the larger one of their degrees.
  α = [a : b].
* The n-th iterate is a pair of polynomials (P_n, Q_n), and the points of f⁻ⁿ(α) are the roots of b
  P_n - a Q_n, and possibly the point at infinity, which is rational. So the Galois group of this
  polynomial is the image of G_{f,α} on the level n of the tree.
* By Proposition 7 of the source, the dimension is the limit of the logarithm of the order of this
  group, divided by dⁿ, times a positive constant that depends on d. Dimension zero says that this
  tends to 0.
* α is non-exceptional if its backward orbit is infinite.
* Power maps are x^d and x^(-d). Chebyshev maps are T_d and -T_d, where T_d(x + 1/x) = x^d + x^(-d),
  which is the Dickson polynomial with parameter 1 of Mathlib.
* f is a Lattès map if f ∘ φ = φ ∘ g for a curve of genus 1, a finite morphism φ from it to P¹, and
  a morphism g of degree d from it to itself. Over ℂ this says: there is a non-constant elliptic
  function Θ with f(Θ(z)) = Θ(A z + B). Here Θ = u / v with entire functions u, v without a common
  zero, and K is embedded in ℂ. The choice of the embedding does not matter, because the definition
  is algebraic. This property does not change under conjugation.
* Conversely, for the maps in the conclusion the dimension is 0 (Propositions 23 to 25 of the
  source).
-/

namespace OMA.S_arxiv_2512_18825_c2

open Filter Topology Polynomial

/-- Substitution of P / Q in p, multiplied by Q^d. -/
noncomputable def homogeneousEval {K : Type} [Field K] (d : ℕ) (p P Q : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * P ^ i * Q ^ (d - i)

/-- Numerator and denominator of the n-th iterate of p / q. -/
noncomputable def iteratePair {K : Type} [Field K] (p q : K[X]) (d : ℕ) : ℕ → K[X] × K[X]
  | 0 => (X, 1)
  | n + 1 =>
    (homogeneousEval d p (iteratePair p q d n).1 (iteratePair p q d n).2,
      homogeneousEval d q (iteratePair p q d n).1 (iteratePair p q d n).2)

/-- The polynomial whose roots are the finite points of the n-th preimage of [a : b]. -/
noncomputable def fiber {K : Type} [Field K] (p q : K[X]) (d : ℕ) (a b : K) (n : ℕ) : K[X] :=
  C b * (iteratePair p q d n).1 - C a * (iteratePair p q d n).2

/-- The dimension of the arboreal Galois image is 0 (Proposition 7 of the source). -/
def DimensionZero {K : Type} [Field K] (p q : K[X]) (d : ℕ) (a b : K) : Prop :=
  Tendsto (fun n : ℕ => Real.log (Nat.card (fiber p q d a b n).Gal : ℝ) / (d : ℝ) ^ n)
    atTop (𝓝 0)

/-- The value at (x, y) of the form of degree d that belongs to p. -/
noncomputable def form {L : Type} [Field L] (d : ℕ) (p : L[X]) (x y : L) : L :=
  ∑ i ∈ Finset.range (d + 1), p.coeff i * x ^ i * y ^ (d - i)

/-- f = p / q and h = r / s are conjugate: f ∘ μ = μ ∘ h for the Möbius map
μ(x) = (A x + B) / (M x + N). -/
def Conjugate {L : Type} [Field L] (d : ℕ) (p q r s : L[X]) : Prop :=
  ∃ A B M N : L, A * N - B * M ≠ 0 ∧ ∀ x y : L,
    form d p (A * x + B * y) (M * x + N * y) * (M * form d r x y + N * form d s x y) =
      form d q (A * x + B * y) (M * x + N * y) * (A * form d r x y + B * form d s x y)

/-- p / q is a Lattès map: it is semiconjugate to an affine map of ℂ by an elliptic function
u / v with the periods ω₁ and ω₂. -/
def IsLattes {K : Type} [Field K] (d : ℕ) (p q : K[X]) : Prop :=
  ∃ (σ : K →+* ℂ) (u v : ℂ → ℂ) (ω₁ ω₂ A B : ℂ), Differentiable ℂ u ∧ Differentiable ℂ v ∧
    (∀ z, u z ≠ 0 ∨ v z ≠ 0) ∧ (∃ z w, u z * v w ≠ u w * v z) ∧
    LinearIndependent ℝ ![ω₁, ω₂] ∧
    (∀ z, u (z + ω₁) * v z = u z * v (z + ω₁) ∧ u (z + ω₂) * v z = u z * v (z + ω₂)) ∧
    ∀ z, form d (p.map σ) (u z) (v z) * v (A * z + B) =
      form d (q.map σ) (u z) (v z) * u (A * z + B)

/-- Dimension zero occurs only for power maps, Chebyshev maps and Lattès maps. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K] (p q : K[X]) (d : ℕ) (a b : K),
    2 ≤ d → IsCoprime p q → max p.natDegree q.natDegree = d → (a ≠ 0 ∨ b ≠ 0) →
    {z : AlgebraicClosure K | ∃ n : ℕ, aeval z (fiber p q d a b n) = 0}.Infinite →
    DimensionZero p q d a b →
    ∀ P Q : (AlgebraicClosure K)[X], P = p.map (algebraMap K (AlgebraicClosure K)) →
      Q = q.map (algebraMap K (AlgebraicClosure K)) →
      Conjugate d P Q (X ^ d) 1 ∨ Conjugate d P Q 1 (X ^ d) ∨
      Conjugate d P Q (dickson 1 1 d) 1 ∨ Conjugate d P Q (-dickson 1 1 d) 1 ∨
      IsLattes d p q := by
  sorry

end OMA.S_arxiv_2512_18825_c2
