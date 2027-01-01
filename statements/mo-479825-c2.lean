-- corrects: mo-479825
import Mathlib

/-!
Hall–Littlewood polynomials for arbitrary integer tuples
https://mathoverflow.net/questions/479825

The unnormalized polynomial for the shifted tuple is computed by successive
synthetic divisions. The first identity holds in the polynomial ring itself,
so the output can be specialized even on diagonals. Undoing the common
shift gives a Laurent polynomial. For the parent's P convention divide
also by the scalar v, when nonzero. One may take K = ℚ(t).
-/
namespace OMA.S_mo_479825_c2
noncomputable section
open MvPolynomial
variable {n : ℕ} {K : Type} [Field K]

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

def alt {R : Type} [CommRing R] (t : R) (x : Fin n → R) (w : Fin n → R → R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) *
    (∏ i, w i (x (σ i))) * ∏ p ∈ pairs n, (x (σ p.1) - t * x (σ p.2))

def delta {R : Type} [CommRing R] (x : Fin n → R) : R :=
  ∏ p ∈ pairs n, (x p.1 - x p.2)

def shift (l : Fin n → ℤ) : ℕ := Finset.univ.sup fun i => (-l i).toNat

def numerator (t : K) (l : Fin n → ℤ) : MvPolynomial (Fin n) K :=
  alt (C t) X fun i y => y ^ (l i + shift l).toNat

/-- Regard X_i as a single indeterminate over the coefficient ring. -/
def liftVar (i : Fin n) : MvPolynomial (Fin n) K →+* Polynomial (MvPolynomial (Fin n) K) :=
  eval₂Hom (Polynomial.C.comp C) fun k =>
    if k = i then Polynomial.X else Polynomial.C (X k)

def divide (p : Fin n × Fin n) (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  Polynomial.eval (X p.1)
    ((liftVar p.1 f).divByMonic (Polynomial.X - Polynomial.C (X p.2)))

def compute (t : K) (l : Fin n → ℤ) : MvPolynomial (Fin n) K :=
  (pairs n).toList.foldl (fun f p => divide p f) (numerator t l)

def v (t : K) (l : Fin n → ℤ) : K :=
  ∏ z ∈ Finset.univ.image l,
    ∏ j ∈ Finset.range (Finset.univ.filter fun i => l i = z).card,
      ∑ k ∈ Finset.range (j + 1), t ^ k

theorem main : ∀ {K : Type} [Field K] {n : ℕ} (t : K) (l : Fin n → ℤ),
    delta X * compute t l = numerator t l ∧
    ∀ x : Fin n → K, (∀ i, x i ≠ 0) → Function.Injective x → v t l ≠ 0 →
      eval x (compute t l) / (∏ i, x i) ^ shift l / v t l =
        alt t x (fun i y => y ^ l i) / delta x / v t l := by sorry

end
end OMA.S_mo_479825_c2
