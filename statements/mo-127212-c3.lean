-- corrects: mo-127212-c2
import Mathlib

/-!
MathOverflow 127212: https://mathoverflow.net/questions/127212/prime-ideals-in-polynomial-rings-over-integers

The residue-field steps of mo-127212-c2 are used to construct generators in the
original ring. Start from the zero ideal or an integer prime. At each polynomial
step, lift the extension of the preceding generators and one denominator-cleared
polynomial. Saturate by the single denominator. Stop the colon chain at its first
equal pair and project a finite generating set of the indicated syzygy module.
This gives generators in the original polynomial ring, including in characteristic
zero. The zero polynomial choice uses denominator one.

For a finite integral quotient, choose monic annihilators of the two coordinates.
Over each rational prime, factor the first annihilator, then factor a gcd in the
resulting finite extension field. The gcd uses the second annihilator and the
reductions of the given generators of the quotient ideal. Each listed pair gives
three explicit generators in the original ring. This works for every finite
quotient, hence also for the codimension-two finite free quotients in the question.
-/

namespace OMA.S_mo_127212_c3

open Polynomial
open scoped BigOperators

abbrev ZXY := Polynomial (Polynomial ℤ)

def Choice {K : Type} [Field K] (g : K[X]) : Prop :=
  g = 0 ∨ (g.Monic ∧ Irreducible g)

def powerColon {B : Type} [CommRing B] (J : Ideal B) (b : B) (n : ℕ) : Ideal B :=
  J.colon {b ^ n}

/-- The first coordinate is the coefficient of the power of the denominator. -/
def relationMap {B : Type} [CommRing B] (T : Finset B) (d : B) :
    (B × (↥T → B)) →ₗ[B] B where
  toFun v := d * v.1 - ∑ t : ↥T, v.2 t * (t : B)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' a v := by
    change d * (a * v.1) - (∑ t : ↥T, (a * v.2 t) * (t : B)) =
      a * (d * v.1 - ∑ t : ↥T, v.2 t * (t : B))
    rw [mul_sub, Finset.mul_sum]
    simp only [mul_left_comm d a, mul_assoc]

def ProjectedGenerators {B : Type} [CommRing B] (T : Finset B) (b : B)
    (U : Finset B) : Prop :=
  ∃ n : ℕ, powerColon (Ideal.span (↑T : Set B)) b n =
      powerColon (Ideal.span (↑T : Set B)) b (n + 1) ∧
    ∃ V : Finset (B × (↥T → B)),
      Submodule.span B (↑V : Set _) = (relationMap T (b ^ n)).ker ∧
      (↑U : Set B) = Prod.fst '' (↑V : Set (B × (↥T → B)))

def GenerateStep {A : Type} [CommRing A] (P : Ideal A) [P.IsPrime]
    (S : Finset A) (U : Finset A[X]) : Prop :=
  ∃ (g : P.ResidueField[X]) (a : A) (f : A[X]),
    Choice g ∧ a ∉ P ∧ (g = 0 → a = 1 ∧ f = 0) ∧
    f.map (algebraMap A P.ResidueField) = C (algebraMap A P.ResidueField a) * g ∧
    ∃ T : Finset A[X], (↑T : Set A[X]) = C '' (↑S : Set A) ∪ {f} ∧
      ProjectedGenerators T (C a) U

def PrimeGenerators (U : Finset ZXY) : Prop :=
  ∃ (p : ℤ), (p = 0 ∨ Irreducible p) ∧
    ∃ (_ : (Ideal.span ({p} : Set ℤ)).IsPrime) (S : Finset ℤ[X]),
      GenerateStep (Ideal.span ({p} : Set ℤ)) {p} S ∧
      ∃ (_ : (Ideal.span (↑S : Set ℤ[X])).IsPrime),
        GenerateStep (Ideal.span (↑S : Set ℤ[X])) S U

noncomputable def factorGcd {K : Type} [Field K] (G : K[X]) (fs : List K[X]) : K[X] :=
  by
    classical
    exact fs.foldl EuclideanDomain.gcd G

/-- The two monic polynomials give finite factor lists at each rational prime. -/
def ListedMaximal (fs : List ZXY) (F : ℤ[X]) (G : ZXY) (M : Ideal ZXY) : Prop :=
  ∃ (p : ℤ), Irreducible p ∧
    ∃ (_ : (Ideal.span ({p} : Set ℤ)).IsMaximal) (f : ℤ[X]),
      let P₀ := Ideal.span ({p} : Set ℤ)
      let fp := f.map (algebraMap ℤ P₀.ResidueField)
      fp.Monic ∧ Irreducible fp ∧ fp ∣ F.map (algebraMap ℤ P₀.ResidueField) ∧
      ∃ (_ : (Ideal.span ({C p, f} : Set ℤ[X])).IsMaximal) (g : ZXY),
        let P₁ := Ideal.span ({C p, f} : Set ℤ[X])
        let reduce := Polynomial.map (algebraMap ℤ[X] P₁.ResidueField)
        (reduce g).Monic ∧ Irreducible (reduce g) ∧
        reduce g ∣ factorGcd (reduce G) (fs.map reduce) ∧
        M = Ideal.span ({C (C p), C f, g} : Set ZXY)

theorem main :
    (∀ P : Ideal ZXY, P.IsPrime ↔
      ∃ U : Finset ZXY, PrimeGenerators U ∧ P = Ideal.span (↑U : Set ZXY)) ∧
    (∀ fs : List ZXY, let I := Ideal.span {f | f ∈ fs}
      Module.Finite ℤ (ZXY ⧸ I) →
      (∃ F : ℤ[X], ∃ G : ZXY, F.Monic ∧ G.Monic ∧ C F ∈ I ∧ G ∈ I) ∧
      ∀ (F : ℤ[X]) (G : ZXY), F.Monic → G.Monic → C F ∈ I → G ∈ I →
        ∀ M : Ideal ZXY, (I ≤ M ∧ M.IsMaximal) ↔ ListedMaximal fs F G M) := by sorry

end OMA.S_mo_127212_c3
