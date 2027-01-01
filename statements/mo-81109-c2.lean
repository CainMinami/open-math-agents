-- corrects: mo-81109
import Mathlib

/-!
MathOverflow 81109. An algebraic obstruction to simultaneous degeneration.
We use marked maximal cells, allowing non-simplicial cells and unused points.
The varieties are represented by their affine cones over ℂ. We take the
highest weight part of every homogeneous toric binomial, keeping both
terms in a tie. This gives a set-theoretic test, in the spirit of
Sturmfels, Gröbner bases of toric varieties (1991).
-/

namespace OMA.S_mo_81109_c2

abbrev Point := ℤ × ℤ
variable {n : ℕ} (A : Fin n → Point)

def area (a b c : Point) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

def hull (S : Finset (Fin n)) : Set (ℝ × ℝ) :=
  convexHull ℝ ((fun i => (((A i).1 : ℝ), ((A i).2 : ℝ))) '' (S : Set (Fin n)))

def Subdivision (T : Finset (Finset (Fin n))) : Prop :=
  Function.Injective A ∧ T.Nonempty ∧
  (∀ S ∈ T, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, 0 < area (A a) (A b) (A c)) ∧
  (⋃ S ∈ T, hull A S) = hull A Finset.univ ∧
  ∀ S ∈ T, ∀ U ∈ T, S ≠ U →
    hull A S ∩ hull A U = hull A (S ∩ U) ∧
    ∃ f : (ℝ × ℝ) →ₗ[ℝ] ℝ, ∃ r : ℝ,
      (∀ i ∈ S, f ((A i).1, (A i).2) ≤ r ∧ (f ((A i).1, (A i).2) = r ↔ i ∈ U)) ∧
      (∀ i ∈ U, r ≤ f ((A i).1, (A i).2) ∧ (f ((A i).1, (A i).2) = r ↔ i ∈ S))

def Regular (T : Finset (Finset (Fin n))) : Prop :=
  ∃ w : Fin n → ℝ, ∀ S ∈ T, ∃ p q r : ℝ, ∀ i,
    let h := p * (A i).1 + q * (A i).2 + r
    (i ∈ S → h = w i) ∧ (i ∉ S → h < w i)

def Relation (z : Fin n → ℤ) : Prop :=
  (∑ i, z i) = 0 ∧ (∑ i, z i * (A i).1) = 0 ∧ (∑ i, z i * (A i).2) = 0

noncomputable def term (z : Fin n → ℤ) : MvPolynomial (Fin n) ℂ :=
  ∏ i, MvPolynomial.X i ^ (z i).toNat

def weight (w : Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ i, (z i : ℝ) * w i

noncomputable def initial (w : Fin n → ℝ) (z : Fin n → ℤ) : MvPolynomial (Fin n) ℂ :=
  if 0 < weight w z then term z else
  if weight w z < 0 then -term (-z) else term z - term (-z)

def initialVariety (w : Fin n → ℝ) : Set (Fin n → ℂ) :=
  {x | ∀ z, Relation A z → MvPolynomial.eval x (initial w z) = 0}

def cellVariety (S : Finset (Fin n)) : Set (Fin n → ℂ) :=
  {x | (∀ i ∉ S, x i = 0) ∧ ∀ z, Relation A z → (∀ i ∉ S, z i = 0) →
    MvPolynomial.eval x (term z - term (-z)) = 0}

theorem main :
    ∀ (n : ℕ) (A : Fin n → Point) (T : Finset (Finset (Fin n))),
    Subdivision A T →
    (¬ Regular A T ↔ ¬ ∃ w, ∀ S ∈ T, cellVariety A S ⊆ initialVariety A w) := by sorry

end OMA.S_mo_81109_c2
