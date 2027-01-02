-- corrects: mo-228713
import Mathlib

/-!
Two parametrizations for https://mathoverflow.net/questions/228713.
Write p for the cardinality of K. In (a) retain at least (1-ε)p doubling
edges. Give each connected component one arbitrary field value and interpolate.
In (b) choose at least (1-ε)p distinct starting points over E (which can be
K or its algebraic closure). Form the product of the coordinate ideals at
all distinct points of the three translates. Take its elements defined over
K in the prescribed degree range. Both constructions exhaust the solutions.
-/
namespace OMA.S_mo_228713_c2
open MvPolynomial

def edge {K : Type} [Field K] (s : Finset K) (x y : K) : Prop :=
  x ∈ s ∧ y = 2 * x

def scaleX {E : Type} [Field E] (a : E) (z : Fin 2 → E) : Fin 2 → E :=
  ![a * z 0, z 1]

def nodes {E : Type} [Field E] [DecidableEq E] (s : Finset (Fin 2 → E)) :=
  s ∪ s.image (scaleX 2) ∪ s.image (scaleX 4)

noncomputable def pointIdeal {E : Type} [Field E] (z : Fin 2 → E) :
    Ideal (MvPolynomial (Fin 2) E) :=
  Ideal.span (Set.range fun i => X i - C (z i))

theorem main : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
    (∀ f : Polynomial K, f.degree < (Fintype.card K : WithBot ℕ) →
      ((∃ s : Finset K, (1 - ε) * Fintype.card K ≤ (s.card : ℝ) ∧
        ∀ x ∈ s, f.eval (2 * x) = f.eval x) ↔
       ∃ t : Finset K, (1 - ε) * Fintype.card K ≤ (t.card : ℝ) ∧
        ∃ c : Quot (edge t) → K,
          f = Lagrange.interpolate Finset.univ id (fun x => c (Quot.mk _ x)))) ∧
    (∀ (E : Type) [Field E] [DecidableEq E] [Algebra K E]
       (F : MvPolynomial (Fin 2) K), F.totalDegree ^ 2 ≤ 2 * Fintype.card K →
       let G := MvPolynomial.map (algebraMap K E) F
       (∃ s : Finset (Fin 2 → E), (1 - ε) * Fintype.card K ≤ (s.card : ℝ) ∧
         ∀ z ∈ s, eval z G = 0 ∧ eval (scaleX 2 z) G = 0 ∧ eval (scaleX 4 z) G = 0) ↔
       ∃ s : Finset (Fin 2 → E), (1 - ε) * Fintype.card K ≤ (s.card : ℝ) ∧
         G ∈ ∏ z ∈ nodes s, pointIdeal z) := by sorry

end OMA.S_mo_228713_c2
