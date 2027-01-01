-- corrects: mo-160270
import Mathlib

/-!
# Number of rational curves on varieties over finite fields
https://mathoverflow.net/questions/160270

An exact finite exponential sum formula. Sieve out common nonunit factors
by inclusion-exclusion over their distinct divisibility loci on single forms.
Average over the dual of the span of the d-th powers to impose the equation.
For fixed field, degree and exponent, all bases and weights are independent
of n. The denominator test covers cases where the quotient is undefined.
-/
namespace OMA.S_mo_160270_c2
open Finset
open scoped BigOperators
noncomputable section

abbrev B (k : Type) [Field k] := MvPolynomial (Fin 2) k
abbrev Form (k : Type) (t : ℕ) := Fin (t+1) → k

def poly {k : Type} [Field k] {t : ℕ} (a : Form k t) : B k :=
  ∑ i, MvPolynomial.C (a i) * MvPolynomial.X (0 : Fin 2) ^ i.val *
    MvPolynomial.X (1 : Fin 2) ^ (t-i.val)

def M (k : Type) [Field k] [Fintype k] (m d t : ℕ) := by
  classical
  exact (univ : Finset (Fin m → Form k t)).filter fun x =>
    (∑ i, poly (x i) ^ d) = 0 ∧ ∀ p : B k, (∀ i, p ∣ poly (x i)) → IsUnit p

def loci (k : Type) [Field k] [Fintype k] (t : ℕ) : Finset (Finset (Form k t)) := by
  classical
  exact univ.filter fun D => ∃ p : B k, ¬ IsUnit p ∧ ∀ a, a ∈ D ↔ p ∣ poly a

def moment {A G : Type} [Fintype A] [AddCommGroup G] [Finite G]
    (v : A → G) (L : Finset (Finset A)) (m : ℕ) : ℂ := by
  classical
  exact ∑ S ∈ L.powerset, (-1 : ℂ) ^ S.card *
    (𝔼 χ : AddChar G ℂ, (∑ a : A, if ∀ D ∈ S, a ∈ D then χ (v a) else 0) ^ m)

abbrev V (k : Type) [Field k] (d t : ℕ) :=
  Submodule.span k (Set.range fun a : Form k t => poly a ^ d)

def powerVec {k : Type} [Field k] (d : ℕ) {t : ℕ} (a : Form k t) : V k d t :=
  ⟨poly a ^ d, Submodule.subset_span (Set.mem_range_self a)⟩

def E (k : Type) [Field k] [Fintype k] (m d t : ℕ) : ℂ := by
  letI : Module.Finite k (V k d t) := Module.Finite.span_of_finite k (Set.finite_range _)
  letI : Finite (V k d t) := Module.finite_of_finite k
  exact moment (powerVec d) (loci k t) m

theorem main : ∀ (k : Type) [Field k] [Fintype k] (n d r : ℕ), d < r →
    ((M k (n+1) d (r-d)).card = 0 ↔ E k (n+1) d (r-d) = 0) ∧
    (E k (n+1) d (r-d) ≠ 0 →
      ((M k (n+1) d r).card : ℂ) / (M k (n+1) d (r-d)).card =
        E k (n+1) d r / E k (n+1) d (r-d)) := by sorry

end
end OMA.S_mo_160270_c2
