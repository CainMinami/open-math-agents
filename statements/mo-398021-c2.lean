-- corrects: mo-398021
import Mathlib

/-!
# A local Handelman certificate for nonvanishing (MathOverflow 398021)

Take any known enclosing closed box. Cover it by finitely many open boxes
(intersections of strict coordinate cuts). Coverage uses only linear real
inequalities. On each patch certify either a violated defining inequality
or a choice of strict sign. The semiring consists of sums of products of
the cuts with nonnegative real weights. After fixing patches, branches and
product supports, coefficient matching is linear even in the unknown p.
The disjunction need not be convex. No connectedness or Archimedean
quadratic module assumption is needed.
-/

open MvPolynomial

namespace OMA.S_mo_398021_c2

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

def Cut {n : ℕ} (q : Poly n) : Prop :=
  ∃ (i : Fin n) (t : ℝ), q = X i - C t ∨ q = C t - X i

def patch {n : ℕ} (B : Finset (Poly n)) : Set (Fin n → ℝ) :=
  {x | ∀ q ∈ B, 0 < eval x q}

def Positive {n : ℕ} (B : Finset (Poly n)) (q : Poly n) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ q - C ε ∈
    Subsemiring.closure ((B : Set (Poly n)) ∪ {r | ∃ a : ℝ, 0 ≤ a ∧ r = C a})

theorem main : ∀ (n m : ℕ) (g : Fin m → Poly n) (p : Poly n)
    (l u : Fin n → ℝ),
    {x | ∀ i, 0 ≤ eval x (g i)} ⊆ Set.Icc l u →
    ((∀ x : Fin n → ℝ, (∀ i, 0 ≤ eval x (g i)) → eval x p ≠ 0) ↔
      ∃ cover : Finset (Finset (Poly n)),
        (∀ x ∈ Set.Icc l u, ∃ B ∈ cover, x ∈ patch B) ∧
        ∀ B ∈ cover, (∀ q ∈ B, Cut q) ∧
          ((∃ i, Positive B (-g i)) ∨ Positive B p ∨ Positive B (-p))) := by
  sorry

end OMA.S_mo_398021_c2
