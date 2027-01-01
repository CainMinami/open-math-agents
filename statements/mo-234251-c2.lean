-- corrects: mo-234251
import Mathlib

/-!
# Metric analogues of bounded variation

https://mathoverflow.net/questions/234251

We address both metric revisions. In EDIT the outer supremum allows
ε equal to the diameter of the entire interval. In EDIT II we give
Willie Wong's square example, uniformly over all ways of breaking ties.
A surjective label map encodes a finite partition by its nonempty fibers.
-/

namespace OMA.S_mo_234251_c2

abbrev I := Set.Icc (0 : ℝ) 1
abbrev Square := I × I

/-- Euclidean distance on the square. -/
noncomputable def euclid (p q : Square) : ℝ :=
  Real.sqrt (((p.1 : ℝ) - q.1)^2 + ((p.2 : ℝ) - q.2)^2)

def diameterPartition {n : ℕ} (c : I → Fin n) (ε : ℝ) : Prop :=
  Function.Surjective c ∧ ∀ x y, c x = c y → dist x y ≤ ε

def voronoi {X : Type} {n : ℕ} (d : X → X → ℝ) (s : Fin n → X)
    (c : X → Fin n) : Prop :=
  Function.Injective s ∧ Function.Surjective c ∧ ∀ x j, d x (s (c x)) ≤ d x (s j)

noncomputable def variation {X : Type} {n : ℕ} (f : X → ℝ) (c : X → Fin n) : ℝ :=
  ∑ i, (sSup (f '' {x | c x = i}) - sInf (f '' {x | c x = i}))

/-- Classical BV of the identity, failure of EDIT on the interval, and
failure of EDIT II even for a 1-Lipschitz projection on the square.
For each positive n the chosen sites yield variation exactly n. -/
theorem main :
    BoundedVariationOn (fun x : ℝ => x) I ∧
    (∀ V : ℝ, ∃ (ε : ℝ) (n : ℕ) (c : I → Fin n),
      0 < ε ∧ 0 < n ∧ diameterPartition c ε ∧ V < variation (fun x => x.val) c) ∧
    (∀ p q : Square, |(p.1 : ℝ) - q.1| ≤ euclid p q) ∧
    (∀ n : ℕ, 0 < n → ∃ s : Fin n → Square,
      (∃ c, voronoi euclid s c) ∧
      ∀ c, voronoi euclid s c → variation (fun p => p.1.val) c = (n : ℝ)) := by
  sorry

end OMA.S_mo_234251_c2
