-- corrects: mo-235835
import Mathlib

/-!
# The augmentation filtration on a group ring

https://mathoverflow.net/questions/235835

For every group, both the truncated and the completed augmentation ideals
are invariant under all ring automorphisms, hence also under any Hopf
automorphisms. No continuity or preservation of the filtration is assumed.
The completion is the subring of compatible families under the canonical
quotient maps. Its distinguished subset is the inverse limit of the ideals
I / I^n, expressed by coordinatewise membership. Stage zero is the zero ring.
-/

namespace OMA.S_mo_235835_c2

noncomputable section

abbrev aug (G : Type) [Group G] := MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ)
abbrev augIdeal (G : Type) [Group G] := RingHom.ker (aug G)
abbrev Stage (G : Type) [Group G] (n : ℕ) := MonoidAlgebra ℚ G ⧸ augIdeal G ^ n

variable (G : Type) [Group G]

def transition {i j : ℕ} (h : i ≤ j) : Stage G j →+* Stage G i :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

def completion : Subring (∀ n, Stage G n) where
  carrier := {x | ∀ i j (h : i ≤ j), transition G h (x j) = x i}
  zero_mem' := by intro i j h; exact map_zero _
  one_mem' := by intro i j h; exact map_one _
  add_mem' := by
    intro x y hx hy i j h
    exact (map_add (transition G h) (x j) (y j)).trans (congrArg₂ (· + ·) (hx i j h) (hy i j h))
  mul_mem' := by
    intro x y hx hy i j h
    exact (map_mul (transition G h) (x j) (y j)).trans (congrArg₂ (· * ·) (hx i j h) (hy i j h))
  neg_mem' := by
    intro x hx i j h
    exact (map_neg (transition G h) (x j)).trans (congrArg Neg.neg (hx i j h))

abbrev stageIdeal (n : ℕ) := (augIdeal G).map (Ideal.Quotient.mk (augIdeal G ^ n))

def completedIdeal : Set (completion G) := {x | ∀ n, x.val n ∈ stageIdeal G n}

end

theorem main : ∀ (G : Type) [Group G],
    (∀ (n : ℕ) (f : Stage G n ≃+* Stage G n) (x : Stage G n),
      f x ∈ stageIdeal G n ↔ x ∈ stageIdeal G n) ∧
    (∀ (f : completion G ≃+* completion G) (x : completion G),
      f x ∈ completedIdeal G ↔ x ∈ completedIdeal G) := by sorry

end OMA.S_mo_235835_c2
