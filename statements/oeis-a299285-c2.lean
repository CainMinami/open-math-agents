-- corrects: oeis-a299285
import Mathlib

/-
Adapted and reorganized from the-omega-institute/trureturing
https://github.com/the-omega-institute/trureturing/tree/687878cf845802aba2692eeb304cb960d1306431
D5/S3/StatisticalMechanics/TeaCoordinationSequence.lean
Apache License 2.0. OEIS A299285, Barker's formulas in Spezia's closed form.
-/
noncomputable section
namespace OMA.S_oeis_a299285_c2

def teaAdj (u v : ℤ × ℤ × ℤ) : Prop :=
  (u.2.2 = v.2.2 ∧
    ((v.1 = u.1 + 1 ∧ v.2.1 = u.2.1) ∨
     (u.1 = v.1 + 1 ∧ u.2.1 = v.2.1) ∨
     (v.1 = u.1 ∧ v.2.1 = u.2.1 + 1) ∨
     (u.1 = v.1 ∧ u.2.1 = v.2.1 + 1) ∨
     (v.1 = u.1 + 1 ∧ u.2.1 = v.2.1 + 1) ∨
     (u.1 = v.1 + 1 ∧ v.2.1 = u.2.1 + 1))) ∨
  (v.2.2 = u.2.2 + 1 ∧
    ((v.1 = u.1 ∧ v.2.1 = u.2.1) ∨
     (u.2.2 % 4 = 0 ∧
       ((v.1 = u.1 + 1 ∧ v.2.1 = u.2.1) ∨
        (v.1 = u.1 ∧ v.2.1 = u.2.1 + 1))) ∨
     (u.2.2 % 4 = 2 ∧
       ((v.1 = u.1 - 1 ∧ v.2.1 = u.2.1) ∨
        (v.1 = u.1 ∧ v.2.1 = u.2.1 - 1))))) ∨
  (u.2.2 = v.2.2 + 1 ∧
    ((u.1 = v.1 ∧ u.2.1 = v.2.1) ∨
     (v.2.2 % 4 = 0 ∧
       ((u.1 = v.1 + 1 ∧ u.2.1 = v.2.1) ∨
        (u.1 = v.1 ∧ u.2.1 = v.2.1 + 1))) ∨
     (v.2.2 % 4 = 2 ∧
       ((u.1 = v.1 - 1 ∧ u.2.1 = v.2.1) ∨
        (u.1 = v.1 ∧ u.2.1 = v.2.1 - 1)))))

/-- The triangular layers and tetrahedral or prismatic slabs of the tea tiling. -/
def teaGraph : SimpleGraph (ℤ × ℤ × ℤ) where
  Adj := teaAdj
  symm := ⟨by
    intro u v h
    rcases h with ⟨hk, h⟩ | h | h
    · left
      refine ⟨hk.symm, ?_⟩
      rcases h with h | h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, h⟩ | h | h
    · rcases h with h | h | h | h | h | h <;> omega
    · omega
    · omega⟩

/-- Vertices at graph distance exactly n from the representative origin. -/
def shell (n : ℕ) : ℕ := Set.ncard {v | teaGraph.dist (0, 0, 0) v = n}

theorem main : ∀ n : ℕ, 0 < n →
  (n % 4 = 0 → 8 * shell n = 63 * n ^ 2 + 16) ∧
  (n % 4 = 1 → 8 * shell n = 63 * n ^ 2 + 17) ∧
  (n % 4 = 2 → 8 * shell n = 63 * n ^ 2 + 12) ∧
  (n % 4 = 3 → 8 * shell n = 63 * n ^ 2 + 17) := by sorry

end OMA.S_oeis_a299285_c2
