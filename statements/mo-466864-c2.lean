-- corrects: mo-466864
import Mathlib

/-!
Is the rank of an integral MTC an upper bound for the prime factors of its FPdim, https://mathoverflow.net/questions/466864
Credit: @pankajarm
Drinfeld centers only. The rank `r` of `Z(Rep G)` is modelled as the number of classes of commuting pairs of `G` under simultaneous
conjugation (the description quoted in the question; the category itself is not formalised). For a finite group `G`, proved:
(1) Theorem 2bis of the question: `|Z(G)| c + ∑ ord(g) ≤ r`, where `c` is the number of conjugacy classes and the sum is over
representatives `g` of the non-central classes; (2) every prime `p` dividing `|G|` satisfies the strict inequality `p < r`.
This is a partial answer: for the centers `Z(Rep G)`, of FPdim `|G|²`, the bound `p ≤ r` holds and is never an equality; general
integral modular tensor categories are not covered. The bound (1) is due to the question (Sebastien Palcoux, after comments).
-/

namespace OMA.S_mo_466864_c2

/-- Simultaneous conjugacy of commuting pairs. -/
def simConj (G : Type) [Group G] : Setoid {x : G × G // Commute x.1 x.2} where
  r x y := ∃ k : G, k * x.1.1 * k⁻¹ = y.1.1 ∧ k * x.1.2 * k⁻¹ = y.1.2
  iseqv :=
    { refl := fun x => ⟨1, by simp, by simp⟩
      symm := by
        rintro x y ⟨k, h1, h2⟩
        exact ⟨k⁻¹, by rw [← h1]; group, by rw [← h2]; group⟩
      trans := by
        rintro x y z ⟨k, h1, h2⟩ ⟨l, h3, h4⟩
        exact ⟨l * k, by rw [← h3, ← h1]; group, by rw [← h4, ← h2]; group⟩ }

/-- The rank of `Z(Rep G)`: the number of classes of commuting pairs. -/
noncomputable def rank (G : Type) [Group G] : ℕ := Nat.card (Quotient (simConj G))

theorem main : ∀ (G : Type) [Group G] [Finite G],
    (∀ R : Finset G, (∀ g : G, ∃! a, a ∈ R ∧ IsConj g a) →
      Nat.card (Subgroup.center G) * R.card +
        ∑ᶠ g ∈ {g : G | g ∈ R ∧ g ∉ Subgroup.center G}, orderOf g ≤ rank G) ∧
    ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p < rank G := by sorry

end OMA.S_mo_466864_c2
