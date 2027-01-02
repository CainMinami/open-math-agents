-- corrects: mo-278875
import Mathlib

/-! # Looking for root system in finite simple groups
Source: https://mathoverflow.net/questions/278875

We test the proposed representation on the (untwisted) type A family.
In dimension `d`, a root is `eᵢ - eⱼ`, so an unoriented axis is a two-element
support. Distinct axes are orthogonal exactly when their supports are disjoint.
The hypothesis on field size in dimension two excludes the nonsimple exceptions.

What was corrected (issue #347553): the question asks for axes represented by elements of order
q = p^l and then adds "I admit that maybe elements of order p can be used"; the original edition
required order exactly p^l, and (per the review) the merged disproof only uses that no element of PSL_2(F_4) has
order 4. This edition takes the asker's stated fallback: the representatives have order p.
Everything else (the family PSL_d(F_{p^l}), injectivity, and commuting exactly for orthogonal,
i.e. disjoint, axes) is unchanged.
-/
namespace OMA.S_mo_278875_c2

abbrev Axes (d : ℕ) := {a : Finset (Fin d) // a.card = 2}

theorem main : ∀ (p : ℕ) [Fact p.Prime] (l d : ℕ), 0 < l → 2 ≤ d →
    (d = 2 → 3 < p ^ l) →
    ∃ f : Axes d → Matrix.ProjectiveSpecialLinearGroup (Fin d) (GaloisField p l),
      Function.Injective f ∧ (∀ a, orderOf (f a) = p) ∧
      ∀ a b, a ≠ b → (Commute (f a) (f b) ↔ Disjoint a.val b.val) := by sorry

end OMA.S_mo_278875_c2
