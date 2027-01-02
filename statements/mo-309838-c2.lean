-- corrects: mo-309838
import Mathlib

/-!
https://mathoverflow.net/questions/309838
For the combined transformations to describe orbits, H must respect K-orbits
(as happens when H normalizes the image of K). We only need this weaker
compatibility. The formula eliminates all independent local group elements.
-/
namespace OMA.S_mo_309838_c2

abbrev Colors (K Y : Type) [Group K] [MulAction K Y] :=
  Quotient (MulAction.orbitRel K Y)

/-- Global recoloring on local color classes. -/
def recolor {H K Y : Type} [Group H] [Group K] [MulAction H Y] [MulAction K Y]
    (compat : ∀ (h : H) (a b : Y), MulAction.orbitRel K Y a b →
      MulAction.orbitRel K Y (h • a) (h • b)) (h : H) :
    Colors K Y → Colors K Y :=
  Quotient.map (fun y => h • y) (compat h)

/-- The left side counts classes of actual Y-valued functions under the
combined transformations. The right side counts constrained colorings
using just the local orbit palette and the two global groups. -/
theorem main : ∀ (G H K X Y : Type) [Group G] [Group H] [Group K]
    [MulAction G X] [MulAction H Y] [MulAction K Y]
    [Fintype G] [Fintype H] [Finite K] [Finite X] [Finite Y]
    (compat : ∀ (h : H) (a b : Y), MulAction.orbitRel K Y a b →
      MulAction.orbitRel K Y (h • a) (h • b)),
    ∃ R : Setoid (X → Y),
      (∀ f t, R f t ↔ ∃ (g : G) (h : H) (k : X → K),
        ∀ x, t x = k x • (h • f (g⁻¹ • x))) ∧
      Nat.card (Quotient R) * Fintype.card (G × H) =
        ∑ p : G × H, Nat.card {c : X → Colors K Y //
          ∀ x, recolor compat p.2 (c (p.1⁻¹ • x)) = c x} := by sorry

end OMA.S_mo_309838_c2
