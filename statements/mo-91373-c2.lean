-- corrects: mo-91373
import Mathlib

/-!
MathOverflow 91373. Each graph is its set of unordered two-element edges.
The first criterion reduces arbitrary families to disjoint representatives for
intersections over partition classes. The second gives a sufficient condition
using vertex covers alone. If there are n classes, no set of fewer than 2n - 1
vertices should cover the common edges of any class.
-/

namespace OMA.S_mo_91373_c2

def Represents {ι V : Type} (G : ι → Set (Finset V)) : Prop :=
  ∃ f : ι → Finset V, (∀ i, f i ∈ G i) ∧
    ∀ i j, f i = f j ∨ Disjoint (f i) (f j)

theorem main : ∀ (ι V : Type) (G : ι → Set (Finset V)),
    (∀ i, ∀ e ∈ G i, e.card = 2) →
    (Represents G ↔ ∃ r : Setoid ι, ∃ g : Quotient r → Finset V,
      (∀ i, g (Quotient.mk r i) ∈ G i) ∧
      Pairwise (fun a b => Disjoint (g a) (g b))) ∧
    (∀ (r : Setoid ι) [Fintype (Quotient r)],
      (∀ a : Quotient r, ∀ S : Finset V, S.card ≤ 2 * (Fintype.card (Quotient r) - 1) →
        ∃ e : Finset V, Disjoint e S ∧ ∀ i, Quotient.mk r i = a → e ∈ G i) →
      Represents G) := by sorry

end OMA.S_mo_91373_c2
