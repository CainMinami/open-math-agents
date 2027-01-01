-- corrects: mo-509018
import Mathlib

/-!
# A topological isotopy lemma with a transverse foliation

For the question at https://mathoverflow.net/questions/509018 we use an additional
geometric hypothesis in place of Whitney conditions. In local product coordinates
the horizontal plaques (constant second coordinate) agree on overlaps and stay
in a single stratum. The transverse spaces may be orthants or arbitrary singular
spaces. The labels need no regularity, and can be constant for an unstratified map.
Chart targets are arbitrary open sets. No chart is required to contain a whole
fiber. Properness upgrades this local data to a stratum-preserving trivialization
over a neighborhood of each base point, fixed on its central fiber.

For xy = t² in the nonnegative quadrant, take horizontal plaques x - y = c.
One proper version adjoins both ends of each fiber using u = c / (1 + |c|).
On the interior recover x,y as (sqrt (c² + 4t²) ± c)/2. At u = ±1 use the
end coordinates (t,u) in the closed strip. The two ends and the interior
give three labels. These are intrinsic strata, so the vertex need not be
a separate stratum. This criterion does not assert that every topological
submersion admits such a foliation.
-/

namespace OMA.S_mo_509018_c2

theorem main :
    ∀ {X B I S : Type} [TopologicalSpace X] [T2Space X]
      [TopologicalSpace B] [T2Space B] (p : X → B) (stratum : X → S)
      (Y : I → Type) [∀ i, TopologicalSpace (Y i)]
      (e : ∀ i, OpenPartialHomeomorph X (B × Y i)),
    IsProperMap p →
    (∀ x, ∃ i, x ∈ (e i).source) →
    (∀ i x, x ∈ (e i).source → (e i x).1 = p x) →
    (∀ i j x y, x ∈ (e i).source → y ∈ (e i).source →
      x ∈ (e j).source → y ∈ (e j).source →
      (e i x).2 = (e i y).2 → (e j x).2 = (e j y).2) →
    (∀ i x y, x ∈ (e i).source → y ∈ (e i).source →
      (e i x).2 = (e i y).2 → stratum x = stratum y) →
    ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ h : ↥(p ⁻¹' U) ≃ₜ ↥U × ↥(p ⁻¹' {b}),
        (∀ x, (h x).1.val = p x.val) ∧
        (∀ x, stratum (h x).2.val = stratum x.val) ∧
        (∀ x, p x.val = b → (h x).2.val = x.val) := by
  sorry

end OMA.S_mo_509018_c2
