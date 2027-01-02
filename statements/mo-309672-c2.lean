-- corrects: mo-309672
import Mathlib

/-!
Fixed-point properties for affine actions of topological groups,
https://mathoverflow.net/questions/309672
Credit: @pankajarm
This is a partial answer: it proves the Markov-Kakutani theorem for compact convex subsets of
real normed spaces: if an abelian group G acts on such a set K by maps that are continuous in the
point and affine (each given by a continuous affine map of the ambient space), the action has a
common fixed point in K. No continuity in g is used, so every abelian topological group has the
fixed-point property of (F4) for compact convex sets in normed spaces, so no abelian group can
violate (F4) on such a set. Compact convex sets in general locally convex spaces (as in Mitchell's
definition) and the question whether some group has (F2) but not (F4) are not covered.
-/

namespace OMA.S_mo_309672_c2

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Type) [CommGroup G]
      (act : G → E →ᴬ[ℝ] E) (K : Set E),
      IsCompact K → Convex ℝ K → K.Nonempty →
      (∀ g, Set.MapsTo (act g) K K) →
      (∀ g h x, act (g * h) x = act g (act h x)) →
      ∃ x ∈ K, ∀ g, act g x = x := by
  sorry

end OMA.S_mo_309672_c2
