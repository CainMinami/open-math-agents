-- corrects: opg-something-like-picard-for-1-forms
import Mathlib

/-!
# Something like Picard for 1-forms (Elsner)

Source: Open Problem Garden, "Something like Picard for 1-forms"; B. Elsner, Hyperelliptic action
integral, Ann. Inst. Fourier 49 (1999), p. 330, "A conjecture": "Let D* = U_1 ∪ ... ∪ U_n be an open
covering of the punctured unit-disk. Let f_j : U_j → ℂ, j = 1, ..., n, be schlicht (i.e.,
holomorphic and injective) such that df_j = df_k on each intersection U_j ∩ U_k. Then these
differentials glue together to a meromorphic 1-form on the unit-disk D."

**What was wrong.** The sets U_j were only asked to be open. This is the literal text of the source,
and it is false: cover the punctured disk by four families of small disjoint pieces and take
exp(1/z) plus a different constant on each piece. The derivative has an essential singularity at 0.
The earlier statement was refuted in this way.

**What changed.** Every U_j is connected. This is a repair of the printed conjecture, not its
literal text. It is the accepted reading: the article "Picard theorem" of Wikipedia states the
conjecture, with the same reference, for "a collection of open connected subsets of ℂ that cover the
punctured unit disk".

Notes.
* Only the values of f_j on U_j are used. The differential of f_j is f_j'(z) dz, so df_j = df_k on
  U_j ∩ U_k means that the two derivatives agree there.
* The glued form is g(z) dz with g = f_j' on U_j. It is holomorphic on the punctured disk, so it is
  meromorphic on D exactly when g is meromorphic at 0. `MeromorphicAt` does not depend on the value
  g(0).
* If the residue of g at 0 is zero, the connected case follows from Picard's theorem, as the sources
  say. The case of a nonzero residue is the open one; no answer was found.
-/

namespace OMA.S_opg_something_like_picard_for_1_forms_c2

/-- **Something like Picard for 1-forms.** Let finitely many connected open sets `U j` cover the
punctured unit disk exactly, with an injective holomorphic function on each, such that the
derivatives agree on the overlaps. Then the derivatives glue to a function meromorphic at `0`. -/
theorem main : ∀ (n : ℕ) (U : Fin n → Set ℂ) (f : Fin n → ℂ → ℂ),
    (∀ j, IsOpen (U j)) → (∀ j, IsConnected (U j)) →
    (⋃ j, U j) = Metric.ball (0 : ℂ) 1 \ {0} →
    (∀ j, DifferentiableOn ℂ (f j) (U j)) → (∀ j, Set.InjOn (f j) (U j)) →
    (∀ j k, ∀ z ∈ U j ∩ U k, deriv (f j) z = deriv (f k) z) →
      ∃ g : ℂ → ℂ, (∀ j, ∀ z ∈ U j, g z = deriv (f j) z) ∧ MeromorphicAt g 0 := by
  sorry

end OMA.S_opg_something_like_picard_for_1_forms_c2
