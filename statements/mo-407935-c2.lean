-- corrects: mo-407935
import Mathlib

/-!
Do smooth projective maps to ℙ¹ in positive characteristic have sections?, https://mathoverflow.net/questions/407935
Credit: @pankajarm
Constant families. For a field k, a k-scheme S with a k-point (e.g. S = ℙ¹_k) and any k-scheme F, the
projection S ×_k F → S has a section iff F has a k-point. With F = Spec K for a field K ⊇ k, the second
part shows F has a k-point iff k → K is surjective; so ℙ¹_K → ℙ¹_k has no section for K ≠ k (the asker's
example). S is a general k-scheme here; the ℙ¹ instance is not written out. Non-constant families over
algebraically closed k of characteristic p (the actual question) are not covered.
-/

namespace OMA.S_mo_407935_c2

open AlgebraicGeometry CategoryTheory Limits

theorem main : ∀ (k : Type) [Field k],
    (∀ (S F : Scheme) (sS : S ⟶ Spec (CommRingCat.of k)) (sF : F ⟶ Spec (CommRingCat.of k)),
      (∃ x : Spec (CommRingCat.of k) ⟶ S, x ≫ sS = 𝟙 _) →
      ((∃ σ : S ⟶ pullback sS sF, σ ≫ pullback.fst sS sF = 𝟙 S) ↔
        ∃ y : Spec (CommRingCat.of k) ⟶ F, y ≫ sF = 𝟙 _)) ∧
    (∀ (K : Type) [Field K] [Algebra k K],
      (∃ y : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of K),
        y ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = 𝟙 _) ↔
        Function.Surjective (algebraMap k K)) := by sorry

end OMA.S_mo_407935_c2
