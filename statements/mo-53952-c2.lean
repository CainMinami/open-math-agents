-- corrects: mo-53952
import Mathlib
namespace OMA.S_mo_53952_c2
open MvPolynomial Cardinal

/-!
For infinitely many variables with #K ≤ #σ, the maximal spectrum consists of
relation ideals of tuples generating a field as a K-algebra. The target fields
have size at most #σ. Every proper extension within this bound occurs, and
K(t) supplies a non-point ideal for every such σ.

https://mathoverflow.net/questions/53952
-/

theorem main : ∀ (K σ : Type) [Field K] [IsAlgClosed K] [Infinite σ]
    (_ : #K ≤ #σ),
    (∀ I : Ideal (MvPolynomial σ K), I.IsMaximal ↔
      ∃ (L : Type) (_ : Field L) (f : K →+* L) (x : σ → L),
        #L ≤ #σ ∧ Function.Surjective (eval₂Hom f x) ∧ I = RingHom.ker (eval₂Hom f x)) ∧
    (∀ (L : Type) [Field L] (f : K →+* L), #L ≤ #σ →
      ¬ Function.Surjective f →
      ∃ x : σ → L, Function.Surjective (eval₂Hom f x) ∧
        (RingHom.ker (eval₂Hom f x)).IsMaximal ∧
        ∀ a : σ → K, RingHom.ker (eval₂Hom f x) ≠ RingHom.ker (eval a)) ∧
    (∃ I : Ideal (MvPolynomial σ K), I.IsMaximal ∧
      ∀ a : σ → K, I ≠ RingHom.ker (eval a)) := by sorry

end OMA.S_mo_53952_c2
