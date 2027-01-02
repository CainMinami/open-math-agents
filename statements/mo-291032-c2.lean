-- corrects: mo-291032
import Mathlib.Init

/-!
Hilbertian fields over a finite base, https://mathoverflow.net/questions/291032
Credit: @pankajarm
Background for the direct integral interpretation suggested by paul garrett.
In a finite counting-measure model the fibre projections act together as a
self-adjoint idempotent. Its kernel is exactly the orthogonal complement of
the sections. We use only the algebraic pairing, with zero laws and separation,
without asserting a historical translation or treating general measure spaces.
-/

namespace OMA.S_mo_291032_c2

variable {I H K : Type} [OfNat K 0] [Add K]

def total (B : H → H → K) (f g : I → H) : List I → K
  | [] => 0
  | i :: is => B (f i) (g i) + total B f g is

def project (P : I → H → H) (f : I → H) : I → H := fun i => P i (f i)

theorem main : ∀ (I H K : Type) [DecidableEq I] [OfNat H 0] [OfNat K 0] [Add K]
    (L : List I) (B : H → H → K) (P : I → H → H),
    L.Nodup → (∀ i, i ∈ L) → (∀ t : K, 0 + t = t ∧ t + 0 = t) →
    (∀ x, B 0 x = 0 ∧ B x 0 = 0) → (∀ x, (∀ y, B y x = 0) → x = 0) →
    (∀ i x, P i (P i x) = P i x) → (∀ i x y, B (P i x) y = B x (P i y)) →
    (∀ f, project P (project P f) = project P f) ∧
    (∀ f g, total B (project P f) g L = total B f (project P g) L) ∧
    (∀ g, (∀ f, project P f = f → total B f g L = 0) ↔ project P g = fun _ => 0) := by sorry

end OMA.S_mo_291032_c2
