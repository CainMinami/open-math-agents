-- corrects: mo-204232
import Mathlib.Algebra.Field.Basic

/-!
Do copairings provide dualities in derived categories? https://mathoverflow.net/questions/204232
Credit: @pankajarm
The earlier statement treats vector spaces, while the question asks about chain complexes.
Take both complexes to be K → K², t ↦ (t,0), in degrees 1 and 0. Degree-zero tensors are
2-by-2 arrays, with boundaries the sum of a first row and a first column. Strict contraction
images can change even from zero to nonzero within one class. On H₀ (second coordinate),
either contraction detects the class and for nonzero classes the pairing of inverse coefficient
gives both inverse identities. This is a coordinate example, not a general categorical construction.
-/

namespace OMA.S_mo_204232_c2

abbrev Tensor (K : Type) := (K × K) × (K × K)

variable {K : Type} [Field K]

def homologous (A B : Tensor K) : Prop :=
  ∃ u v w z : K, A = ((B.1.1 + u + w, B.1.2 + v), (B.2.1 + z, B.2.2))

def sharp (A : Tensor K) (s t : K) : K × K :=
  (s * A.1.1 + t * A.2.1, s * A.1.2 + t * A.2.2)

def flat (A : Tensor K) (s t : K) : K × K :=
  (s * A.1.1 + t * A.1.2, s * A.2.1 + t * A.2.2)

def onSharp (A : Tensor K) (t : K) := (sharp A 0 t).2
def onFlat (A : Tensor K) (t : K) := (flat A 0 t).2

theorem main : ∀ (K : Type) [Field K],
  (∃ A B : Tensor K, homologous A B ∧
    (∀ s t, sharp A s t = (0,0)) ∧ (∃ s t, sharp B s t ≠ (0,0))) ∧
  (∀ A B : Tensor K, (homologous A B ↔ onSharp A = onSharp B) ∧
    (homologous A B ↔ onFlat A = onFlat B)) ∧
  (∀ A : Tensor K, A.2.2 ≠ 0 →
    ∃ e : K, ∀ x : K, onSharp A (x * e) = x ∧ onFlat A (e * x) = x ∧
      onSharp A x * e = x ∧ e * onFlat A x = x) := by sorry

end OMA.S_mo_204232_c2
