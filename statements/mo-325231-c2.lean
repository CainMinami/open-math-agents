-- corrects: mo-325231
import Mathlib

/-!
https://mathoverflow.net/questions/325231

Use positive Clifford sign and Hermitian generators of complexified su(2),
orthonormal for tr(XY)/2. In an ordered orthonormal frame of the orthogonal
complement, c i j k = B([X_i,X_j],X_k). The alternating Cartan form gives
-1/12 times the full triple sum, hence -1/2 on increasing triples.
T denotes the represented generators (possibly differential operators).
The block expansion is universal in their associative algebra.
Starting with no generators or a single identity on ℂ, each doubling
adds two directions and tensors the spin space with ℂ², the empty/occupied
basis for one more exterior generator.
-/
namespace OMA.S_mo_325231_c2
open Matrix Complex
open scoped Kronecker
noncomputable section

def P : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

def cartan (i j k : Fin 3) : ℂ :=
  trace ((P i * P j - P j * P i) * P k) / 2

def kostant {d : ℕ} {S A : Type} [Fintype S] [Ring A] [Algebra ℂ A]
    (G : Fin d → Matrix S S ℂ) (c : Fin d → Fin d → Fin d → ℂ)
    (T : Fin d → A) : Matrix S S A :=
  Matrix.of fun a b =>
    (∑ i, G i a b • T i) -
    (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
      (c i j k / 2 * (G i * G j * G k) a b) • (1 : A) else 0)

def frame {J S : Type} [Fintype S] [DecidableEq S] (G : J → Matrix S S ℂ) : Prop :=
  (∀ i, G i * G i = 1) ∧ (∀ i j, i ≠ j → G i * G j + G j * G i = 0)

def extend {J S : Type} [DecidableEq S] (G : J → Matrix S S ℂ) :
    Option (Option J) → Matrix (Fin 2 × S) (Fin 2 × S) ℂ
  | none => P 0 ⊗ₖ (1 : Matrix S S ℂ)
  | some none => P 1 ⊗ₖ (1 : Matrix S S ℂ)
  | some (some i) => P 2 ⊗ₖ G i

theorem main :
    frame P ∧ cartan 0 1 2 = 2 * I ∧
    (∀ (A : Type) [Ring A] [Algebra ℂ A] (X Y Z : A),
      kostant P cartan ![X,Y,Z] =
        !![Z + 1, X - I • Y; X + I • Y, -Z + 1]) ∧
    (∀ (J S : Type) [Fintype S] [DecidableEq S] (G : J → Matrix S S ℂ),
      frame G → frame (extend G)) := by sorry

end
end OMA.S_mo_325231_c2
