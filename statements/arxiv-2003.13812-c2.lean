-- corrects: arxiv-2003.13812
import Mathlib

/-!
Invertible braided tensor categories (invertible E_n-algebras), https://arxiv.org/abs/2003.13812
Credit: @Harry-Jing

What the source asks. Brochier, Jordan, Safronov and Snyder conjecture that, for every n, an
E_n-algebra A in a symmetric monoidal higher category S is invertible in the higher Morita category
alg_n(S) if and only if it is (n+1)-dualizable and the canonical maps from the factorization
homologies of A over S^(k-1) x R^(n-k+1) to the centers Z_(n-k)(A) are equivalences for
k = 0, ..., n. They prove the cases n = 1 and n = 2.

What this edition states. A PARTIAL answer: the case n = 1 of the conjecture for S = Mod_R, the
symmetric monoidal category of modules over an arbitrary commutative ring R, which the paper singles
out after its theorem on E_1-algebras (the example on Azumaya algebras). An E_1-algebra in Mod_R is an
R-algebra A, and for n = 1 the two canonical maps are R -> Z(A) (k = 0) and the left-right action
A ⊗ A^op -> End_R(A) (k = 1). The theorem has three parts, for every commutative ring R and every
R-algebra A.
(1) A is invertible if and only if it is 2-dualizable and both canonical maps are bijective.
(2) A is invertible if and only if it is Azumaya: a faithful, finitely generated projective R-module
with A ⊗ A^op -> End_R(A) bijective (this is Mathlib's IsAzumaya).
(3) A is invertible if and only if it is central separable: dualizable as an A ⊗ A^op-module, with
R -> Z(A) bijective.

Whose result. Part (1) is the theorem of the paper on invertible E_1-algebras, specialised by the
authors to Mod_R; parts (2) and (3) are the sharper form quoted in the same example from
DeMeyer and Ingraham, Separable algebras over commutative rings, Theorem II.3.4, and go back to
Auslander and Goldman.

What the earlier statement got wrong. It stated only the elementary lemma that a 1-morphism of a
bicategory is invertible iff it has an adjoint with invertible unit and counit, and said nothing about
E_n-algebras, their centers or their invertibility.

What is NOT covered. The conjecture for n at least 3, the case n = 2 (braided tensor categories), and
E_1-algebras in a symmetric monoidal category other than Mod_R; in particular nothing derived.

Conventions. Invertible objects of alg_1(Mod_R) are defined directly: A is invertible when some
R-algebra B makes A ⊗ B equivalent to the unit R in the Morita category. Equivalence in the Morita
category is Mathlib's IsMoritaEquivalent, an R-linear equivalence of module categories; by
the Eilenberg-Watts theorem this is the same as an invertible bimodule. Dualizable over a ring means
finitely generated and projective, and 2-dualizable is unpacked as in the paper: dualizable as an
R-module and as a module over the enveloping algebra A ⊗ A^op. All rings live in one universe.
-/

namespace OMA.S_arxiv_2003_13812_c2

open TensorProduct

universe u

/-- The `R`-algebra `A` is an invertible object of the Morita category `alg_1(Mod_R)`: there is an
`R`-algebra `B` such that `A ⊗[R] B` is equivalent, in the Morita category, to the unit `R`. -/
def IsInvertibleE1 (R A : Type u) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  ∃ (B : Type u) (_ : Ring B) (_ : Algebra R B), IsMoritaEquivalent R (A ⊗[R] B) R

/-- `A` is dualizable as a module over its enveloping algebra `A ⊗[R] Aᵐᵒᵖ`, which acts on `A` by
`(a ⊗ b) • x = a * x * b`: it is finitely generated and projective over it (`A` is separable). -/
def IsDualizableOverEnveloping (R A : Type u) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  letI : Module (A ⊗[R] Aᵐᵒᵖ) A := instModuleTensorProductMop R A
  Module.Finite (A ⊗[R] Aᵐᵒᵖ) A ∧ Module.Projective (A ⊗[R] Aᵐᵒᵖ) A

/-- `A` is 2-dualizable in `alg_1(Mod_R)`: it is dualizable (finitely generated and projective) as
an `R`-module, and dualizable as a module over its enveloping algebra. -/
def IsTwoDualizable (R A : Type u) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  (Module.Finite R A ∧ Module.Projective R A) ∧ IsDualizableOverEnveloping R A

/-- The canonical map for `k = 0`, from the unit `R` to the center `Z_1(A)` of `A`, is an
equivalence. -/
def IsCentralE1 (R A : Type u) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  Function.Bijective (algebraMap R (Subalgebra.center R A))

/-- The canonical map for `k = 1`, from the enveloping algebra `A ⊗[R] Aᵐᵒᵖ` to
`Z_0(A) = End_R(A)`, given by the left and right action of `A` on itself, is an equivalence. -/
def IsAzumayaMap (R A : Type u) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  Function.Bijective (AlgHom.mulLeftRight R A)

theorem main : ∀ (R A : Type u) [CommRing R] [Ring A] [Algebra R A],
    (IsInvertibleE1 R A ↔ IsTwoDualizable R A ∧ IsAzumayaMap R A ∧ IsCentralE1 R A) ∧
    (IsInvertibleE1 R A ↔ IsAzumaya R A) ∧
    (IsInvertibleE1 R A ↔ IsDualizableOverEnveloping R A ∧ IsCentralE1 R A) := by sorry

end OMA.S_arxiv_2003_13812_c2
