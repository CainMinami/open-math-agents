-- corrects: mo-235107
import Mathlib

/-!
# Very stable vector bundles
https://mathoverflow.net/questions/235107

A sufficient condition in arbitrary rank is that the Hitchin map restricted
to the bundle have finite fibres. We work over a field of characteristic zero.
We allow *every* twisting line bundle, so in particular one takes the
transition functions of the canonical bundle in local frames of differentials.
All frames are on a common Zariski cover. The characteristic polynomials
are recorded in these frames, which detects equality of Hitchin invariants
without choosing bases of the spaces of global pluricanonical sections.
-/

namespace OMA.S_mo_235107_c2

open CategoryTheory AlgebraicGeometry

noncomputable section

abbrev Mat (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R

variable {X : Scheme.{0}} {I : Type} {r : ℕ}

def res {V U : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

def restrictMat {V U : X.Opens} (h : V ≤ U) :
    Mat r Γ(X, U) →+ Mat r Γ(X, V) :=
  (res h).toAddMonoidHom.mapMatrix

/-- Čech presentation of E and a twisting line L. The transitions from
frame j to frame i are given on each subopen of the overlap, compatibly
with restriction. The identity and cocycle laws give inverses by swapping i,j. -/
structure Frames (X : Scheme.{0}) (I : Type) (r : ℕ) where
  U : I → X.Opens
  cover : iSup U = ⊤
  inhabitedChart : ∀ i, Nonempty (U i)
  charZero : ∀ i, CharZero Γ(X, U i)
  g : ∀ i j, (V : X.Opens) → V ≤ U i → V ≤ U j → Mat r Γ(X, V)
  t : ∀ i j, (V : X.Opens) → V ≤ U i → V ≤ U j → Γ(X, V)
  g_res : ∀ i j V hi hj (W : X.Opens) (h : W ≤ V),
    restrictMat h (g i j V hi hj) = g i j W (h.trans hi) (h.trans hj)
  t_res : ∀ i j V hi hj (W : X.Opens) (h : W ≤ V),
    res h (t i j V hi hj) = t i j W (h.trans hi) (h.trans hj)
  g_id : ∀ i V hi, g i i V hi hi = 1
  t_id : ∀ i V hi, t i i V hi hi = 1
  g_mul : ∀ i j k V hi hj hk, g i j V hi hj * g j k V hj hk = g i k V hi hk
  t_mul : ∀ i j k V hi hj hk, t i j V hi hj * t j k V hj hk = t i k V hi hk

abbrev LocalMatrices (F : Frames X I r) := ∀ i, Mat r Γ(X, F.U i)

/-- Descent for a global morphism E → E ⊗ L. -/
def IsHiggsField (F : Frames X I r) (A : LocalMatrices F) : Prop :=
  ∀ i j V hi hj, restrictMat hi (A i) * F.g i j V hi hj =
    (F.t i j V hi hj • F.g i j V hi hj) * restrictMat hj (A j)

/-- Local representatives of the Hitchin map on the fixed bundle. -/
def hitchin (F : Frames X I r) (A : LocalMatrices F) :
    ∀ i, Polynomial Γ(X, F.U i) := fun i => (A i).charpoly

/-- In the chosen frames the r-fold twisted composite into E ⊗ L^r
has matrix (A i)^r. -/
def VeryStable (F : Frames X I r) : Prop :=
  ∀ A : LocalMatrices F, IsHiggsField F A → (∀ i, A i ^ r = 0) → A = 0

theorem main : ∀ {k : Type} [Field k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension 1 f] {I : Type} {r : ℕ} (_ : 0 < r)
    (F : Frames X I r),
    (∀ b, {A : LocalMatrices F | IsHiggsField F A ∧ hitchin F A = b}.Finite) →
    VeryStable F := by sorry

end
end OMA.S_mo_235107_c2
