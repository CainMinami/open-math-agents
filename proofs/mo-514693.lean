import OMAStatements.S_mo_514693
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma

/-!
# A positive Hermitian matrix over Laurent polynomials in five variables that is not C*C

MathOverflow question 514693 (asked by Ruser; OriRune is credited in the statement file) asks whether an invertible
Hermitian matrix G of size s ≥ 2 over the complex Laurent polynomials in d variables, positive definite at every point of
the torus, must be C*C with C invertible over the same ring. The statement says yes for every d ≥ 1 and s ≥ 2. This file
refutes it by one matrix with d = 5 and s = 8. It says nothing about other values of d and s.

The matrix. From the scalar 1/z₁ and matrices of sizes 2 and 4 that use the variables in turn, one gets blocks A and B of
size four with B*B = 2 + A*A. With J = diag(1, 1, -1) in blocks of size four, V the block column with entries 1, A, B and
Y the matrix with block rows (-A*, B*), (1, 0), (0, 1), put G = Y*JY. The block matrix (Y, V) is invertible and carries J
to diag(G, -1), so G is invertible, and B*B = 2 + A*A makes it positive definite on the torus.

The proof. If G = C*C, then U = (YC⁻¹, V) satisfies U*JU = J and has B as its bottom right block. The variables are
removed one at a time, by passing to finite matrices of Fourier coefficients on a window of modes.
1. Variable 5: U gives a Hermitian matrix H, invertible over the Laurent polynomials in four variables, which after adding
   constant blocks is joined to an explicit Hermitian family K4 by a path of invertible Hermitian matrices.
2. Variable 4: the cut of H is joined to one explicit block. Since the inverse of H is again a Laurent matrix, there is a block X
   such that, after adding constant blocks, this explicit block together with two copies of X is joined to a Laurent
   unit M in three variables by a path of invertible matrices.
3. Variables 3 and 2: after adding constant blocks, M leads to a stably constant Hermitian matrix, and then the scalar z₁
   together with two copies of some block W is joined to a constant through invertible matrices.
4. Variable 1: the same finite Fourier approximation is used for both copies of W. The path gives idempotents of equal
   rank at its two ends. But at equal total size the two copies of W contribute an even number and z₁ contributes one more
   than a scalar constant, so the two ranks have different parity.
Steps 1 to 3 use that the image of an idempotent Laurent matrix becomes free after adding a free module. This is proved in
Lau.Split.

In the file, the steps are propositions in the namespace Lau (Dictionary to ModelCuts). Lau.refutation_of derives the result
from them, and each one is proved as Lau.Pf<Name>.main, except Splitting (Lau.Split.splitting) and NegativeWindow
(Lau.Neg.negativeWindow).

CREDIT
Proof, outline and Lean text by GPT-6.3 Astra; question chosen, steps checked, file assembled and small corrections made by
Claude Opus 5.6.
-/

section
noncomputable section
namespace Lau
open OMA.S_mo_514693 Matrix

abbrev Torus (d : ℕ) := Fin d → Circle
abbrev Sq (ι : Type) := Matrix ι ι ℂ
abbrev Fam (d : ℕ) (ι : Type) := Torus d → Sq ι

variable {d : ℕ} {ι κ X : Type}

def adj (A : Matrix ι κ (Laurent d)) : Matrix κ ι (Laurent d) :=
  fun i j => starLaurent (A j i)

def point (z : Torus d) : Fin d → ℂ := fun i => z i

def ev (A : Matrix ι κ (Laurent d)) (z : Torus d) : Matrix ι κ ℂ :=
  A.map (evalLaurent (point z))

def IsLaurent (F : Torus d → Matrix ι κ ℂ) : Prop :=
  ∃ A : Matrix ι κ (Laurent d), ev A = F

def append (z : Torus d) (w : Circle) : Torus (d+1) :=
  Fin.snoc (α := fun _ => Circle) z w

def slice {Y : Type} (f : Torus (d+1) → Y) (z : Torus d) (w : Circle) : Y :=
  f (append z w)

def diagSum {R : Type} [Zero R] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  fromBlocks A 0 0 B

def plusF (f : X → Sq ι) (g : X → Sq κ) (x : X) : Sq (ι ⊕ κ) :=
  diagSum (f x) (g x)

def twice (f : X → Sq ι) (g : X → Sq κ) := plusF (plusF f g) g

def renameF (e : ι ≃ κ) (f : X → Sq ι) (x : X) : Sq κ :=
  (f x).submatrix e.symm e.symm

def trivialF (d : ℕ) : Fam d (Fin 1) := fun _ => 1

inductive Kind where
  | odd
  | even

section Paths
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Good (k : Kind) (A : Sq ι) : Prop :=
  IsUnit A ∧ (k = .even → A.IsHermitian)

def Valid [TopologicalSpace X] (k : Kind) (f : X → Sq ι) : Prop :=
  Continuous f ∧ ∀ x, Good k (f x)

def Connects [TopologicalSpace X] (k : Kind) (f g : X → Sq ι)
    (p : unitInterval × X → Sq ι) : Prop :=
  Valid k p ∧ (∀ x, p (0, x) = f x) ∧ (∀ x, p (1, x) = g x)

def Stabilized (k : Kind) (f : X → Sq ι) (g : X → Sq κ)
    [TopologicalSpace X]
    (test : ∀ {n : ℕ}, (unitInterval × X → Sq (ι ⊕ Fin n)) → Prop) : Prop :=
  ∃ (n l : ℕ) (A : Sq (Fin n)) (B : Sq (Fin l)) (e : (κ ⊕ Fin l) ≃ (ι ⊕ Fin n))
    (p : unitInterval × X → Sq (ι ⊕ Fin n)),
    Good k A ∧ Good k B ∧
    Connects k (plusF f (fun _ => A)) (renameF e (plusF g (fun _ => B))) p ∧ test p

def Stable [TopologicalSpace X] (k : Kind) (f : X → Sq ι) (g : X → Sq κ) : Prop :=
  Stabilized k f g (fun _ => True)

end Paths

/-- Only a finite expansion is required. The coefficients can be recovered by integration. -/
def Supported (lo hi : ℤ) (g : Circle → Matrix ι κ ℂ) : Prop :=
  ∃ a : ℤ → Matrix ι κ ℂ, ∀ w : Circle,
    g w = ∑ j ∈ Finset.Icc lo hi, ((w : ℂ) ^ j) • a j

def Banded (b : ℕ) (f : Torus (d+1) → Matrix ι κ ℂ) : Prop :=
  ∀ z, Supported (-(b : ℤ)) b (slice f z)

def StableAt [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (k : Kind) (b : ℕ) (f : Fam (d+1) ι) (g : Fam (d+1) κ) : Prop :=
  Stabilized k f g (fun p => ∀ t, Banded b (fun z => p (t,z)))

def h [DecidableEq ι] (E : Sq ι) : Sq ι := E + Eᴴ - 1

def form [Fintype ι] (A : Sq ι) (x : ι → ℂ) : ℝ :=
  (dotProduct (star x) (A.mulVec x)).re

def energy [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

def signature (ι κ : Type) [DecidableEq ι] [DecidableEq κ] {R : Type}
    [Ring R] : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  diagSum 1 (-1)

section Example

abbrev Pair := Fin 1 ⊕ Fin 1
abbrev Four := Pair ⊕ Pair

def mon (i : Fin 5) (n : ℤ) : Laurent 5 :=
  AddMonoidAlgebra.single (Pi.single i n) 1

def lc (a : ℂ) : Laurent 5 := AddMonoidAlgebra.single 0 a

def u {R : Type} [Ring R] [Algebra ℂ R] (w : R) : R := (2 : ℂ)⁻¹ • (1 + w)
def v {R : Type} [Ring R] [Algebra ℂ R] (w : R) : R := (2 : ℂ)⁻¹ • (w - 1)

def F1 : Matrix (Fin 1) (Fin 1) (Laurent 5) := fun _ _ => mon 0 (-1)

section
variable [Fintype ι] [DecidableEq ι]

def laurS (F : Matrix ι ι (Laurent d)) := (2 * Complex.I)⁻¹ • (F - adj F)

def laurH (F : Matrix ι ι (Laurent d)) (w : Laurent d) :=
  let D := (2 : ℂ)⁻¹ • (F + adj F)
  let S := laurS F
  let L := u w • S - v w • (S * S)
  fromBlocks D L (adj L) (-D)

def laurR (F : Matrix ι ι (Laurent d)) (w : Laurent d) : Matrix ι ι (Laurent d) :=
  let S := laurS F
  u w • (1 : Matrix ι ι (Laurent d)) + (2 * v w) • (S * S - (2 : ℂ)⁻¹ • (1 : Matrix ι ι (Laurent d)))

def colV (A B : Matrix ι ι (Laurent d)) :=
  fromRows (fromRows (1 : Matrix ι ι (Laurent d)) A) B

def colsY (A B : Matrix ι ι (Laurent d)) :=
  fromRows (fromBlocks (-adj A) (adj B) (1 : Matrix ι ι (Laurent d)) 0)
    (fromCols 0 (1 : Matrix ι ι (Laurent d)))

def gramG (A B : Matrix ι ι (Laurent d)) : Matrix (ι ⊕ ι) (ι ⊕ ι) (Laurent d) :=
  (adj (colsY A B) * signature (ι ⊕ ι) ι : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ ι) (Laurent d)) * colsY A B

end

def H2 := laurH F1 (mon 1 1)
def F3 : Matrix Pair Pair (Laurent 5) :=
  (lc (Real.sqrt 3 / 2) * u (mon 2 (-1))) • (1 : Matrix Pair Pair (Laurent 5)) +
    v (mon 2 (-1)) • H2

def H4 := laurH F3 (mon 3 1)
def smallR := v (mon 2 (-1)) * laurR F1 (mon 1 1) 0 0
def Q := laurR F3 (mon 3 1)

def A : Matrix Four Four (Laurent 5) :=
  v (mon 4 1) • fromBlocks (smallR • (1 : Matrix Pair Pair (Laurent 5))) (-adj Q) Q
    (starLaurent smallR • (1 : Matrix Pair Pair (Laurent 5)))

def B : Matrix Four Four (Laurent 5) :=
  (lc (Real.sqrt 2) * u (mon 4 1)) • (1 : Matrix Four Four (Laurent 5)) +
    (2 * v (mon 4 1)) • H4

def G := gramG A B

end Example

section Windows
open MeasureTheory

def mean (f : Circle → ℂ) : ℂ :=
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  ∫ w, f w ∂(Measure.haarMeasure ⊤)

def coeff (g : Circle → Matrix ι κ ℂ) (j : ℤ) : Matrix ι κ ℂ :=
  fun r s => mean fun w => (w : ℂ) ^ (-j) * g w r s

abbrev Win (b : ℕ) (ι : Type) := Fin b × ι
def negMode {b : ℕ} (i : Fin b) : ℤ := (i.val : ℤ) - b
def posMode {b : ℕ} (i : Fin b) : ℤ := i.val

def window {b : ℕ} (r s : Fin b → ℤ) (g : Circle → Matrix ι κ ℂ) :
    Matrix (Win b ι) (Win b κ) ℂ :=
  fun i j => coeff g (r i.1 - s j.1) i.2 j.2

def mm (b : ℕ) (g : Circle → Matrix ι κ ℂ) : Matrix (Win b ι) (Win b κ) ℂ :=
  window negMode negMode g
def mp (b : ℕ) (g : Circle → Matrix ι κ ℂ) : Matrix (Win b ι) (Win b κ) ℂ :=
  window negMode posMode g
def pm (b : ℕ) (g : Circle → Matrix ι κ ℂ) : Matrix (Win b ι) (Win b κ) ℂ :=
  window posMode negMode g
def pp (b : ℕ) (g : Circle → Matrix ι κ ℂ) : Matrix (Win b ι) (Win b κ) ℂ :=
  window posMode posMode g

def shift (m : ℕ) (f : Circle → Matrix ι κ ℂ) (w : Circle) :=
  (w : ℂ) ^ m • f w

variable [Fintype ι] [DecidableEq ι]

def inverse (g : Circle → Sq ι) (w : Circle) := (g w)⁻¹

def oddE (b : ℕ) (g : Circle → Sq ι) := mp b (inverse g) * pm b g

def cutE (m : ℕ) (f : Fam (d+1) ι) (z : Torus d) :=
  oddE (2*m) (shift m (slice f z))

def oddCut (m : ℕ) (f : Fam (d+1) ι) (z : Torus d) := h (cutE m f z)

def oddRank (m : ℕ) (f : Fam (d+1) ι) (z : Torus d) := (cutE m f z).rank

def evenA (b : ℕ) (g : Circle → Sq ι) := (mp b (inverse g))ᴴ * mp b g
def evenS (b : ℕ) (g : Circle → Sq ι) := pp b (inverse g)
def evenD (b : ℕ) (g : Circle → Sq ι) := -(mp b g)ᴴ * mm b (inverse g) * mp b g

def proj0 (b : ℕ) (g : Circle → Sq ι) :=
  fromBlocks (evenA b g) (evenS b g) (evenD b g) (1 - (evenA b g)ᴴ)

def evenTop (b : ℕ) (g : Circle → Sq ι) :=
  let a := evenA b g
  (2 : ℂ)⁻¹ • (1 + a - aᴴ + Complex.I • (evenD b g - evenS b g))

def evenC (b : ℕ) (g : Circle → Sq ι) :=
  let a := evenA b g
  (2 : ℂ)⁻¹ • (a + aᴴ - 1 - Complex.I • (evenS b g + evenD b g))

def proj1 (b : ℕ) (g : Circle → Sq ι) :=
  let a := evenTop b g
  let c := evenC b g
  let r := evenA b g
  let t := (2 : ℂ)⁻¹ • (1 + r - rᴴ - Complex.I • (evenD b g - evenS b g))
  fromBlocks a cᴴ c t

def evenCut (b : ℕ) (f : Fam (d+1) ι) (z : Torus d) := evenC b (slice f z)

variable [Fintype κ] [DecidableEq κ]

def winJ (b : ℕ) (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : Sq (Win b (ι ⊕ κ)) :=
  (signature (Win b ι) (Win b κ) : Sq _).submatrix
    (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _)

def negT (b : ℕ) (g : Circle → Sq (ι ⊕ κ)) : Sq (Win b (ι ⊕ κ)) :=
  let R := mm b (fun w => (g w).toBlocks₁₁⁻¹ * (g w).toBlocks₁₂)
  let S := mm b (fun w => (g w).toBlocks₂₂⁻¹ * (g w).toBlocks₂₁)
  (fromBlocks 1 R S 1).submatrix (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _)

end Windows

section Model

def realPart (F : Sq ι) := (2 : ℂ)⁻¹ • (F + Fᴴ)
def imagPart (F : Sq ι) := (2 * Complex.I)⁻¹ • (F - Fᴴ)

def blockH (D S T : Sq ι) (w : Circle) :=
  let L := u (w : ℂ) • S - v (w : ℂ) • T
  fromBlocks D L Lᴴ (-D)

variable [DecidableEq ι]

def blend (a b : ℝ) (w : Circle) (H : Sq ι) :=
  ((a : ℂ) * u (w : ℂ)) • (1 : Sq ι) + ((b : ℂ) * v (w : ℂ)) • H

def roll (P : Fam d ι) (z : Torus (d+1)) : Sq ι :=
  let p := P (fun i => z i.castSucc)
  (z (Fin.last d) : ℂ) • p + (1 - p)

def zOne (z : Torus 1) : Sq (Fin 1) := fun _ _ => z 0

def entryK (t w : Circle) : ℂ :=
  u (w : ℂ) * (t : ℂ).im - v (w : ℂ) * |(t : ℂ).im|

def model (t w : Circle) (P : Sq ι) : Sq (ι ⊕ ι) :=
  let D := ((t : ℂ).re : ℂ) • P + (1 - P)
  let L := entryK t w • P
  fromBlocks D L Lᴴ (-D)

def K (t w : Circle) : Sq Pair := model t w (1 : Sq (Fin 1))

def selected (b : ℕ) (t : Circle) : Sq (Win b Pair) :=
  diagonal fun i => if i.1.val = 0 ∧ i.2 = Sum.inl 0 then star (t : ℂ) else 1

def K2 (z : Torus 2) := K (z 0)⁻¹ (z 1)
def P2 (z : Torus 2) := (2 : ℂ)⁻¹ • (1 + K2 z)

def K4 (z : Torus 4) : Sq Four :=
  model (z 2)⁻¹ (z 3) (P2 (fun i => z (Fin.castLE (by decide : 2 ≤ 4) i)))
def P4 (z : Torus 4) := (2 : ℂ)⁻¹ • (1 + K4 z)

end Model
end Lau
end
end

section
noncomputable section
namespace Lau
open OMA.S_mo_514693 Matrix
open scoped ComplexOrder

/-- Algebra over the site's Laurent rings. -/
structure Dictionary : Prop where
  domain : ∀ d, IsDomain (Laurent d)
  split : ∀ d : ℕ, ∃ e : Laurent (d+1) ≃+* AddMonoidAlgebra (Laurent d) ℤ,
    ∀ (a : Fin (d+1) → ℤ) (c : ℂ), e (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single (a (Fin.last d))
        (AddMonoidAlgebra.single (fun i => a i.castSucc) c)
  hom : ∀ {d} (z : Torus d), ∃ φ : Laurent d →ₐ[ℂ] ℂ, ∀ p,
    φ p = evalLaurent (point z) p
  starEval : ∀ {d} (z : Torus d) (p : Laurent d),
    evalLaurent (point z) (starLaurent p) = star (evalLaurent (point z) p)
  cont : ∀ {d} {ι κ : Type} (F : Matrix ι κ (Laurent d)), Continuous (ev F)
  mul : ∀ {d} {ι κ μ : Type} [Fintype κ] (F : Matrix ι κ (Laurent d))
    (G : Matrix κ μ (Laurent d)) z, ev (F * G) z = ev F z * ev G z
  blocks : ∀ {d} {ι κ μ ν : Type} (F : Matrix ι μ (Laurent d))
    (G : Matrix ι ν (Laurent d)) (H : Matrix κ μ (Laurent d)) (L : Matrix κ ν (Laurent d))
    z, ev (fromBlocks F G H L) z = fromBlocks (ev F z) (ev G z) (ev H z) (ev L z)
  adjoint : ∀ {d} {ι κ : Type} (F : Matrix ι κ (Laurent d)) z, ev (adj F) z = (ev F z)ᴴ
  unit : ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι (Laurent d)}, IsUnit F → Valid .odd (ev F)

/-- Fourier extraction in the last variable and faithfulness, also at dimension zero. -/
structure Extraction : Prop where
  faithful : ∀ {d} {ι κ : Type}, Function.Injective (@ev d ι κ)
  band : ∀ {d} {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : Matrix ι κ (Laurent (d+1))), ∃ b : ℕ, 1 ≤ b ∧ Banded b (ev F)
  extract : ∀ {d} {ι κ : Type} (F : Matrix ι κ (Laurent (d+1))) (j : ℤ),
    IsLaurent (fun z => coeff (slice (ev F) z) j)

/-- Pointwise identities, so the inputs can vary along continuous deformations. -/
structure Squares : Prop where
  general : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (D S T : Sq ι) (w : Circle), D.IsHermitian → S.IsHermitian → T.IsHermitian →
    Commute D S → Commute D T → Commute S T →
    let H := blockH D S T w
    let R := D * D + (Complex.normSq (u (w : ℂ)) : ℂ) • (S * S) +
      (Complex.normSq (v (w : ℂ)) : ℂ) • (T * T)
    H.IsHermitian ∧ H * H = diagSum R R
  normal : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Sq ι) (w : Circle), Fᴴ * F = F * Fᴴ →
    let S := imagPart F
    let H := blockH (realPart F) S (S * S) w
    let Q := u (w : ℂ) • (1 : Sq ι) + (2 * v (w : ℂ)) • (S * S - (2 : ℂ)⁻¹ • (1 : Sq ι))
    let R := Fᴴ * F - (4 : ℂ)⁻¹ • (1 : Sq ι) + (4 : ℂ)⁻¹ • (Qᴴ * Q)
    H.IsHermitian ∧ H * H = diagSum R R ∧ Qᴴ * Q = Q * Qᴴ
  gram : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Sq ι) (a b : ℝ) (w : Circle), H.IsHermitian →
    let F := blend a b w H
    Fᴴ * F = F * Fᴴ ∧ Fᴴ * F =
      (Complex.normSq ((a : ℂ) * u (w : ℂ)) : ℂ) • (1 : Sq ι) +
      (Complex.normSq ((b : ℂ) * v (w : ℂ)) : ℂ) • (H * H)

structure Packing : Prop where
  square : ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι (Laurent d)) (w : Laurent d),
    adj F * F = F * adj F → starLaurent w * w = 1 →
    let H := laurH F w
    let R := laurR F w
    let T := adj F * F - (4 : ℂ)⁻¹ • (1 : Matrix ι ι (Laurent d)) + (4 : ℂ)⁻¹ • (adj R * R)
    adj H = H ∧ H * H = diagSum T T ∧ adj R * R = R * adj R
  packed : adj B * B = 2 * (1 : Matrix Four Four (Laurent 5)) + adj A * A

/-- The matrix is reindexed to the index type of the statement before a factor is assumed. -/
def Extension : Prop :=
  ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (e : (ι ⊕ ι) ≃ Fin n) (A B : Matrix ι ι (Laurent d)),
    adj B * B = 2 * (1 : Matrix ι ι (Laurent d)) + adj A * A →
    let F := (gramG A B).submatrix e.symm e.symm
    IsUnit F ∧ dagger F = F ∧
    (∀ z : Fin d → ℂ, (∀ i, Complex.normSq (z i) = 1) → (F.map (evalLaurent z)).PosDef) ∧
    (∀ C : Matrix (Fin n) (Fin n) (Laurent d), IsUnit C → F = dagger C * C →
      ∃ U : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) (Laurent d),
        adj U * signature (ι ⊕ ι) ι * U = signature (ι ⊕ ι) ι ∧ U.toBlocks₂₂ = B)

structure Paths : Prop where
  ofPath : ∀ {ι X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {k : Kind} {f g : X → Sq ι} {p}, Connects k f g p → Stable k f g
  parts : ∀ {ι κ X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : Kind} {f : X → Sq ι} {g : X → Sq κ}, Valid k (plusF f g) → Valid k f ∧ Valid k g
  refl : ∀ {ι X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {k : Kind} {f : X → Sq ι}, Valid k f → Stable k f f
  endpoints : ∀ {ι κ X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : Kind} {f : X → Sq ι} {g : X → Sq κ}, Stable k f g → Valid k f ∧ Valid k g
  symm : ∀ {ι κ X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : Kind} {f : X → Sq ι} {g : X → Sq κ}, Stable k f g → Stable k g f
  trans : ∀ {ι κ X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {μ : Type} [Fintype μ] [DecidableEq μ] {k : Kind}
    {f : X → Sq ι} {g : X → Sq κ} {r : X → Sq μ},
    Stable k f g → Stable k g r → Stable k f r
  add : ∀ {ι κ X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {μ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] {k : Kind}
    {f : X → Sq ι} {g : X → Sq κ} {r : X → Sq μ} {s : X → Sq ν},
    Stable k f g → Stable k r s → Stable k (plusF f r) (plusF g s)
  perm : ∀ {ι κ X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : Kind} (e : ι ≃ κ) {f : X → Sq ι}, Valid k f → Stable k f (renameF e f)
  constants : ∀ {ι κ X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : Kind} {A : Sq ι} {B : Sq κ}, Good k A → Good k B →
    Stable k (fun _ : X => A) (fun _ => B)
  discard : ∀ {ι κ X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : Kind} {f : X → Sq ι} {A : Sq κ}, Valid k f → Good k A →
    Stable k (plusF f (fun _ => A)) f
  product : ∀ {ι X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {f g : X → Sq ι}, Valid .odd f → Valid .odd g →
    Stable .odd (plusF f g) (plusF (fun x => f x * g x) (fun _ => (1 : Sq ι)))

structure Ranks : Prop where
  trace : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Sq ι), E * E = E → E.trace = (E.rank : ℂ)
  path : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : unitInterval → Sq ι), Continuous p → (∀ t, p t * p t = p t) →
    (p 0).rank = (p 1).rank
  sum : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : Sq ι) (F : Sq κ), (diagSum E F).rank = E.rank + F.rank

structure Signs : Prop where
  valid : ∀ {ι X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {E : X → Sq ι}, Continuous E → (∀ x, E x * E x = E x) →
    Valid .even (fun x => h (E x))
  signs : ∀ {ι X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {E H : X → Sq ι}, Continuous E → (∀ x, E x * E x = E x) →
    Continuous H → (∀ x, (H x).IsHermitian) →
    (∀ x y, y ≠ 0 → (E x).mulVec y = y → 0 < form (H x) y) →
    (∀ x y, y ≠ 0 → (E x).mulVec y = 0 → form (H x) y < 0) →
    Valid .even H ∧ Stable .even H (fun x => h (E x)) ∧
    Connects .even H (fun x => h (E x))
      (fun tx => (1 - (tx.1 : ℝ)) • H tx.2 + (tx.1 : ℝ) • h (E tx.2))
  swap : ∀ {ι κ X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {E : X → Sq ι} {F : X → Sq κ} (D : X → Matrix ι κ ℂ) (L : X → Matrix κ ι ℂ),
    Continuous D → Continuous L → (∀ x, E x * E x = E x) → (∀ x, F x * F x = F x) →
    (∀ x, D x * L x = E x) → (∀ x, L x * D x = F x) →
    Stable .even (fun x => h (E x)) (fun x => h (F x))

def Splitting : Prop :=
  ∀ (d n : ℕ) (E : Matrix (Fin n) (Fin n) (Laurent d)), E * E = E →
    ∃ (k m : ℕ) (Z : Matrix (Fin n ⊕ Fin k) (Fin m) (Laurent d))
      (L : Matrix (Fin m) (Fin n ⊕ Fin k) (Laurent d)),
      Z * L = Matrix.fromBlocks E 0 0 1 ∧ L * Z = 1

/-- The splitting of an idempotent, for arbitrary finite index types. -/
structure FreeImage : Prop where
  split : ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι (Laurent d)), E * E = E →
    ∃ (k m : ℕ) (Z : Matrix (ι ⊕ Fin k) (Fin m) (Laurent d))
      (L : Matrix (Fin m) (ι ⊕ Fin k) (Laurent d)),
      Z * L = Matrix.fromBlocks E 0 0 1 ∧ L * Z = 1
  constant : ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Fam d ι}, IsLaurent E → (∀ z, E z * E z = E z) →
    Stable .even (fun z => h (E z)) (trivialF d)

structure Bands : Prop where
  mono : ∀ {d b c} {ι κ : Type} {f : Torus (d+1) → Matrix ι κ ℂ},
    b ≤ c → Banded b f → Banded c f
  sum : ∀ {d b} {ι κ : Type} {f : Fam (d+1) ι} {g : Fam (d+1) κ},
    Banded b f → Banded b g → Banded b (plusF f g)
  constant : ∀ {d} {ι : Type} (A : Sq ι) (b : ℕ), Banded b (fun _ : Torus (d+1) => A)
  shifted : ∀ {m : ℕ} {ι κ : Type} {g : Circle → Matrix ι κ ℂ},
    Supported (-(m : ℤ)) m g → Supported 0 ((2*m : ℕ) : ℤ) (shift m g)
  rollBand : ∀ {d} {ι : Type} [DecidableEq ι] (P : Fam d ι), Banded 1 (roll P)
  zBand : Banded 1 zOne

def Density : Prop :=
  ∀ {X ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Fintype ι] [Fintype κ]
    (f : X × Circle → Matrix ι κ ℂ), Continuous f → ∀ ε : ℝ, 0 < ε →
    ∃ (b : ℕ) (a : ℤ → X → Matrix ι κ ℂ), (∀ j, Continuous (a j)) ∧
      ∀ x w i l, ‖f (x,w) i l -
        ∑ j ∈ Finset.Icc (-(b : ℤ)) b, (w : ℂ) ^ j * a j x i l‖ < ε

structure Approximation : Prop where
  hermitian : ∀ {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Fintype ι]
    (f : X × Circle → Sq ι), Continuous f → (∀ x, (f x).IsHermitian) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (b : ℕ) (a : ℤ → X → Sq ι), (∀ j, Continuous (a j)) ∧ ∀ x (w : Circle),
      let H := ∑ j ∈ Finset.Icc (-(b : ℤ)) b, (w : ℂ) ^ j • a j x
      H.IsHermitian ∧ ∀ i l, ‖f (x,w) i l - H i l‖ < ε
  common : ∀ {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : Kind} {f : Fam (d+1) ι} {g : Fam (d+1) κ} {r s : ℕ},
    Stable k f g → Banded r f → Banded s g →
    ∃ b : ℕ, 1 ≤ b ∧ r ≤ b ∧ s ≤ b ∧ StableAt k b f g
  replace : ∀ {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {μ : Type} [Fintype μ] [DecidableEq μ] {k : Kind}
    {f : Fam (d+1) ι} {g : Fam (d+1) κ} {l : Fam (d+1) μ},
    Stable k (twice f g) l →
    ∃ (a : Fam (d+1) κ) (r : ℕ), Banded r a ∧ Valid k a ∧ Stable k g a ∧
      Stable k (twice f a) l

structure Fourier : Prop where
  cont : ∀ {X ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (g : X → Circle → Matrix ι κ ℂ), Continuous (Function.uncurry g) →
    ∀ j, Continuous (fun x => coeff (g x) j)
  decay : ∀ {ι κ : Type} {g : Circle → Matrix ι κ ℂ}, Continuous g →
    Filter.Tendsto (coeff g) Filter.cofinite (nhds 0)
  adjoint : ∀ {ι κ : Type} {g : Circle → Matrix ι κ ℂ}, Continuous g →
    ∀ j, coeff (fun w => (g w)ᴴ) j = (coeff g (-j))ᴴ
  extract : ∀ {ι κ : Type} (lo hi : ℤ) (a : ℤ → Matrix ι κ ℂ) (k : ℤ),
    coeff (fun w => ∑ j ∈ Finset.Icc lo hi, (w : ℂ) ^ j • a j) k =
      if lo ≤ k ∧ k ≤ hi then a k else 0
  left : ∀ {ι κ μ : Type} [Fintype κ] {lo hi : ℤ}
    {f : Circle → Matrix ι κ ℂ} {g : Circle → Matrix κ μ ℂ},
    Supported lo hi f → Continuous g → ∀ k,
    coeff (fun w => f w * g w) k =
      ∑ j ∈ Finset.Icc lo hi, coeff f j * coeff g (k-j)
  right : ∀ {ι κ μ : Type} [Fintype κ] {lo hi : ℤ}
    {f : Circle → Matrix ι κ ℂ} {g : Circle → Matrix κ μ ℂ},
    Continuous f → Supported lo hi g → ∀ k,
    coeff (fun w => f w * g w) k =
      ∑ j ∈ Finset.Icc lo hi, coeff f (k-j) * coeff g j

structure Compression : Prop where
  bessel : ∀ {ι : Type} [Fintype ι] (s : Finset ℤ) (y : Circle → ι → ℂ),
    Continuous y →
    let a := fun j : ℤ => fun i => mean (fun w => (w : ℂ) ^ (-j) * y w i)
    let mass := (mean (fun w => (energy (y w) : ℂ))).re
    (∑ j ∈ s, energy (a j)) ≤ mass ∧
    ((∃ c : ℤ → ι → ℂ, ∀ w : Circle, y w = ∑ j ∈ s, (w : ℂ) ^ j • c j) →
      (∑ j ∈ s, energy (a j)) = mass)
  strict : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : ℕ)
    (r s : Fin b → ℤ), Function.Injective r → Function.Injective s →
    ∀ (g : Circle → Matrix ι κ ℂ), Continuous g →
    (∀ w x, x ≠ 0 → energy ((g w).mulVec x) < energy x) →
    ∀ x, x ≠ 0 → energy ((window r s g).mulVec x) < energy x

structure Crossing : Prop where
  shifted : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ℕ} (g : Circle → Sq ι), 1 ≤ b → Supported (-(b : ℤ)) b g → Valid .odd g →
    let M := inverse g
    let term := fun i j r s : ℤ => coeff M (i-r) * coeff g (r-s) * coeff M (s-j)
    ∀ i j : ℤ,
      (∑ r : Fin b, ∑ s : Fin b,
        (term i j (negMode r) (posMode s) - term i j (posMode r) (negMode s))) =
      ((if 0 ≤ i then (1 : ℂ) else 0) - (if 0 ≤ j then (1 : ℂ) else 0)) • coeff M (i-j)
  blocks : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ℕ} (g : Circle → Sq ι), 1 ≤ b → Supported (-(b : ℤ)) b g → Valid .odd g →
    let M := inverse g
    let R := fromBlocks (mm b M) (mp b M) (pm b M) (pp b M)
    R * fromBlocks 0 (mp b g) (-pm b g) 0 * R = fromBlocks 0 (-mp b M) (pm b M) 0

structure OddCore : Prop where
  polynomial : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ℕ} {g : Circle → Sq ι}, 1 ≤ b → Supported 0 b g → Valid .odd g →
    let N := mp b (inverse g)
    let E := oddE b g
    N * pm b g * N = N ∧ E * E = E ∧ Set.range E.mulVec = Set.range N.mulVec
  cont : ∀ {ι X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    [CompactSpace X] [T2Space X] (b : ℕ) (g : X → Circle → Sq ι),
    Valid .odd (Function.uncurry g) → Continuous (fun x => oddE b (g x))
  sum : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : ℕ) {f : Circle → Sq ι} {g : Circle → Sq κ}, Valid .odd f → Valid .odd g →
    let e := Equiv.prodSumDistrib (Fin b) ι κ
    (oddE b (plusF f g)).submatrix e.symm e.symm = diagSum (oddE b f) (oddE b g)
  perm : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : ℕ) (e : ι ≃ κ) {f : Circle → Sq ι}, Valid .odd f →
    let l := Equiv.prodCongr (Equiv.refl (Fin b)) e
    oddE b (renameF e f) = (oddE b f).submatrix l.symm l.symm

structure EvenCore : Prop where
  identities : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ℕ} {g : Circle → Sq ι}, 1 ≤ b → Supported (-(b : ℤ)) b g → Valid .even g →
    let P := proj1 b g
    let a := evenTop b g
    let c := evenC b g
    let t := P.toBlocks₂₂
    proj0 b g * proj0 b g = proj0 b g ∧ P * P = P ∧
    a + aᴴ = 1 ∧ t + tᴴ = 1 ∧ cᴴ * c = aᴴ * a ∧ IsUnit a ∧ IsUnit c
  cont : ∀ {ι X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    [CompactSpace X] [T2Space X] (b : ℕ) (g : X → Circle → Sq ι),
    Valid .even (Function.uncurry g) →
    Continuous (fun x => proj1 b (g x)) ∧ Continuous (fun x => evenC b (g x))
  sum : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : ℕ) {f : Circle → Sq ι} {g : Circle → Sq κ}, Valid .even f → Valid .even g →
    let e := Equiv.prodSumDistrib (Fin b) ι κ
    (evenC b (plusF f g)).submatrix e.symm e.symm = diagSum (evenC b f) (evenC b g)
  perm : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : ℕ) (e : ι ≃ κ) {f : Circle → Sq ι}, Valid .even f →
    let l := Equiv.prodCongr (Equiv.refl (Fin b)) e
    evenC b (renameF e f) = (evenC b f).submatrix l.symm l.symm
  constant : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ℕ) {A : Sq ι}, Good .even A →
    let c := evenC b (fun _ => A)
    IsUnit c ∧ c = (-(2 : ℂ)⁻¹) • (1 + Complex.I • pp b (fun _ => A⁻¹)) ∧
    ∀ i j : Win b ι, pp b (fun _ => A⁻¹) i j = if i.1 = j.1 then A⁻¹ i.2 j.2 else 0

/-- All inverse data in these statements are units of the full Laurent matrix ring. -/
structure LaurentCuts : Prop where
  polynomial : ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ℕ} {G : Matrix ι ι (Laurent (d+1))}, IsUnit G →
    (∀ z, Supported 0 b (slice (ev G) z)) →
    IsLaurent (fun z => oddE b (slice (ev G) z))
  shifted : ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {F : Matrix ι ι (Laurent (d+1))}, IsUnit F → Banded m (ev F) →
    IsLaurent (cutE m (ev F))
  hermitian : ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι (Laurent (d+1))}, IsUnit H → adj H = H → ∀ b,
    IsLaurent (fun z => proj1 b (slice (ev H) z)) ∧ IsLaurent (evenCut b (ev H))

structure OddValues : Prop where
  constant : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {A : Sq ι}, 1 ≤ m → IsUnit A →
    let E := oddE (2*m) (shift m (fun _ => A))
    (∀ i j : Win (2*m) ι, E i j =
      if -(m : ℤ) ≤ negMode i.1 then (1 : Sq (Win (2*m) ι)) i j else 0) ∧
    E.rank = m * Fintype.card ι
  extra : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {P : Sq ι}, 1 ≤ m → P.IsHermitian → P * P = P →
    let E := oddE (2*m) (shift m (fun w => (w : ℂ) • P + (1 - P)))
    ∀ i j : Win (2*m) ι, E i j =
      if -(m : ℤ) ≤ negMode i.1 then (1 : Sq (Win (2*m) ι)) i j
      else if negMode i.1 = -(m : ℤ) - 1 ∧ i.1 = j.1 then P i.2 j.2 else 0
  projection : ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {P : Fam d ι}, 1 ≤ m → Continuous P →
    (∀ z, (P z).IsHermitian ∧ P z * P z = P z) →
    Stable .even (oddCut m (roll P)) (fun z => (2 : ℂ) • P z - 1)
  last : ∀ {m : ℕ}, 1 ≤ m → ∀ z, oddRank m zOne z = m + 1

/-- Transport at the supplied bound, including the ranks of both stabilizers. -/
structure CutPaths : Prop where
  odd : ∀ {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m : ℕ} {f : Fam (d+1) ι} {g : Fam (d+1) κ}, 1 ≤ m → StableAt .odd m f g →
    Stable .even (oddCut m f) (oddCut m g)
  even : ∀ {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b : ℕ} {f : Fam (d+1) ι} {g : Fam (d+1) κ}, 1 ≤ b → StableAt .even b f g →
    Stable .odd (evenCut b f) (evenCut b g)
  ranks : ∀ {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m : ℕ} {f : Fam (d+1) ι} {g : Fam (d+1) κ}, 1 ≤ m → StableAt .odd m f g →
    ∃ k l : ℕ, Fintype.card ι + k = Fintype.card κ + l ∧
      ∀ z, oddRank m f z + m*k = oddRank m g z + m*l

structure CutSums : Prop where
  oddSum : ∀ {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m : ℕ} {f : Fam (d+1) ι} {g : Fam (d+1) κ}, 1 ≤ m →
    Valid .odd (plusF f g) → Banded m (plusF f g) →
    Stable .even (oddCut m (plusF f g)) (plusF (oddCut m f) (oddCut m g))
  evenSum : ∀ {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b : ℕ} {f : Fam (d+1) ι} {g : Fam (d+1) κ}, 1 ≤ b →
    Valid .even (plusF f g) → Banded b (plusF f g) →
    Stable .odd (evenCut b (plusF f g)) (plusF (evenCut b f) (evenCut b g))
  rankSum : ∀ {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m : ℕ} {f : Fam (d+1) ι} {g : Fam (d+1) κ}, Valid .odd f → Valid .odd g →
    ∀ z, oddRank m (plusF f g) z = oddRank m f z + oddRank m g z
  polynomial : ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ℕ} {G : Matrix ι ι (Laurent (d+1))}, 1 ≤ b → IsUnit G →
    (∀ z, Supported 0 b (slice (ev G) z)) →
    Stable .even (fun z => h (oddE b (slice (ev G) z))) (trivialF d)
  oddUnit : ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {F : Matrix ι ι (Laurent (d+1))}, 1 ≤ m → IsUnit F → Banded m (ev F) →
    Stable .even (oddCut m (ev F)) (trivialF d)
  evenOne : ∀ {d b : ℕ}, 1 ≤ b →
    Stable .odd (evenCut b (trivialF (d+1))) (trivialF d)

/-- The two occurrences of X are literally the same matrix in the enlarged window. -/
def Doubling : Prop :=
  ∀ {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ℕ} {H : Matrix ι ι (Laurent (d+1))}, IsUnit H → adj H = H →
    1 ≤ b → Banded b (ev H) →
    ∃ (k : ℕ) (X : Matrix (Win b ι ⊕ Fin k) (Win b ι ⊕ Fin k) (Laurent d))
      (M : Matrix ((Win b ι ⊕ Fin k) ⊕ (Win b ι ⊕ Fin k))
        ((Win b ι ⊕ Fin k) ⊕ (Win b ι ⊕ Fin k)) (Laurent d)),
      Valid .odd (ev X) ∧ IsUnit M ∧ Stable .odd (twice (evenCut b (ev H)) (ev X)) (ev M)

/-- Here g is already shifted. This comparison uses no Laurent splitting. -/
def NegativeWindow : Prop :=
  ∀ {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b : ℕ} (g : Torus d → Circle → Sq (ι ⊕ κ)),
    1 ≤ b → Continuous (Function.uncurry g) → (∀ z, Supported 0 b (g z)) →
    (∀ z w, (g z w)ᴴ * signature ι κ * g z w = signature ι κ) →
    let a := fun z w => (g z w).toBlocks₁₁
    let l := fun z w => (g z w).toBlocks₂₂
    let E := fun z => oddE b (g z)
    let P := fun z => oddE b (a z)
    let Q := fun z => oddE b (l z)
    let T := fun z => negT b (g z)
    let J := winJ b ι κ
    let left := fun (y : Win b (ι ⊕ κ) → ℂ) (i : Win b ι) => y (i.1, Sum.inl i.2)
    let right := fun (y : Win b (ι ⊕ κ) → ℂ) (i : Win b κ) => y (i.1, Sum.inr i.2)
    Valid .odd (Function.uncurry g) ∧ Valid .odd (Function.uncurry a) ∧
    Valid .odd (Function.uncurry l) ∧ Continuous E ∧ Continuous P ∧ Continuous Q ∧
    Valid .odd T ∧ ∀ z,
    E z * E z = E z ∧ P z * P z = P z ∧ Q z * Q z = Q z ∧ (E z)ᴴ * J = J * E z ∧
    (∀ y, (∃ x, (E z).mulVec x = x ∧ (T z).mulVec x = y) ↔
      (P z).mulVec (left y) = left y ∧ (Q z).mulVec (right y) = right y) ∧
    (∀ x, x ≠ 0 → (E z).mulVec x = x →
      (right ((T z).mulVec x) = 0 → 0 < form J x) ∧
      (left ((T z).mulVec x) = 0 → form J x < 0))

def Representative : Prop :=
  ∀ {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix (ι ⊕ κ) (ι ⊕ κ) (Laurent (d+1))) (B : Matrix κ κ (Laurent (d+1)))
    {m : ℕ}, adj U * signature ι κ * U = signature ι κ → U.toBlocks₂₂ = B →
    1 ≤ m → Banded m (ev U) →
    ∃ (n : ℕ) (H : Matrix (Fin n) (Fin n) (Laurent d)),
      IsUnit H ∧ adj H = H ∧ Stable .even (ev H) (oddCut m (ev B)) ∧
      ∃ (k : ℕ) (Z : Matrix (Win (2*m) (ι ⊕ κ) ⊕ Fin k) (Fin n) (Laurent d))
        (L : Matrix (Fin n) (Win (2*m) (ι ⊕ κ) ⊕ Fin k) (Laurent d)),
        let e := Equiv.prodSumDistrib (Fin (2*m)) ι κ
        let J := (signature (Win (2*m) ι) (Win (2*m) κ) :
          Matrix _ _ (Laurent d)).submatrix e e
        let J' := diagSum J (1 : Matrix (Fin k) (Fin k) (Laurent d))
        L * Z = 1 ∧ (∀ z, ev (Z * L) z = diagSum (cutE m (ev U) z) (1 : Sq (Fin k))) ∧
        H = -(adj Z * J' * Z) ∧ H * (-(L * J' * adj L)) = 1

structure Models : Prop where
  scalar : Continuous (Function.uncurry K) ∧
    ∀ t w, (K t w).IsHermitian ∧ K t w * K t w = 1
  two : Valid .even K2 ∧ Banded 1 K2 ∧ (∀ z, K2 z * K2 z = 1) ∧
    Continuous P2 ∧ (∀ z, (P2 z).IsHermitian ∧ P2 z * P2 z = P2 z) ∧
    (fun z => (2 : ℂ) • P2 z - 1) = K2
  four : Valid .even K4 ∧ Banded 1 K4 ∧ (∀ z, K4 z * K4 z = 1) ∧
    Continuous P4 ∧ (∀ z, (P4 z).IsHermitian ∧ P4 z * P4 z = P4 z) ∧
    (fun z => (2 : ℂ) • P4 z - 1) = K4

structure Deformation : Prop where
  path : ∃ p, Connects .odd (ev B) (roll P4) p ∧
    ∀ t z, Supported 0 1 (slice (fun x => p (t,x)) z)
  compare : ∀ {m : ℕ}, 1 ≤ m → StableAt .odd m (ev B) (roll P4)

def ScalarPath : Prop :=
  ∀ {b : ℕ}, 1 ≤ b →
    ∃ p, Connects .odd (fun t => evenC b (K t)) (selected b) p

structure ModelCuts : Prop where
  lift : ∀ {ι X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {b : ℕ} (t : X → Circle) (P : X → Sq ι), 1 ≤ b → Continuous t → Continuous P →
    (∀ x, (P x).IsHermitian ∧ P x * P x = P x) →
    ∃ (n : ℕ) (e : (ι ⊕ Fin n) ≃ Win b (ι ⊕ ι)) (p : unitInterval × X → Sq (Win b (ι ⊕ ι))),
      Connects .odd (fun x => evenC b (fun w => model (t x) w (P x)))
        (renameF e (plusF (fun x => star (t x : ℂ) • P x + (1 - P x))
          (fun _ => (1 : Sq (Fin n))))) p
  four : ∀ {b : ℕ}, 1 ≤ b → Stable .odd (evenCut b K4) (roll P2)
  two : ∀ {b : ℕ}, 1 ≤ b → Stable .odd (evenCut b K2) zOne

end Lau
end
end

section
noncomputable section
namespace Lau
open OMA.S_mo_514693 Matrix
open scoped ComplexOrder

namespace Outline

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {d : ℕ} {k : Kind}

theorem addTwice (p : Paths) {f : Fam d ι} {g : Fam d κ} {x : Fam d μ}
    (fg : Stable k f g) (vx : Valid k x) : Stable k (twice f x) (twice g x) :=
  p.add (p.add fg (p.refl vx)) (p.refl vx)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem twiceBand (bands : Bands) {r s : ℕ} {f : Fam (d+1) ι} {g : Fam (d+1) κ}
    (hf : Banded r f) (hg : Banded s g) : Banded (max r s) (twice f g) :=
  let h' := bands.mono (le_max_right r s) hg
  bands.sum (bands.sum (bands.mono (le_max_left r s) hf) h') h'

/-- Rank constancy with the two unknown stabilizer sizes left explicit. -/
theorem parity (p : Paths) (bands : Bands) (ap : Approximation) (ov : OddValues)
    (cp : CutPaths) (cs : CutSums) (W : Fam 1 ι)
    (hW : Stable .odd (twice zOne W) (trivialF 1)) : False := by
  obtain ⟨w, r, bw, vw, _, cmp⟩ := ap.replace hW
  obtain ⟨m, hm, _, _, path⟩ := ap.common cmp (twiceBand bands bands.zBand bw)
    (bands.constant (1 : Sq (Fin 1)) 1)
  obtain ⟨a, b, size, ranks⟩ := cp.ranks hm path
  have vpair : Valid .odd (plusF zOne w) := (p.parts (p.endpoints cmp).1).1
  have vz := (p.parts vpair).1
  let z : Torus 0 := fun _ => 1
  have eq := ranks z
  have base : oddRank m (trivialF 1) z = m * Fintype.card (Fin 1) :=
    (ov.constant (A := (1 : Sq (Fin 1))) hm isUnit_one).2
  unfold twice at eq
  rw [cs.rankSum vpair vw z, cs.rankSum vz vw z, ov.last hm z, base] at eq
  have count := congrArg (fun n : ℕ => m * n) size
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.mul_add, Nat.mul_one] at count eq
  omega

/-- Variable two. Replace the continuous pair once and keep K2 exact. -/
theorem circleTwo (p : Paths) (bands : Bands) (ap : Approximation) (ov : OddValues)
    (cp : CutPaths) (cs : CutSums) (models : Models) (mc : ModelCuts)
    (D : Fam 2 ι) (hD : Stable .even (twice K2 D) (trivialF 2)) : False := by
  obtain ⟨a, r, ba, _, _, cmp⟩ := ap.replace hD
  have lhs := twiceBand bands models.two.2.1 ba
  obtain ⟨b, hb, hl, _, path⟩ := ap.common cmp lhs (bands.constant (1 : Sq (Fin 1)) 1)
  have va : Valid .even (plusF (plusF K2 a) a) := (p.endpoints cmp).1
  have first := cs.evenSum hb va (bands.mono hl lhs)
  have inner := cs.evenSum hb (p.parts va).1
    (bands.sum (bands.mono (le_trans (le_max_left 1 r) hl) models.two.2.1)
      (bands.mono (le_trans (le_max_right 1 r) hl) ba))
  have vw := (p.parts (p.endpoints first).2).2
  have calc1 := p.trans first (p.add inner (p.refl vw))
  have calc2 := p.trans calc1 (addTwice p (mc.two hb) vw)
  exact parity p bands ap ov cp cs (evenCut b a)
    (p.trans (p.symm calc2) (p.trans (cp.even hb path) (cs.evenOne hb)))

/-- Variable three. Only pointwise invertibility of X is assumed. M has a Laurent inverse. -/
theorem circleThree (p : Paths) (bands : Bands) (ap : Approximation) (ov : OddValues)
    (cp : CutPaths) (cs : CutSums) (models : Models) (mc : ModelCuts) (ex : Extraction)
    (X : Matrix ι ι (Laurent 3)) (M : Matrix κ κ (Laurent 3)) (hM : IsUnit M)
    (cmp : Stable .odd (twice (roll P2) (ev X)) (ev M)) : False := by
  obtain ⟨r, _, bx⟩ := ex.band X
  obtain ⟨s, _, bm⟩ := ex.band M
  have lhs := twiceBand bands (bands.rollBand P2) bx
  obtain ⟨m, hm, hl, hr, path⟩ := ap.common cmp lhs bm
  have vx : Valid .odd (plusF (plusF (roll P2) (ev X)) (ev X)) := (p.endpoints cmp).1
  have first := cs.oddSum hm vx (bands.mono hl lhs)
  have inner := cs.oddSum hm (p.parts vx).1
    (bands.sum (bands.mono (le_trans (le_max_left 1 r) hl) (bands.rollBand P2))
      (bands.mono (le_trans (le_max_right 1 r) hl) bx))
  have vd := (p.parts (p.endpoints first).2).2
  obtain ⟨_, _, _, cont, proj, flip⟩ := models.two
  have model := ov.projection hm cont proj
  rw [flip] at model
  have calc1 := p.trans first (p.add inner (p.refl vd))
  have calc2 := p.trans calc1 (addTwice p model vd)
  exact circleTwo p bands ap ov cp cs models mc (oddCut m (ev X))
    (p.trans (p.symm calc2) (p.trans (cp.odd hm path) (cs.oddUnit hm hM (bands.mono hr bm))))

/-- Variable four. The path determines b before the application of doubling. -/
theorem circleFour (p : Paths) (bands : Bands) (ap : Approximation) (ov : OddValues)
    (cp : CutPaths) (cs : CutSums) (models : Models) (mc : ModelCuts) (ex : Extraction)
    (dbl : Doubling) (H : Matrix ι ι (Laurent 4)) (hu : IsUnit H) (hs : adj H = H)
    (cmp : Stable .even (ev H) K4) : False := by
  obtain ⟨r, _, bh⟩ := ex.band H
  obtain ⟨b, hb, hr, _, path⟩ := ap.common cmp bh models.four.2.1
  obtain ⟨k, X, M, vx, um, rel⟩ := dbl hu hs hb (bands.mono hr bh)
  have model := p.trans (cp.even hb path) (mc.four hb)
  exact circleThree p bands ap ov cp cs models mc ex X M um
    (p.trans (addTwice p (p.symm model) vx) rel)

/-- Variable five. Use the shift of U for its bottom block throughout. -/
theorem circleFive (p : Paths) (bands : Bands) (ap : Approximation) (ov : OddValues)
    (cp : CutPaths) (cs : CutSums) (models : Models) (mc : ModelCuts) (ex : Extraction)
    (dbl : Doubling) (rep : Representative) (deform : Deformation)
    (U : Matrix (ι ⊕ Four) (ι ⊕ Four) (Laurent 5))
    (iso : adj U * signature ι Four * U = signature ι Four) (bottom : U.toBlocks₂₂ = B) :
    False := by
  obtain ⟨m, hm, bu⟩ := ex.band U
  obtain ⟨n, H, hu, hs, cmp, _⟩ := rep U B iso bottom hm bu
  obtain ⟨_, _, _, cont, proj, flip⟩ := models.four
  have model := ov.projection hm cont proj
  rw [flip] at model
  exact circleFour p bands ap ov cp cs models mc ex dbl H hu hs
    (p.trans cmp (p.trans (cp.odd hm (deform.compare hm)) model))

end Outline

/-- Each argument is one step, with the steps it uses as hypotheses. -/
theorem refutation_of
    (dict : Dictionary)
    (sq : Squares)
    (p : Paths)
    (ranks : Ranks)
    (signsStep : Paths → Signs)
    (split : Splitting)
    (bands : Bands)
    (dense : Density)
    (apStep : Paths → Bands → Density → Approximation)
    (ftStep : Density → Fourier)
    (exStep : Dictionary → Fourier → Extraction)
    (packStep : Dictionary → Extraction → Squares → Packing)
    (extnStep : Dictionary → Extraction → Extension)
    (freeStep : Dictionary → Extraction → Paths → Signs → Splitting → FreeImage)
    (compressStep : Fourier → Compression)
    (crossStep : Fourier → Crossing)
    (oddStep : Fourier → Crossing → OddCore)
    (evenStep : Fourier → Crossing → EvenCore)
    (lcutsStep : Dictionary → Extraction → Fourier → LaurentCuts)
    (ovStep : Fourier → Paths → OddCore → Ranks → Signs → OddValues)
    (cpStep : Paths → Ranks → Signs → Bands → OddCore → EvenCore → OddValues → CutPaths)
    (csStep : Paths → Ranks → Signs → Bands →
      Dictionary → FreeImage → OddCore → EvenCore → LaurentCuts → CutSums)
    (dblStep : Dictionary → Extraction → Paths → Ranks →
      FreeImage → EvenCore → LaurentCuts → Doubling)
    (negStep : Fourier → Compression → OddCore → Ranks → NegativeWindow)
    (repStep : Dictionary → Extraction → Bands → Paths →
      Signs → FreeImage → LaurentCuts → NegativeWindow → Representative)
    (models : Models)
    (deformStep : Dictionary → Squares → Models → Bands → Paths → Deformation)
    (scalarStep : Fourier → EvenCore → Models → ScalarPath)
    (mcStep : Paths → Fourier → EvenCore → Models → ScalarPath → ModelCuts) :
    ¬ (∀ d s : ℕ, 0 < d → 2 ≤ s →
      ∀ G : Matrix (Fin s) (Fin s) (Laurent d),
        IsUnit G → dagger G = G →
        (∀ z : Fin d → ℂ, (∀ i, Complex.normSq (z i) = 1) →
          (G.map (evalLaurent z)).PosDef) →
        ∃ C : Matrix (Fin s) (Fin s) (Laurent d), IsUnit C ∧ G = dagger C * C) := by
  intro main
  have signs := signsStep p
  have ap := apStep p bands dense
  have ft := ftStep dense
  have ex := exStep dict ft
  have pack := packStep dict ex sq
  have extn : Extension := extnStep dict ex
  have free := freeStep dict ex p signs split
  have compress := compressStep ft
  have cross := crossStep ft
  have odd := oddStep ft cross
  have even := evenStep ft cross
  have lcuts := lcutsStep dict ex ft
  have ov := ovStep ft p odd ranks signs
  have cp := cpStep p ranks signs bands odd even ov
  have cs := csStep p ranks signs bands dict free odd even lcuts
  have dbl : Doubling := dblStep dict ex p ranks free even lcuts
  have neg : NegativeWindow := negStep ft compress odd ranks
  have rep : Representative := repStep dict ex bands p signs free lcuts neg
  have deform := deformStep dict sq models bands p
  have scalar : ScalarPath := scalarStep ft even models
  have mc := mcStep p ft even models scalar
  let e : (Four ⊕ Four) ≃ Fin 8 := Fintype.equivFinOfCardEq (by
    simp [Four, Pair])
  obtain ⟨unitG, hermG, posG, extend⟩ := extn e A B pack.packed
  obtain ⟨C, unitC, factor⟩ := main 5 8 (by decide) (by decide) _ unitG hermG posG
  obtain ⟨U, iso, bottom⟩ := extend C unitC factor
  exact Outline.circleFive p bands ap ov cp cs models mc ex dbl rep deform U iso bottom

end Lau
end
end

section
noncomputable section
namespace Lau.PfPaths
open Matrix

variable {ι κ μ ν X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
  {k : Kind} {f : X → Sq ι} {g : X → Sq κ} {r : X → Sq μ} {s : X → Sq ν}

theorem goodSum {A : Sq ι} {B : Sq κ} :
    Good k (diagSum A B) ↔ Good k A ∧ Good k B := by
  simp only [Good, diagSum, isUnit_fromBlocks_zero₂₁, isHermitian_fromBlocks_iff,
    conjTranspose_zero, true_and]
  exact ⟨fun h => ⟨⟨h.1.1, fun e => (h.2 e).1⟩, h.1.2, fun e => (h.2 e).2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩, fun e => ⟨h.1.2 e,h.2.2 e⟩⟩⟩

theorem contBlocks {A : X → Sq ι} {D : X → Sq κ}
    {B : X → Matrix ι κ ℂ} {C : X → Matrix κ ι ℂ}
    (a : Continuous A) (b : Continuous B) (c : Continuous C) (d : Continuous D) :
    Continuous (fun x => fromBlocks (A x) (B x) (C x) (D x)) := by
  apply continuous_matrix
  rintro (i|i) (j|j)
  · exact a.matrix_elem i j
  · exact b.matrix_elem i j
  · exact c.matrix_elem i j
  · exact d.matrix_elem i j

theorem validSum (a : Valid k f) (b : Valid k g) : Valid k (plusF f g) :=
  ⟨contBlocks a.1 continuous_const continuous_const b.1, fun x => goodSum.mpr ⟨a.2 x,b.2 x⟩⟩

theorem parts (h : Valid k (plusF f g)) : Valid k f ∧ Valid k g :=
  ⟨⟨continuous_matrix fun i j => h.1.matrix_elem (.inl i) (.inl j),
    fun x => (goodSum.mp (h.2 x)).1⟩,
   ⟨continuous_matrix fun i j => h.1.matrix_elem (.inr i) (.inr j),
    fun x => (goodSum.mp (h.2 x)).2⟩⟩

theorem pull {Y : Type} [TopologicalSpace Y] (a : Valid k f) {v : Y → X}
    (h : Continuous v) : Valid k (fun y => f (v y)) :=
  ⟨a.1.comp h, fun y => a.2 _⟩

theorem ren (e : ι ≃ κ) (a : Valid k f) : Valid k (renameF e f) :=
  ⟨continuous_matrix fun i j => a.1.matrix_elem _ _,
    fun x => ⟨(a.2 x).1.map (reindexRingEquiv ℂ e),
      fun h => ((a.2 x).2 h).submatrix _⟩⟩

theorem undo (e : ι ≃ κ) (f : X → Sq ι) : renameF e.symm (renameF e f) = f := by
  funext x
  ext i j
  simp [renameF]

theorem join {Y : Type} {p q : unitInterval × X → Y} [TopologicalSpace Y]
    (hp : Continuous p) (hq : Continuous q) (h : ∀ x, p (1,x) = q (0,x)) :
    ∃ u : unitInterval × X → Y, Continuous u ∧
      (∀ x, u (0,x) = p (0,x)) ∧ (∀ x, u (1,x) = q (1,x)) ∧
      ∀ t, (∃ v, ∀ x, u (t,x) = p (v,x)) ∨ (∃ v, ∀ x, u (t,x) = q (v,x)) := by
  let a (z : unitInterval × X) := 2 * (z.1 : ℝ)
  let c := Set.projIcc (0 : ℝ) 1 zero_le_one
  have ha : Continuous a := continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have hc : Continuous c := continuous_projIcc
  have c0 : c 0 = 0 := by simp [c]
  have c1 : c 1 = 1 := by simp [c]
  refine ⟨fun z => if a z ≤ 1 then p (c (a z),z.2) else q (c (a z - 1),z.2),
    Continuous.if_le (hp.comp ((hc.comp ha).prodMk continuous_snd))
      (hq.comp ((hc.comp (ha.sub continuous_const)).prodMk continuous_snd))
      ha continuous_const ?_, ?_, ?_, ?_⟩
  · intro z hz
    change a z = 1 at hz
    simp [hz, c0, c1, h]
  · intro x
    simp [a,c0]
  · intro x
    norm_num [a,c1]
  · intro t
    by_cases ht : 2 * (t : ℝ) ≤ 1
    · exact Or.inl ⟨c (2 * t), fun x => if_pos ht⟩
    · exact Or.inr ⟨c (2 * t - 1), fun x => if_neg ht⟩

def Link (k : Kind) (f : X → Sq ι) (g : X → Sq κ) : Prop :=
  ∃ (e : κ ≃ ι) (p : unitInterval × X → Sq ι), Connects k f (renameF e g) p

theorem same (a : Valid k f) : Link k f f :=
  ⟨Equiv.refl _, fun z => f z.2, pull a continuous_snd, fun _ => rfl, fun _ => rfl⟩

theorem reorder (a : Valid k f) (e : ι ≃ κ) : Link k f (renameF e f) :=
  ⟨e.symm, fun z => f z.2, pull a continuous_snd, fun _ => rfl,
    fun x => congrFun (undo e f).symm x⟩

theorem Link.left (a : Link k f g) : Valid k f := by
  obtain ⟨e,p,hp,h,_⟩ := a
  rw [← funext h]
  exact pull hp (continuous_const.prodMk continuous_id)

theorem Link.rev (a : Link k f g) : Link k g f := by
  obtain ⟨e,p,hp,h,j⟩ := a
  refine ⟨e.symm, renameF e.symm (fun z => p (unitInterval.symm z.1,z.2)),
    ren _ (pull hp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)),
    ?_, ?_⟩
  · intro x
    simpa only [renameF, unitInterval.symm_zero, j] using congrFun (undo e g) x
  · intro x
    simp only [renameF, unitInterval.symm_one, h]

theorem Link.chain (a : Link k f g) (b : Link k g r) : Link k f r := by
  obtain ⟨e,p,hp,h,j⟩ := a
  obtain ⟨d,q,hq,l,m⟩ := b
  have v := ren e hq
  obtain ⟨u,hu,u0,u1,hs⟩ := join hp.1 v.1 (fun x => by rw [j]; simp only [renameF,l])
  refine ⟨d.trans e,u,⟨hu,?_⟩,fun x => (u0 x).trans (h x),?_⟩
  · rintro ⟨t,x⟩
    rcases hs t with ⟨w,hw⟩|⟨w,hw⟩
    · rw [hw]; exact hp.2 _
    · rw [hw]; exact v.2 _
  · intro x
    rw [u1]
    simp only [renameF,m]
    rfl

theorem Link.add (a : Link k f g) (b : Link k r s) :
    Link k (plusF f r) (plusF g s) := by
  obtain ⟨e,p,hp,h,j⟩ := a
  obtain ⟨d,q,hq,l,m⟩ := b
  refine ⟨Equiv.sumCongr e d, plusF p q, validSum hp hq, ?_, ?_⟩
  · intro x
    simp only [plusF,h,l]
  · intro x
    ext (i|i) (j'|j') <;> simp only [plusF,j,m] <;> rfl

end Lau.PfPaths
end

section
noncomputable section
namespace Lau.PfPaths
open Matrix

variable {ι κ μ ν X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
  {k : Kind} {f : X → Sq ι} {g : X → Sq κ} {r : X → Sq μ} {s : X → Sq ν}

theorem con {A : Sq ι} (h : Good k A) : Valid k (fun _ : X => A) :=
  ⟨continuous_const, fun _ => h⟩

theorem swap (a : Valid k f) (b : Valid k g) : Link k (plusF f g) (plusF g f) := by
  have h := reorder (validSum a b) (Equiv.sumComm ι κ)
  convert h using 1
  funext x
  ext (i|i) (j|j) <;> rfl

theorem regroup (a : Valid k f) (b : Valid k g) (c : Valid k r) :
    Link k (plusF (plusF f g) r) (plusF f (plusF g r)) := by
  have h := reorder (validSum (validSum a b) c) (Equiv.sumAssoc ι κ μ)
  convert h using 1
  funext x
  ext (i|i|i) (j|j|j) <;> rfl

theorem shuffle (a : Valid k f) (b : Valid k g) (c : Valid k r) (d : Valid k s) :
    Link k (plusF (plusF f g) (plusF r s)) (plusF (plusF f r) (plusF g s)) := by
  have h := reorder (validSum (validSum a b) (validSum c d)) (Equiv.sumSumSumComm ι κ μ ν)
  convert h using 1
  funext x
  ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

theorem stabilize {A : Sq μ} {B : Sq ν} (a : Good k A) (b : Good k B)
    (h : Link k (plusF f (fun _ => A)) (plusF g (fun _ => B))) : Stable k f g := by
  let e := Fintype.equivFin μ
  let d := Fintype.equivFin ν
  have l := (same (parts h.left).1).add (reorder (con a) e)
  have m := (same (parts h.rev.left).1).add (reorder (con b) d)
  obtain ⟨u,p,hp⟩ := (l.rev.chain h).chain m
  exact ⟨_,_,_,_,u,p,(ren e (con (X := Unit) a)).2 (),
    (ren d (con (X := Unit) b)).2 (),hp,trivial⟩

theorem emptyGood : Good k (1 : Sq (Fin 0)) :=
  ⟨isUnit_one, fun _ => isHermitian_one⟩

theorem via (h : Link k f g) : Stable k f g :=
  stabilize emptyGood emptyGood (h.add (same (con emptyGood)))

theorem ends (h : Stable k f g) : Valid k f ∧ Valid k g := by
  obtain ⟨n,l,A,B,e,p,_,_,hp,_⟩ := h
  have u : Link k (plusF f (fun _ => A)) (plusF g (fun _ => B)) := ⟨e,p,hp⟩
  exact ⟨(parts u.left).1,(parts u.rev.left).1⟩

theorem rev (h : Stable k f g) : Stable k g f := by
  obtain ⟨n,l,A,B,e,p,a,b,hp,_⟩ := h
  exact stabilize b a (Link.rev ⟨e,p,hp⟩)

theorem trans (h : Stable k f g) (j : Stable k g r) : Stable k f r := by
  obtain ⟨n,l,A,B,e,p,a,b,hp,_⟩ := h
  obtain ⟨m,o,C,D,d,q,c,t,hq,_⟩ := j
  have u : Link k (plusF f (fun _ => A)) (plusF g (fun _ => B)) := ⟨e,p,hp⟩
  have v : Link k (plusF g (fun _ => C)) (plusF r (fun _ => D)) := ⟨d,q,hq⟩
  have vf := (parts u.left).1
  have vg := (parts v.left).1
  have vr := (parts v.rev.left).1
  apply stabilize (goodSum.mpr ⟨a,c⟩) (goodSum.mpr ⟨t,b⟩)
  exact ((((((regroup vf (con a) (con c)).rev.chain (u.add (same (con c)))).chain
    (regroup vg (con b) (con c))).chain ((same vg).add (swap (con b) (con c)))).chain
    (regroup vg (con c) (con b)).rev).chain (v.add (same (con b)))).chain
    (regroup vr (con t) (con b))

theorem add (h : Stable k f g) (j : Stable k r s) : Stable k (plusF f r) (plusF g s) := by
  obtain ⟨n,l,A,B,e,p,a,b,hp,_⟩ := h
  obtain ⟨m,o,C,D,d,q,c,t,hq,_⟩ := j
  have u : Link k (plusF f (fun _ => A)) (plusF g (fun _ => B)) := ⟨e,p,hp⟩
  have v : Link k (plusF r (fun _ => C)) (plusF s (fun _ => D)) := ⟨d,q,hq⟩
  apply stabilize (goodSum.mpr ⟨a,c⟩) (goodSum.mpr ⟨b,t⟩)
  exact ((shuffle (parts u.left).1 (con a) (parts v.left).1 (con c)).rev.chain
    (u.add v)).chain (shuffle (parts u.rev.left).1 (con b) (parts v.rev.left).1 (con t))

theorem discard {A : Sq κ} (a : Valid k f) (h : Good k A) :
    Stable k (plusF f (fun _ => A)) f := by
  apply stabilize emptyGood h
  have v := validSum a (con h)
  have u := reorder (validSum v (con (k := k) emptyGood)) (Equiv.sumEmpty _ (Fin 0))
  exact u

def turn (T : Sq ι) : Sq (ι ⊕ ι) :=
  fromBlocks 1 T 0 1 * fromBlocks 1 0 (-T) 1 * fromBlocks 1 T 0 1

theorem turnUnit (T : Sq ι) : IsUnit (turn T) :=
  ((isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,isUnit_one⟩).mul
    (isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,isUnit_one⟩)).mul
    (isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,isUnit_one⟩)

theorem turnCont {T : X → Sq ι} (h : Continuous T) : Continuous fun x => turn (T x) :=
  ((contBlocks continuous_const h continuous_const continuous_const).mul
    (contBlocks continuous_const continuous_const h.neg continuous_const)).mul
    (contBlocks continuous_const h continuous_const continuous_const)

theorem product {g : X → Sq ι} (a : Valid .odd f) (b : Valid .odd g) :
    Stable .odd (plusF f g) (plusF (fun x => f x * g x) (fun _ => (1 : Sq ι))) := by
  let T (z : unitInterval × X) := ((z.1 : ℝ) : ℂ) • (1 : Sq ι)
  have ht : Continuous T := (Complex.continuous_ofReal.comp
    (continuous_subtype_val.comp continuous_fst)).smul continuous_const
  let p (z : unitInterval × X) := diagSum (f z.2) (1 : Sq ι) * turn (T z) *
    diagSum (1 : Sq ι) (g z.2) * turn (-T z)
  refine via ⟨Equiv.refl _,p,⟨?_,?_⟩,?_,?_⟩
  · exact (((contBlocks (a.1.comp continuous_snd) continuous_const continuous_const
      continuous_const).mul (turnCont ht)).mul
      (contBlocks continuous_const continuous_const continuous_const
        (b.1.comp continuous_snd))).mul (turnCont ht.neg)
  · intro z
    exact ⟨(((isUnit_fromBlocks_zero₂₁.mpr ⟨(a.2 z.2).1,isUnit_one⟩).mul
      (turnUnit (T z))).mul (isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,(b.2 z.2).1⟩)).mul
      (turnUnit (-T z)), by intro h; cases h⟩
  · intro x
    simp [p,T,turn,plusF,diagSum,fromBlocks_multiply]
  · intro x
    change p (1,x) = diagSum (f x * g x) (1 : Sq ι)
    simp [p,T,turn,diagSum,fromBlocks_multiply]

theorem main : Paths where
  ofPath h := via ⟨Equiv.refl _,_,h⟩
  parts := parts
  refl h := via (same h)
  endpoints := ends
  symm := rev
  trans := trans
  add := add
  perm := by
    intro ι κ X _ _ _ _ _ k e f h
    exact via (reorder h e)
  constants a b := stabilize b a (swap (con a) (con b))
  discard := discard
  product := product

end Lau.PfPaths
end

section
noncomputable section
namespace Lau.PfBands
open Matrix

variable {ι κ : Type} {d b c : ℕ}

theorem mono {f : Torus (d+1) → Matrix ι κ ℂ} (h : b ≤ c) (hf : Banded b f) :
    Banded c f := by
  intro z
  obtain ⟨a,ha⟩ := hf z
  let S := Finset.Icc (-(b : ℤ)) b
  refine ⟨fun j => if j ∈ S then a j else 0, fun w => ?_⟩
  rw [ha]
  have sub : S ⊆ Finset.Icc (-(c : ℤ)) c := by
    intro j hj
    simp only [S,Finset.mem_Icc] at hj ⊢
    omega
  rw [← Finset.sum_subset sub (f := fun j => (w : ℂ) ^ j • (if j ∈ S then a j else 0))
    (fun j _ hj => by simp [hj])]
  exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]

theorem sum {f : Fam (d+1) ι} {g : Fam (d+1) κ} (hf : Banded b f) (hg : Banded b g) :
    Banded b (plusF f g) := by
  intro z
  obtain ⟨a,ha⟩ := hf z
  obtain ⟨u,hu⟩ := hg z
  refine ⟨fun j => diagSum (a j) (u j), fun w => ?_⟩
  change diagSum (slice f z w) (slice g z w) = _
  rw [ha,hu]
  ext (i|i) (j|j) <;> simp [diagSum, Matrix.sum_apply]

theorem term (j : ℤ) (hj : -(b : ℤ) ≤ j ∧ j ≤ b) (A : Sq ι) :
    Supported (-(b : ℤ)) b (fun w => (w : ℂ) ^ j • A) := by
  refine ⟨fun n => if n = j then A else 0, fun w => ?_⟩
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_Icc.mpr hj)]
  · simp
  · intro n _ hn
    simp [hn]

theorem constant (A : Sq ι) (b : ℕ) : Banded b (fun _ : Torus (d+1) => A) := by
  intro z
  change Supported _ _ (fun _ => A)
  simpa using term (b := b) 0 (by omega) A

theorem shifted {m : ℕ} {g : Circle → Matrix ι κ ℂ} (h : Supported (-(m : ℤ)) m g) :
    Supported 0 ((2*m : ℕ) : ℤ) (shift m g) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun j => a (j - m), fun w => ?_⟩
  rw [shift,ha,Finset.smul_sum]
  refine Finset.sum_bij' (fun j _ => j + (m : ℤ)) (fun j _ => j - (m : ℤ))
    ?_ ?_ (by simp) (by simp) ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j _
    simp only [add_sub_cancel_right,zpow_add₀ (Circle.coe_ne_zero w),zpow_natCast,smul_smul]
    rw [mul_comm]

theorem linear (A B : Sq ι) :
    Supported (-1) 1 (fun w => (w : ℂ) • A + B) := by
  have m : Supported (-1) 1 (fun w => (w : ℂ) • A) := by
    simpa using term (b := 1) 1 (by decide) A
  have n : Supported (-1) 1 (fun _ => B) := by
    simpa using term (b := 1) 0 (by decide) B
  obtain ⟨a,ha⟩ := m
  obtain ⟨u,hu⟩ := n
  exact ⟨fun j => a j + u j, fun w => by simp only [smul_add,Finset.sum_add_distrib,← ha,← hu]⟩

theorem rollBand [DecidableEq ι] (P : Fam d ι) : Banded 1 (roll P) := by
  intro z
  have e : slice (roll P) z = fun w : Circle => (w : ℂ) • P z + (1 - P z) := by
    funext w
    simp [slice,roll,append]
  rw [e]
  simpa using linear (P z) (1 - P z)

theorem zBand : Banded 1 zOne := by
  intro z
  have e : slice zOne z = fun w : Circle => (w : ℂ) • (Matrix.of fun _ _ => (1 : ℂ) : Sq (Fin 1)) + 0 := by
    funext w
    ext i j
    change (Fin.snoc (α := fun _ => Circle) z w (Fin.last 0) : ℂ) = _
    rw [Fin.snoc_last]
    simp
  rw [e]
  simpa using linear (Matrix.of fun _ _ => (1 : ℂ) : Sq (Fin 1)) 0

theorem main : Bands := ⟨mono,sum,constant,shifted,rollBand,zBand⟩

end Lau.PfBands
end

section
noncomputable section
namespace Lau.PfDensity

variable {X : Type} [TopologicalSpace X]

inductive Poly : (X × Circle → ℂ) → Prop
  | term (j : ℤ) (a : X → ℂ) (ha : Continuous a) :
      Poly (fun z => (z.2 : ℂ) ^ j * a z.1)
  | add {f g} (hf : Poly f) (hg : Poly g) : Poly (f + g)

theorem Poly.base {a : X → ℂ} (ha : Continuous a) : Poly fun z => a z.1 := by
  simpa using Poly.term 0 a ha

theorem Poly.prod {f g : X × Circle → ℂ} (hf : Poly f) (hg : Poly g) : Poly (f * g) := by
  induction hf with
  | add _ _ h k => rw [add_mul]; exact h.add k
  | term j a ha =>
    induction hg with
    | add _ _ h k => rw [mul_add]; exact h.add k
    | term l b hb =>
      convert Poly.term (j+l) _ (ha.mul hb) using 1
      funext z
      simp only [Pi.mul_apply,zpow_add₀ (Circle.coe_ne_zero z.2)]
      ring

theorem starPower (w : Circle) (j : ℤ) : star ((w : ℂ) ^ j) = (w : ℂ) ^ (-j) := by
  rw [star_zpow₀,Complex.star_def,← Circle.coe_inv_eq_conj,Circle.coe_inv,inv_zpow,zpow_neg]

theorem Poly.adj {f : X × Circle → ℂ} (hf : Poly f) : Poly (star f) := by
  induction hf with
  | add _ _ h k => rw [star_add]; exact h.add k
  | term j a ha =>
    convert Poly.term (-j) _ ha.star using 1
    funext z
    simp only [Pi.star_apply,star_mul,starPower,mul_comm]

def alg (X : Type) [TopologicalSpace X] : StarSubalgebra ℂ C(X × Circle, ℂ) where
  carrier := {f | Poly f}
  zero_mem' := Poly.base (a := fun _ => 0) continuous_const
  one_mem' := Poly.base (a := fun _ => 1) continuous_const
  algebraMap_mem' c := Poly.base (a := fun _ => c) continuous_const
  mul_mem' := fun hf hg => Poly.prod hf hg
  add_mem' := fun hf hg => Poly.add hf hg
  star_mem' := fun hf => Poly.adj hf

variable [CompactSpace X] [T2Space X]

theorem sep (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (alg X).SeparatesPoints := by
  rintro ⟨x,w⟩ ⟨y,v⟩ h
  by_cases he : x = y
  · let F : C(X × Circle, ℂ) := ⟨fun z => z.2, continuous_subtype_val.comp continuous_snd⟩
    refine ⟨_,⟨F,?_,rfl⟩,fun hv => h (Prod.ext he (Subtype.ext hv))⟩
    change Poly (fun z : X × Circle => (z.2 : ℂ))
    simpa using Poly.term 1 (fun _ : X => 1) continuous_const
  · obtain ⟨a,ha,hb,_⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
      (Set.disjoint_singleton.mpr he)
    let F : C(X × Circle, ℂ) := ⟨fun z => a z.1,
      Complex.continuous_ofReal.comp (a.continuous.comp continuous_fst)⟩
    refine ⟨_,⟨F,Poly.base (Complex.continuous_ofReal.comp a.continuous),rfl⟩,?_⟩
    change (a x : ℂ) ≠ a y
    simp [show a x = 0 from ha (Set.mem_singleton x),show a y = 1 from hb (Set.mem_singleton y)]

theorem Poly.expand {f : X × Circle → ℂ} (h : Poly f) :
    ∃ (n : ℕ) (a : ℤ → X → ℂ), (∀ j, Continuous (a j)) ∧
      ∀ b : ℕ, n ≤ b → ∀ x (w : Circle),
        f (x,w) = ∑ j ∈ Finset.Icc (-(b : ℤ)) b, (w : ℂ) ^ j * a j x := by
  induction h with
  | term j a ha =>
    refine ⟨j.natAbs,fun l => if l = j then a else 0,fun l => ?_,?_⟩
    · by_cases hl : l = j
      · simpa [hl] using ha
      · simp [hl]
        exact continuous_const
    · intro b hb x w
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_Icc.mpr (by omega))]
      · simp
      · intro l _ hl
        simp [hl]
  | add _ _ h k =>
    obtain ⟨n,a,ha,ea⟩ := h
    obtain ⟨m,c,hc,ec⟩ := k
    refine ⟨max n m,fun j x => a j x + c j x,fun j => (ha j).add (hc j),?_⟩
    intro b hb x w
    simp only [Pi.add_apply,ea b (max_le_iff.mp hb).1,ec b (max_le_iff.mp hb).2,
      mul_add,Finset.sum_add_distrib]

theorem scalar (f : X × Circle → ℂ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : ℤ → X → ℂ), (∀ j, Continuous (a j)) ∧
      ∀ b : ℕ, n ≤ b → ∀ x (w : Circle),
        ‖f (x,w) - ∑ j ∈ Finset.Icc (-(b : ℤ)) b, (w : ℂ) ^ j * a j x‖ < ε := by
  let F : C(X × Circle, ℂ) := ⟨f,hf⟩
  have h : F ∈ (alg X).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ (sep X)]
    exact Set.mem_univ _
  change F ∈ closure (alg X : Set C(X × Circle, ℂ)) at h
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp h ε hε
  obtain ⟨n,a,ha,e⟩ := Poly.expand (f := g) hg
  refine ⟨n,a,ha,fun b hb x w => ?_⟩
  rw [← e b hb x w]
  exact lt_of_le_of_lt ((F-g).norm_coe_le_norm (x,w)) (by rwa [dist_eq_norm] at hd)

theorem main : Density := by
  intro X ι κ _ _ _ _ _ f hf ε hε
  choose n a ha h using fun i j => scalar _ (hf.matrix_elem i j) hε
  let b := Finset.univ.sup fun i => Finset.univ.sup (n i)
  refine ⟨b,fun l x => Matrix.of (fun i j => a i j l x),
    fun l => continuous_matrix fun i j => ha i j l,fun x w i j => h i j b ?_ x w⟩
  exact (Finset.le_sup (f := n i) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup (n i)) (Finset.mem_univ i))

end Lau.PfDensity
end

section
noncomputable section
namespace Lau.PfApproximation
open Matrix

variable {X ι : Type} [TopologicalSpace X]

def series (b : ℕ) (a : ℤ → X → Sq ι) (x : X) (w : Circle) :=
  ∑ j ∈ Finset.Icc (-(b : ℤ)) b, (w : ℂ) ^ j • a j x

theorem seriesCont {b : ℕ} {a : ℤ → X → Sq ι} (ha : ∀ j, Continuous (a j)) :
    Continuous fun z : X × Circle => series b a z.1 z.2 := by
  apply continuous_finsetSum
  intro j _
  have h : Continuous fun w : Circle => (w : ℂ) ^ j := by
    simp only [← Circle.coe_zpow]
    exact continuous_subtype_val.comp (continuous_zpow j)
  exact (h.comp continuous_snd).smul ((ha j).comp continuous_fst)

def pair (a : ℤ → X → Sq ι) (j : ℤ) (x : X) : Sq ι :=
  (2 : ℂ)⁻¹ • (a j x + (a (-j) x)ᴴ)

theorem paired (b : ℕ) (a : ℤ → X → Sq ι) (x : X) (w : Circle) :
    series b (pair a) x w = (2 : ℂ)⁻¹ • (series b a x w + (series b a x w)ᴴ) := by
  have e : (series b a x w)ᴴ =
      ∑ j ∈ Finset.Icc (-(b : ℤ)) b, (w : ℂ) ^ j • (a (-j) x)ᴴ := by
    rw [series,conjTranspose_sum]
    refine Finset.sum_bij' (fun j _ => -j) (fun j _ => -j) ?_ ?_ (by simp) (by simp) ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j _
      rw [conjTranspose_smul,star_zpow₀,Complex.star_def,← Circle.coe_inv_eq_conj,
        Circle.coe_inv, _root_.inv_zpow, _root_.zpow_neg,neg_neg]
  rw [e,series,series,← Finset.sum_add_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pair,smul_comm,smul_add ((w : ℂ) ^ j)]

theorem nearPair {A B : Sq ι} (h : A.IsHermitian) {ε : ℝ}
    (e : ∀ i j, ‖A i j - B i j‖ < ε) (i j : ι) :
    ‖A i j - ((2 : ℂ)⁻¹ • (B + Bᴴ)) i j‖ < ε := by
  have e' : ‖A i j - Bᴴ i j‖ < ε := by
    have p := e j i
    rw [← norm_star,star_sub] at p
    simpa only [← conjTranspose_apply,h.eq] using p
  have u : A i j - ((2 : ℂ)⁻¹ • (B + Bᴴ)) i j =
      (2 : ℂ)⁻¹ * ((A i j - B i j) + (A i j - Bᴴ i j)) := by
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
    ring
  rw [u,norm_mul,norm_inv]
  have t := (norm_add_le _ _).trans_lt (add_lt_add (e i j) e')
  norm_num at t ⊢
  linarith

variable [CompactSpace X] [T2Space X] [Fintype ι]

theorem approx (D : Density) (k : Kind) (f : X × Circle → Sq ι) (hf : Continuous f)
    (hk : ∀ z, k = .even → (f z).IsHermitian) (ε : ℝ) (hε : 0 < ε) :
    ∃ (b : ℕ) (a : ℤ → X → Sq ι), (∀ j, Continuous (a j)) ∧ ∀ x (w : Circle),
      (k = .even → (series b a x w).IsHermitian) ∧
      ∀ i j, ‖f (x,w) i j - series b a x w i j‖ < ε := by
  obtain ⟨b,a,ha,e⟩ := D f hf ε hε
  have u : ∀ x w i j, ‖f (x,w) i j - series b a x w i j‖ < ε := by
    simpa only [series,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using e
  cases k with
  | odd => exact ⟨b,a,ha,fun x w => ⟨(by intro h; cases h),u x w⟩⟩
  | even =>
    refine ⟨b,pair a,fun j => (continuous_const (y := (2 : ℂ)⁻¹)).smul
      ((ha j).add (ha (-j)).matrix_conjTranspose),fun x w => ?_⟩
    rw [paired]
    refine ⟨fun _ => ?_,nearPair (hk _ rfl) (u x w)⟩
    simp [IsHermitian,add_comm]

theorem hermitian (D : Density) (f : X × Circle → Sq ι) (hf : Continuous f)
    (hk : ∀ z, (f z).IsHermitian) (ε : ℝ) (hε : 0 < ε) :
    ∃ (b : ℕ) (a : ℤ → X → Sq ι), (∀ j, Continuous (a j)) ∧ ∀ x (w : Circle),
      let H := ∑ j ∈ Finset.Icc (-(b : ℤ)) b, (w : ℂ) ^ j • a j x
      H.IsHermitian ∧ ∀ i l, ‖f (x,w) i l - H i l‖ < ε := by
  obtain ⟨b,a,h,e⟩ := approx D .even f hf (fun z _ => hk z) ε hε
  exact ⟨b,a,h,fun x w => ⟨(e x w).1 rfl,(e x w).2⟩⟩

end Lau.PfApproximation
end

section
noncomputable section
namespace Lau.PfApproximation
open Matrix

variable {ι X : Type} [TopologicalSpace X]

def line (t : unitInterval) (A B : Sq ι) := A + ((t : ℝ) : ℂ) • (B - A)

theorem lineZero (A B : Sq ι) : line 0 A B = A := by simp [line]
theorem lineOne (A B : Sq ι) : line 1 A B = B := by simp [line]

theorem lineHerm {A B : Sq ι} (a : A.IsHermitian) (b : B.IsHermitian)
    (t : unitInterval) : (line t A B).IsHermitian :=
  a.add ((b.sub a).smul (by simp [IsSelfAdjoint]))

theorem lineCont {t : X → unitInterval} {A B : X → Sq ι}
    (ht : Continuous t) (ha : Continuous A) (hb : Continuous B) :
    Continuous fun x => line (t x) (A x) (B x) :=
  ha.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp ht)).smul (hb.sub ha))

variable [Fintype ι] [DecidableEq ι] {k : Kind}

theorem radius [CompactSpace X] {f : X → Sq ι} (hf : Valid k f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x (B : Sq ι), (∀ i j, ‖f x i j - B i j‖ < ε) →
      ∀ t, IsUnit (line t (f x) B) := by
  let F (z : (X × unitInterval) × (ι → ι → ℂ)) :=
    line z.1.2 (f z.1.1) (f z.1.1 - Matrix.of z.2)
  have hc : Continuous F := by
    have h := hf.1.comp (continuous_fst.comp
      (continuous_fst (X := X × unitInterval) (Y := ι → ι → ℂ)))
    exact lineCont (continuous_snd.comp continuous_fst) h (h.sub continuous_snd.matrixOf)
  have ho : IsOpen {z | (F z).det ≠ 0} := isOpen_ne_fun hc.matrix_det continuous_const
  have sub : Set.univ ×ˢ ({0} : Set (ι → ι → ℂ)) ⊆ {z | (F z).det ≠ 0} := by
    rintro ⟨⟨x,t⟩,E⟩ ⟨_,he⟩
    change E = 0 at he
    subst E
    change (line t (f x) (f x - 0)).det ≠ 0
    simpa [line] using ((isUnit_iff_isUnit_det _).mp (hf.2 x).1).ne_zero
  obtain ⟨u,v,_,hv,hu,hv0,huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton ho sub
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hv0 (Set.mem_singleton 0)))
  refine ⟨ε,hε,fun x B h t => ?_⟩
  let E := fun i j => f x i j - B i j
  have he : E ∈ v := by
    apply hball
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hε]
    exact fun i => (pi_norm_lt_iff hε).mpr (h i)
  have hn : (F ((x,t),E)).det ≠ 0 := huv ⟨hu (Set.mem_univ _),he⟩
  change (line t (f x) (f x - (f x - B))).det ≠ 0 at hn
  rw [sub_sub_cancel] at hn
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)

end Lau.PfApproximation
end

section
noncomputable section
namespace Lau.PfApproximation
open Matrix

variable {d : ℕ} {ι κ Y : Type} [TopologicalSpace Y]

def splitT (z : Y × Torus (d+1)) : (Y × Torus d) × Circle :=
  ((z.1, fun i => z.2 i.castSucc), z.2 (Fin.last d))

def glueT (z : (Y × Torus d) × Circle) : Y × Torus (d+1) :=
  (z.1.1, append z.1.2 z.2)

theorem glueSplit (z : Y × Torus (d+1)) : glueT (splitT z) = z :=
  Prod.ext rfl (Fin.snoc_init_self (α := fun _ => Circle) z.2)

theorem splitGlue (z : (Y × Torus d) × Circle) : splitT (glueT z) = z := by
  simp [splitT,glueT,append]

theorem contSplit : Continuous (splitT (Y := Y) (d := d)) :=
  (continuous_fst.prodMk (continuous_pi fun i =>
    (continuous_apply i.castSucc).comp continuous_snd)).prodMk
    ((continuous_apply (Fin.last d)).comp continuous_snd)

theorem contGlue : Continuous (glueT (Y := Y) (d := d)) := by
  refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i => ?_)
  induction i using Fin.lastCases with
  | last => simpa [append] using
      (continuous_snd : Continuous fun z : (Y × Torus d) × Circle => z.2)
  | cast i =>
    simp only [append, Fin.snoc_castSucc]
    exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)

theorem lineBand {f g : Fam (d+1) ι} {b : ℕ} (hf : Banded b f) (hg : Banded b g)
    (t : unitInterval) : Banded b (fun z => line t (f z) (g z)) := by
  intro z
  obtain ⟨a,ha⟩ := hf z
  obtain ⟨c,hc⟩ := hg z
  refine ⟨fun j => line t (a j) (c j),fun w => ?_⟩
  change line t (slice f z w) (slice g z w) = _
  rw [ha,hc,line,← Finset.sum_sub_distrib,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [line,smul_add,smul_sub]
  simp only [smul_comm ((w : ℂ) ^ j) ((t : ℝ) : ℂ)]

theorem renBand {f : Fam (d+1) ι} {b : ℕ} (hf : Banded b f) (e : ι ≃ κ) :
    Banded b (renameF e f) := by
  intro z
  obtain ⟨a,ha⟩ := hf z
  refine ⟨fun j => (a j).submatrix e.symm e.symm,fun w => ?_⟩
  change (slice f z w).submatrix e.symm e.symm = _
  rw [ha]
  ext i j
  simp only [Matrix.sum_apply,submatrix_apply,Matrix.smul_apply]

variable [Fintype ι] [DecidableEq ι] {k : Kind}

theorem deform [CompactSpace Y] [T2Space Y] (D : Density)
    {f : Y × Torus (d+1) → Sq ι} (hf : Valid k f) :
    ∃ (b : ℕ) (g : Y × Torus (d+1) → Sq ι),
      Continuous g ∧ (∀ y, Banded b (fun z => g (y,z))) ∧
      ∀ z t, Good k (line t (f z) (g z)) := by
  obtain ⟨ε,hε,h⟩ := radius hf
  obtain ⟨b,a,ha,e⟩ := approx D k (f ∘ glueT) (hf.1.comp contGlue)
    (fun z => (hf.2 _).2) ε hε
  let g (z : Y × Torus (d+1)) := series b a (splitT z).1 (splitT z).2
  refine ⟨b,g,(seriesCont ha).comp contSplit,?_,?_⟩
  · intro y z
    refine ⟨fun j => a j (y,z),fun w => ?_⟩
    change g (glueT ((y,z),w)) = _
    unfold g
    rw [splitGlue]
    rfl
  · intro z t
    have u := e (splitT z).1 (splitT z).2
    simp only [Function.comp_apply,Prod.mk.eta,glueSplit] at u
    exact ⟨h z (g z) u.2 t,fun hk => lineHerm ((hf.2 z).2 hk) (u.1 hk) t⟩

end Lau.PfApproximation
end

section
noncomputable section
namespace Lau.PfApproximation

variable {d b : ℕ} {ι κ μ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  {k : Kind}

def Across (k : Kind) (b : ℕ) (f g : Fam (d+1) ι) : Prop :=
  ∃ p, Connects k f g p ∧ ∀ t, Banded b (fun z => p (t,z))

theorem Across.chain {f g l : Fam (d+1) ι} (a : Across k b f g) (c : Across k b g l) :
    Across k b f l := by
  obtain ⟨p,⟨hp,i,j⟩,bp⟩ := a
  obtain ⟨q,⟨hq,m,n⟩,bq⟩ := c
  obtain ⟨u,hu,u0,u1,e⟩ := PfPaths.join hp.1 hq.1 (fun x => (j x).trans (m x).symm)
  refine ⟨u,⟨⟨hu,?_⟩,fun x => (u0 x).trans (i x),fun x => (u1 x).trans (n x)⟩,?_⟩
  · rintro ⟨t,x⟩
    rcases e t with ⟨v,h⟩|⟨v,h⟩
    · rw [h]; exact hp.2 _
    · rw [h]; exact hq.2 _
  · intro t
    rcases e t with ⟨v,h⟩|⟨v,h⟩
    · simp only [h]; exact bp v
    · simp only [h]; exact bq v

theorem Across.rev {f g : Fam (d+1) ι} (a : Across k b f g) : Across k b g f := by
  obtain ⟨p,⟨hp,i,j⟩,bp⟩ := a
  exact ⟨fun z => p (unitInterval.symm z.1,z.2),
    ⟨⟨hp.1.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
      fun _ => hp.2 _⟩,by simpa only [unitInterval.symm_zero] using j,
      by simpa only [unitInterval.symm_one] using i⟩,fun t => bp (unitInterval.symm t)⟩

theorem segment {f g : Fam (d+1) ι} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z t, Good k (line t (f z) (g z))) :
    Connects k f g (fun z => line z.1 (f z.2) (g z.2)) :=
  ⟨⟨lineCont continuous_fst (hf.comp continuous_snd) (hg.comp continuous_snd),
    fun z => h z.2 z.1⟩,fun _ => lineZero _ _,fun _ => lineOne _ _⟩

theorem connectBand (H : Bands) (D : Density) {f g : Fam (d+1) ι}
    {p : unitInterval × Torus (d+1) → Sq ι} {r s : ℕ}
    (hp : Connects k f g p) (hf : Banded r f) (hg : Banded s g) :
    ∃ b : ℕ, 1 ≤ b ∧ r ≤ b ∧ s ≤ b ∧ Across k b f g := by
  obtain ⟨c,q,hq,hb,e⟩ := deform D hp.1
  let b := max (max 1 c) (max r s)
  have hc : c ≤ b := by unfold b; omega
  have hr : r ≤ b := by unfold b; omega
  have hs : s ≤ b := by unfold b; omega
  let P (t : unitInterval) := fun z => p (t,z)
  let Q (t : unitInterval) := fun z => q (t,z)
  have middle : Across k b (Q 0) (Q 1) := by
    refine ⟨q,⟨⟨hq,fun z => ?_⟩,fun _ => rfl,fun _ => rfl⟩,fun t => H.mono hc (hb t)⟩
    simpa only [lineOne] using e z 1
  have endpiece (t : unitInterval) (h : Banded b (P t)) : Across k b (P t) (Q t) := by
    have a : Continuous (P t) := hp.1.1.comp (continuous_const.prodMk continuous_id)
    have u : Continuous (Q t) := hq.comp (continuous_const.prodMk continuous_id)
    exact ⟨_,segment a u (fun z => e (t,z)),lineBand h (H.mono hc (hb t))⟩
  have p0 : P 0 = f := funext hp.2.1
  have p1 : P 1 = g := funext hp.2.2
  refine ⟨b,by unfold b; omega,hr,hs,?_⟩
  rw [← p0,← p1]
  exact ((endpiece 0 (p0.symm ▸ H.mono hr hf)).chain middle).chain
    (endpiece 1 (p1.symm ▸ H.mono hs hg)).rev

theorem common (H : Bands) (D : Density) {f : Fam (d+1) ι} {g : Fam (d+1) κ} {r s : ℕ}
    (h : Stable k f g) (hf : Banded r f) (hg : Banded s g) :
    ∃ b : ℕ, 1 ≤ b ∧ r ≤ b ∧ s ≤ b ∧ StableAt k b f g := by
  obtain ⟨n,l,A,B,e,p,a,u,hp,_⟩ := h
  obtain ⟨b,hb,hr,hs,q,hq,t⟩ := connectBand H D hp (H.sum hf (H.constant A r))
    (renBand (H.sum hg (H.constant B s)) e)
  exact ⟨b,hb,hr,hs,n,l,A,B,e,q,a,u,hq,t⟩

theorem replace (P : Paths) (D : Density) {f : Fam (d+1) ι} {g : Fam (d+1) κ}
    {l : Fam (d+1) μ} (h : Stable k (twice f g) l) :
    ∃ (a : Fam (d+1) κ) (r : ℕ), Banded r a ∧ Valid k a ∧ Stable k g a ∧
      Stable k (twice f a) l := by
  obtain ⟨v,hg⟩ := P.parts (P.endpoints h).1
  have hv : Valid k (fun z : Unit × Torus (d+1) => g z.2) :=
    ⟨hg.1.comp continuous_snd,fun z => hg.2 z.2⟩
  obtain ⟨b,q,hq,hb,e⟩ := deform D hv
  let a := fun z => q ((),z)
  have ha : Continuous a := hq.comp (continuous_const.prodMk continuous_id)
  have s : Stable k g a := P.ofPath (segment hg.1 ha (fun z => e ((),z)))
  have t := P.symm s
  exact ⟨a,b,hb (),(P.endpoints s).2,s,P.trans (P.add (P.add (P.refl (P.parts v).1) t) t) h⟩

theorem main (P : Paths) (H : Bands) (D : Density) : Approximation :=
  ⟨hermitian D,common H D,replace P D⟩

end Lau.PfApproximation
end

section
noncomputable section
namespace Lau.PfRanks
open Matrix Module

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem traceRank (E : Sq ι) (hE : E * E = E) : E.trace = (E.rank : ℂ) := by
  have he : IsIdempotentElem E.toLin' := by
    change E.toLin'.comp E.toLin' = E.toLin'
    rw [← Matrix.toLin'_mul, hE]
  rw [← E.trace_toLin'_eq]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem E.toLin').mpr he).trace

theorem pathRank (p : unitInterval → Sq ι) (hp : Continuous p)
    (he : ∀ t, p t * p t = p t) : (p 0).rank = (p 1).rank := by
  have hf := (Set.finite_Iic (Fintype.card ι)).image (Nat.cast : ℕ → ℂ)
  have hm : Set.MapsTo (fun t => (p t).trace) Set.univ
      ((Nat.cast : ℕ → ℂ) '' Set.Iic (Fintype.card ι)) := fun t _ =>
    ⟨(p t).rank, (p t).rank_le_card_width, (traceRank _ (he t)).symm⟩
  have eq := isPreconnected_univ.constant_of_mapsTo hf.isDiscrete
    hp.matrix_trace.continuousOn hm (Set.mem_univ 0) (Set.mem_univ 1)
  exact Nat.cast_injective (R := ℂ)
    ((traceRank _ (he 0)).symm.trans (eq.trans (traceRank _ (he 1))))

omit [DecidableEq ι] [DecidableEq κ] in
theorem sumRank (E : Sq ι) (F : Sq κ) : (diagSum E F).rank = E.rank + F.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ ℂ ℂ
  let U := E.mulVecLin.range
  let V := F.mulVecLin.range
  let q : (U.prod V) ≃ₗ[ℂ] U × V :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eq : e.toLinearMap.comp (diagSum E F).mulVecLin =
      (E.mulVecLin.prodMap F.mulVecLin).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    change e ((fromBlocks E 0 0 F) *ᵥ x) = (E *ᵥ (e x).1, F *ᵥ (e x).2)
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  unfold Matrix.rank
  rw [← e.finrank_map_eq, ← LinearMap.range_comp, eq,
    LinearMap.range_comp_of_range_eq_top _ e.range, LinearMap.range_prodMap]
  exact q.finrank_eq.trans (Module.finrank_prod ..)

theorem main : Ranks := ⟨traceRank, pathRank, sumRank⟩

end Lau.PfRanks
end
end

section
noncomputable section
namespace Lau.PfSigns
open Matrix
open scoped ComplexOrder

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]

structure StrictOn (E H : Sq ι) : Prop where
  herm : H.IsHermitian
  pos : ∀ x, x ≠ 0 → E *ᵥ x = x → 0 < form H x
  neg : ∀ x, x ≠ 0 → E *ᵥ x = 0 → form H x < 0

omit [DecidableEq ι] in
theorem nullPair {H : Sq ι} (hh : H.IsHermitian) (x y : ι → ℂ)
    (hz : H *ᵥ (x + y) = 0) : form H x = form H y := by
  have hc : (star x ⬝ᵥ H *ᵥ y).re = (star y ⬝ᵥ H *ᵥ x).re := by
    rw [star_dotProduct x, star_mulVec, hh.eq, ← dotProduct_mulVec, Complex.star_def,
      Complex.conj_re]
  have hp : (star (x - y) ⬝ᵥ H *ᵥ (x + y)).re = 0 := by simp [hz]
  rw [star_sub, sub_dotProduct, mulVec_add, dotProduct_add, dotProduct_add,
    Complex.sub_re, Complex.add_re, Complex.add_re] at hp
  unfold form
  linarith

theorem StrictOn.good {E H : Sq ι} (hS : StrictOn E H) (he : E * E = E) :
    Good .even H := by
  refine ⟨mulVec_injective_iff_isUnit.mp ?_, fun _ => hS.herm⟩
  intro a b hab
  let x := E *ᵥ (a - b)
  let y := (a - b) - x
  have hx : E *ᵥ x = x := by unfold x; rw [mulVec_mulVec, he]
  have hy : E *ᵥ y = 0 := by unfold y; rw [mulVec_sub, hx]; exact sub_self x
  have hxy : x + y = a - b := add_sub_cancel ..
  have eq := nullPair hS.herm x y (by rw [hxy, mulVec_sub, hab, sub_self])
  have hx0 : x = 0 := by
    by_contra hn
    have hp := hS.pos x hn hx
    by_cases h0 : y = 0
    · rw [eq, h0] at hp
      simp [form] at hp
    · exact (hS.neg y h0 hy).not_ge (eq ▸ hp.le)
  have hy0 : y = 0 := by
    by_contra hn
    have hm := hS.neg y hn hy
    rw [← eq, hx0] at hm
    simp [form] at hm
  exact sub_eq_zero.mp (by rw [← hxy, hx0, hy0, add_zero])

theorem strictH (E : Sq ι) : StrictOn E (h E) := by
  have hf (x : ι → ℂ) : form (h E) x =
      (star x ⬝ᵥ E *ᵥ x).re + (star (E *ᵥ x) ⬝ᵥ x).re - (star x ⬝ᵥ x).re := by
    rw [form, h, sub_mulVec, add_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_mulVec _ Eᴴ, ← star_mulVec, Complex.sub_re, Complex.add_re]
  have hp (x : ι → ℂ) (hx : x ≠ 0) : 0 < (star x ⬝ᵥ x).re :=
    (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hx)).1
  refine ⟨(isHermitian_add_transpose_self E).sub isHermitian_one, ?_, ?_⟩
  · intro x hx he
    rw [hf, he, add_sub_cancel_right]
    exact hp x hx
  · intro x hx he
    simp [hf, he, hp x hx]

theorem validH {E : X → Sq ι} (hc : Continuous E) (he : ∀ x, E x * E x = E x) :
    Valid .even (fun x => h (E x)) :=
  ⟨(hc.add hc.matrix_conjTranspose).sub continuous_const,
    fun x => (strictH _).good (he x)⟩

omit [DecidableEq ι] in
theorem lineForm (H K : Sq ι) (a b : ℝ) (x : ι → ℂ) :
    form (a • H + b • K) x = a * form H x + b * form K x := by
  simp only [form, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    Complex.add_re, Complex.smul_re, smul_eq_mul]

omit [DecidableEq ι] in
theorem StrictOn.line {E H K : Sq ι} (hH : StrictOn E H) (hK : StrictOn E K)
    (t : unitInterval) : StrictOn E ((1 - (t : ℝ)) • H + (t : ℝ) • K) := by
  have hp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      0 < (1 - (t : ℝ)) * a + (t : ℝ) * b := by
    rcases t.property.1.eq_or_lt with ht | ht
    · simpa [← ht] using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) ha.le)
        (mul_pos ht hb)
  refine ⟨(hH.herm.smul (star_trivial _)).add (hK.herm.smul (star_trivial _)), ?_, ?_⟩
  · intro x hx he
    rw [lineForm]
    exact hp (hH.pos x hx he) (hK.pos x hx he)
  · intro x hx he
    rw [lineForm]
    apply neg_pos.mp
    rw [neg_add, ← mul_neg, ← mul_neg]
    exact hp (neg_pos.mpr (hH.neg x hx he)) (neg_pos.mpr (hK.neg x hx he))

theorem segment {E H : X → Sq ι} (hc : Continuous E) (he : ∀ x, E x * E x = E x)
    (hd : Continuous H) (hs : ∀ x, StrictOn (E x) (H x)) :
    Connects .even H (fun x => h (E x))
      (fun tx => (1 - (tx.1 : ℝ)) • H tx.2 + (tx.1 : ℝ) • h (E tx.2)) := by
  have ht : Continuous (fun tx : unitInterval × X => (tx.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  refine ⟨⟨?_, fun tx => ((hs tx.2).line (strictH _) tx.1).good (he tx.2)⟩, ?_, ?_⟩
  · exact ((continuous_const.sub ht).smul (hd.comp continuous_snd)).add
      (ht.smul ((validH hc he).1.comp continuous_snd))
  · intro x; simp
  · intro x; simp

end Lau.PfSigns
end
end

section
noncomputable section
namespace Lau.PfSigns
open Matrix

variable {ι κ X : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace X]

-- Since ED = DF and LE = FL, the normalized factors ED and LE are EDF and FLE.
def turn (E : Sq ι) (D : Matrix ι κ ℂ) (L : Matrix κ ι ℂ) (a : ℝ) : Sq (ι ⊕ κ) :=
  fromRows (Real.cos a • E) (Real.sin a • (L * E)) *
    fromCols (Real.cos a • E) (Real.sin a • (E * D))

omit [DecidableEq ι] [DecidableEq κ] in
theorem turnIdem (E : Sq ι) (D : Matrix ι κ ℂ) (L : Matrix κ ι ℂ)
    (he : E * E = E) (hdl : D * L = E) (a : ℝ) :
    turn E D L a * turn E D L a = turn E D L a := by
  have hdl' : (E * D) * (L * E) = E := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hdl, he, he]
  have hcs : Real.cos a * Real.cos a + Real.sin a * Real.sin a = 1 := by
    simpa only [sq] using Real.cos_sq_add_sin_sq a
  unfold turn
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (fromRows _ _), fromCols_mul_fromRows,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    he, hdl', smul_smul, smul_smul, ← add_smul, hcs, one_smul,
    fromRows_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc L, he]

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
theorem turnCont {E : X → Sq ι} {D : X → Matrix ι κ ℂ} {L : X → Matrix κ ι ℂ}
    {a : X → ℝ} (he : Continuous E) (hd : Continuous D) (hl : Continuous L)
    (ha : Continuous a) : Continuous fun x => turn (E x) (D x) (L x) (a x) := by
  simp only [turn, fromRows_mul_fromCols]
  have hc := (Real.continuous_cos.comp ha).smul he
  have hs := (Real.continuous_sin.comp ha).smul (hl.matrix_mul he)
  have ht := (Real.continuous_sin.comp ha).smul (he.matrix_mul hd)
  exact (hc.matrix_mul hc).matrix_fromBlocks (hc.matrix_mul ht)
    (hs.matrix_mul hc) (hs.matrix_mul ht)

omit [Fintype ι] [Fintype κ] in
theorem hDiag (E : Sq ι) (F : Sq κ) : h (diagSum E F) = diagSum (h E) (h F) := by
  ext (i | i) (j | j) <;> simp [h, diagSum, Matrix.one_apply]

theorem exchange (P : Paths) {E : X → Sq ι} {F : X → Sq κ}
    (D : X → Matrix ι κ ℂ) (L : X → Matrix κ ι ℂ) (hd : Continuous D) (hl : Continuous L)
    (he : ∀ x, E x * E x = E x) (hf : ∀ x, F x * F x = F x)
    (hdl : ∀ x, D x * L x = E x) (hld : ∀ x, L x * D x = F x) :
    Stable .even (fun x => h (E x)) (fun x => h (F x)) := by
  have ce : Continuous E := (hd.matrix_mul hl).congr hdl
  have cf : Continuous F := (hl.matrix_mul hd).congr hld
  let a : unitInterval × X → ℝ := fun tx => (tx.1 : ℝ) * (Real.pi / 2)
  let R := fun tx : unitInterval × X => turn (E tx.2) (D tx.2) (L tx.2) (a tx)
  have cr : Continuous R := turnCont (ce.comp continuous_snd) (hd.comp continuous_snd)
    (hl.comp continuous_snd) ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have vr := validH cr (fun tx => turnIdem _ _ _ (he tx.2) (hdl tx.2) _)
  have hz (μ : Type) [Fintype μ] [DecidableEq μ] : Good .even (h (0 : Sq μ)) :=
    (strictH _).good (zero_mul _)
  have left := P.discard (validH ce he) (hz κ)
  have right := P.discard (validH cf hf) (hz ι)
  have perm := P.perm (Equiv.sumComm κ ι) (P.endpoints right).1
  refine P.trans (P.symm left) (P.trans (P.ofPath (p := fun tx => h (R tx)) ?_)
    (P.trans (P.symm perm) right))
  refine ⟨vr, ?_, ?_⟩
  · intro x
    have h0 : R (0, x) = diagSum (E x) (0 : Sq κ) := by
      simp only [R, turn, fromRows_mul_fromCols]
      simp [a, he, diagSum]
    exact (congrArg h h0).trans (hDiag _ _)
  · intro x
    have hle : (L x * E x) * (E x * D x) = F x := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E x), he, ← Matrix.mul_assoc,
        ← hdl x, ← Matrix.mul_assoc, hld, Matrix.mul_assoc, hld, hf]
    have h1 : R (1, x) = diagSum (0 : Sq ι) (F x) := by
      simp only [R, turn, fromRows_mul_fromCols]
      simp [a, Real.cos_pi_div_two,
        Real.sin_pi_div_two, hle, diagSum]
    refine (congrArg h h1).trans ((hDiag _ _).trans ?_)
    exact (fromBlocks_submatrix_sum_swap_sum_swap (h (F x)) 0 0 (h (0 : Sq ι))).symm

theorem main (P : Paths) : Signs where
  valid := validH
  signs := by
    intro ι X _ _ _ E H hc he hd hh hp hn
    have hs : ∀ x, StrictOn (E x) (H x) := fun x => ⟨hh x, hp x, hn x⟩
    have seg := segment hc he hd hs
    exact ⟨⟨hd, fun x => (hs x).good (he x)⟩, P.ofPath seg, seg⟩
  swap := exchange P

end Lau.PfSigns
end
end

section
noncomputable section
namespace Lau.PfFreeImage
open OMA.S_mo_514693 Matrix

variable {d : ℕ} {ι κ : Type}

theorem transport (S : Splitting) [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι (Laurent d)) (he : E * E = E) :
    ∃ (k m : ℕ) (Z : Matrix (ι ⊕ Fin k) (Fin m) (Laurent d))
      (L : Matrix (Fin m) (ι ⊕ Fin k) (Laurent d)),
      Z * L = Matrix.fromBlocks E 0 0 1 ∧ L * Z = 1 := by
  let e := Fintype.equivFin ι
  let A := E.submatrix e.symm e.symm
  have ha : A * A = A := by
    unfold A
    rw [submatrix_mul_equiv, he]
  obtain ⟨k, m, Z, L, hZ, hL⟩ := S d _ A ha
  let f := Equiv.sumCongr e (Equiv.refl (Fin k))
  let g := Equiv.refl (Fin m)
  refine ⟨k, m, Z.submatrix f g, L.submatrix g f, ?_, ?_⟩
  · rw [submatrix_mul_equiv, hZ]
    ext (i | i) (j | j) <;> simp [f, A]
  · rw [submatrix_mul_equiv, hL, submatrix_one_equiv]

theorem evZero (D : Dictionary) (z : Torus d) :
    ev (0 : Matrix ι κ (Laurent d)) z = 0 := by
  obtain ⟨φ, hφ⟩ := D.hom z
  ext i j
  change evalLaurent (point z) 0 = 0
  rw [← hφ, map_zero]

theorem evOne (D : Dictionary) [DecidableEq ι] (z : Torus d) :
    ev (1 : Matrix ι ι (Laurent d)) z = 1 := by
  obtain ⟨φ, hφ⟩ := D.hom z
  ext i j
  simp [ev, Matrix.one_apply, ← hφ, apply_ite φ]

theorem hEnlarged [DecidableEq ι] [DecidableEq κ] (E : Sq ι) :
    h (diagSum E (1 : Sq κ)) = diagSum (h E) (1 : Sq κ) := by
  ext (i | i) (j | j) <;> simp [h, diagSum, Matrix.one_apply, eq_comm]

theorem toConstant (D : Dictionary) (T : Extraction) (P : Paths) (H : Signs)
    (S : Splitting) [Fintype ι] [DecidableEq ι] {E : Fam d ι}
    (hl : IsLaurent E) (he : ∀ z, E z * E z = E z) :
    Stable .even (fun z => h (E z)) (trivialF d) := by
  obtain ⟨A, rfl⟩ := hl
  have ha : A * A = A := by
    apply T.faithful
    funext z
    rw [D.mul, he]
  obtain ⟨k, m, Z, L, hZ, hL⟩ := transport S A ha
  let B := fun z => diagSum (ev A z) (1 : Sq (Fin k))
  have hz (z : Torus d) : ev Z z * ev L z = B z := by
    rw [← D.mul, hZ, D.blocks, evZero D, evZero D, evOne D]
    rfl
  have hr (z : Torus d) : ev L z * ev Z z = 1 := by
    rw [← D.mul, hL, evOne D]
  have hb (z : Torus d) : B z * B z = B z := by
    rw [← hz, ← Matrix.mul_assoc, Matrix.mul_assoc (ev Z z) (ev L z), hr, Matrix.mul_one]
  have hs := H.swap (ev Z) (ev L) (D.cont Z) (D.cont L) hb
    (F := fun _ => 1) (fun _ => one_mul _) hz hr
  have hi (n : ℕ) : Good .even (1 : Sq (Fin n)) := ⟨isUnit_one, fun _ => isHermitian_one⟩
  have hv := H.valid (D.cont A) he
  have heq : (fun z => h (B z)) =
      plusF (fun z => h (ev A z)) (fun _ => (1 : Sq (Fin k))) :=
    funext fun z => hEnlarged _
  rw [heq, show h (1 : Sq (Fin m)) = 1 by simp [h]] at hs
  exact P.trans (P.symm (P.discard hv (hi k))) (P.trans hs (P.constants (hi m) (hi 1)))

theorem main (D : Dictionary) (T : Extraction) (P : Paths) (H : Signs) (S : Splitting) :
    FreeImage where
  split := transport S
  constant := toConstant D T P H S

end Lau.PfFreeImage
end
end

section
noncomputable section
namespace Lau.PfDictionary
open OMA.S_mo_514693 Matrix AddMonoidAlgebra

variable {d : ℕ} {ι κ μ : Type}

def splitExp (d : ℕ) : (Fin (d+1) → ℤ) ≃+ ℤ × (Fin d → ℤ) where
  toEquiv := (Fin.snocEquiv (fun _ : Fin (d+1) => ℤ)).symm
  map_add' _ _ := rfl

def charHom (z : Torus d) : Multiplicative (Fin d → ℤ) →* ℂ where
  toFun a := ∏ i, (z i : ℂ) ^ a.toAdd i
  map_one' := by change (∏ i, (z i : ℂ) ^ (0 : ℤ)) = 1; simp
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ =>
      zpow_add₀ (Circle.coe_ne_zero (z i)) (a.toAdd i) (b.toAdd i)

def evalHom (z : Torus d) : Laurent d →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ _ (charHom z)

theorem eval_eq (z : Torus d) (p : Laurent d) :
    evalHom z p = evalLaurent (point z) p := rfl

theorem star_eval (z : Torus d) (p : Laurent d) :
    evalLaurent (point z) (starLaurent p) = star (evalLaurent (point z) p) := by
  rw [← eval_eq]
  unfold starLaurent evalLaurent Finsupp.sum
  rw [map_sum, star_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [evalHom, AddMonoidAlgebra.lift_single, smul_eq_mul, star_mul, star_prod, mul_comm]
  congr 1
  change (∏ i, (z i : ℂ) ^ (-a i)) = ∏ i, star ((z i : ℂ) ^ a i)
  apply Finset.prod_congr rfl
  intro i _
  rw [star_zpow₀, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, _root_.inv_zpow, _root_.zpow_neg]

theorem cont_ev (F : Matrix ι κ (Laurent d)) : Continuous (ev F) := by
  apply continuous_matrix
  intro i j
  simp only [ev, Matrix.map_apply, evalLaurent, point, Finsupp.sum]
  apply continuous_finsetSum
  intro a _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro k _
  exact (continuous_subtype_val.comp (continuous_apply k)).zpow₀ _
    (fun z => Or.inl (Circle.coe_ne_zero (z k)))

theorem ev_mul [Fintype κ] (F : Matrix ι κ (Laurent d)) (G : Matrix κ μ (Laurent d))
    (z : Torus d) : ev (F * G) z = ev F z * ev G z := by
  ext i j
  simp only [ev, Matrix.map_apply, Matrix.mul_apply, ← eval_eq, map_sum, map_mul]

theorem main : Dictionary where
  domain _ := inferInstance
  split d := by
    refine ⟨(domCongr ℂ ℂ (splitExp d)).toRingEquiv.trans curryRingEquiv, ?_⟩
    intro a c
    rw [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
      domCongr_single]
    exact curryRingEquiv_single _ _ _
  hom z := ⟨evalHom z, eval_eq z⟩
  starEval := star_eval
  cont := cont_ev
  mul := ev_mul
  blocks F G H L z := by ext (i|i) (j|j) <;> rfl
  adjoint F z := by ext i j; exact star_eval z (F j i)
  unit {d ι} _ _ {F} hF := by
    refine ⟨cont_ev F, fun z => ⟨?_, by simp⟩⟩
    exact hF.map (evalHom z).toRingHom.mapMatrix

end Lau.PfDictionary
end

section
noncomputable section
namespace Lau.PfExtraction
open OMA.S_mo_514693 Matrix
open AddMonoidAlgebra (single)

variable {d : ℕ} {ι κ : Type} (D : Dictionary) (W : Fourier)

def split (D : Dictionary) (d : ℕ) := (D.split d).choose

theorem single_eval {n : ℕ} (z : Torus n) (a : Fin n → ℤ) (c : ℂ) :
    evalLaurent (point z) (single a c) = c * ∏ i, (z i : ℂ) ^ a i := by
  simp [evalLaurent, point]

theorem unsplit (z : Torus d) (w : Circle) (j : ℤ) (p : Laurent d) :
    evalLaurent (point (append z w)) ((split D d).symm (single j p)) =
      (w : ℂ) ^ j * evalLaurent (point z) p := by
  obtain ⟨f,hf⟩ := D.hom (append z w)
  obtain ⟨g,hg⟩ := D.hom z
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [← hf, ← hg]
  | add x y hx hy =>
    simp only [AddMonoidAlgebra.single_add, map_add, ← hf, ← hg, mul_add] at hx hy ⊢
    rw [hx, hy]
  | single a c =>
    have he : (split D d).symm (single j (single a c)) =
        single (Fin.snoc (α := fun _ => ℤ) a j) c := by
      apply (split D d).injective
      rw [RingEquiv.apply_symm_apply, split, (D.split d).choose_spec]
      simp
    rw [he, single_eval, single_eval, Fin.prod_univ_castSucc]
    simp [append, mul_comm, mul_left_comm]

def bound (D : Dictionary) (p : Laurent (d+1)) :=
  ((split D d p).coeff.support).sup Int.natAbs

theorem expand (p : Laurent (d+1)) (z : Torus d) (w : Circle) {b : ℕ}
    (hb : bound D p ≤ b) :
    evalLaurent (point (append z w)) p =
      ∑ j ∈ Finset.Icc (-(b : ℤ)) b, (w : ℂ) ^ j *
        evalLaurent (point z) ((split D d p).coeff j) := by
  have hs : (split D d p).coeff.support ⊆ Finset.Icc (-(b : ℤ)) b := by
    intro j hj
    have h : j.natAbs ≤ b := le_trans (Finset.le_sup (f := Int.natAbs) hj) hb
    rw [Finset.mem_Icc]
    omega
  have hp : p = (split D d).symm (∑ j ∈ Finset.Icc (-(b : ℤ)) b,
      single j ((split D d p).coeff j)) := by
    apply (split D d).injective
    rw [RingEquiv.apply_symm_apply]
    exact (AddMonoidAlgebra.sum_coeff_single (split D d p)).symm.trans
      (Finset.sum_subset hs fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj])
  obtain ⟨f,hf⟩ := D.hom (append z w)
  conv_lhs => rw [hp, ← hf, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hf, unsplit]

include W in
theorem recover (p : Laurent (d+1)) (z : Torus d) (k : ℤ) :
    mean (fun w => (w : ℂ) ^ (-k) * evalLaurent (point (append z w)) p) =
      evalLaurent (point z) ((split D d p).coeff k) := by
  let b := bound D p + k.natAbs
  let a : ℤ → Sq (Fin 1) := fun j _ _ => evalLaurent (point z) ((split D d p).coeff j)
  have hk : -(b : ℤ) ≤ k ∧ k ≤ b := by unfold b; omega
  have h := W.extract (-(b : ℤ)) b a k
  rw [if_pos hk] at h
  have h' := congrArg (fun M : Sq (Fin 1) => M 0 0) h
  simp only [coeff, Matrix.sum_apply, a] at h'
  simp_rw [expand D p z _ (show bound D p ≤ b by unfold b; omega)]
  exact h'

include D W in
theorem inject (n : ℕ) (p q : Laurent n)
    (h : ∀ z : Torus n, evalLaurent (point z) p = evalLaurent (point z) q) : p = q := by
  induction n with
  | zero =>
    have h0 (r : Laurent 0) : evalLaurent (point (1 : Torus 0)) r = r.coeff 0 := by
      obtain ⟨f,hf⟩ := D.hom (1 : Torus 0)
      induction r using AddMonoidAlgebra.induction_linear with
      | zero => simp [← hf]
      | add x y hx hy => rw [← hf, map_add, hf, hf, hx, hy]; rfl
      | single a c => rw [Subsingleton.elim a 0, single_eval]; simp
    have ht := h 1
    rw [h0, h0] at ht
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro a
    rw [Subsingleton.elim a 0]
    exact ht
  | succ n ih =>
    apply (split D n).injective
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro j
    apply ih
    intro z
    rw [← recover D W, ← recover D W]
    simp_rw [h]

theorem main (D : Dictionary) (W : Fourier) : Extraction where
  faithful {d ι κ} F G he := by
    ext1 i j
    exact inject D W d _ _ fun z => congrArg (fun M : Matrix ι κ ℂ => M i j) (congrFun he z)
  band {d ι κ} _ _ F := by
    let b := Finset.univ.sup (fun i => Finset.univ.sup (fun j => bound D (F i j))) + 1
    refine ⟨b, by unfold b; omega, fun z => ⟨fun j i k =>
      evalLaurent (point z) ((split D d (F i k)).coeff j), ?_⟩⟩
    intro w
    ext i k
    rw [Matrix.sum_apply]
    apply expand D
    exact le_trans (Finset.le_sup (f := fun j => bound D (F i j)) (Finset.mem_univ k))
      (le_trans (Finset.le_sup (f := fun l => Finset.univ.sup (fun j => bound D (F l j)))
        (Finset.mem_univ i)) (Nat.le_succ _))
  extract {d ι κ} F j := by
    refine ⟨fun i k => (split D d (F i k)).coeff j, ?_⟩
    funext z
    ext i k
    exact (recover D W (F i k) z j).symm

end Lau.PfExtraction
end

section
noncomputable section
namespace Lau.PfExtension
open OMA.S_mo_514693 Matrix
variable {d : ℕ} {ι κ μ : Type} (D : Dictionary) (E : Extraction)

include D in
theorem eval_one [DecidableEq ι] (z : Torus d) :
    ev (1 : Matrix ι ι (Laurent d)) z = 1 := by
  obtain ⟨f,h⟩ := D.hom z
  exact Matrix.map_one _ (h 0 ▸ map_zero f) (h 1 ▸ map_one f)

include D E in
theorem rev [Fintype κ] (M : Matrix ι κ (Laurent d)) (N : Matrix κ μ (Laurent d)) :
    adj (M * N) = adj N * adj M := by
  apply E.faithful
  funext z
  rw [D.adjoint, D.mul, conjTranspose_mul, D.mul, D.adjoint, D.adjoint]

include D E in
theorem flip_twice (M : Matrix ι κ (Laurent d)) : adj (adj M) = M := by
  apply E.faithful
  funext z
  rw [D.adjoint, D.adjoint, conjTranspose_conjTranspose]

include D E in
theorem adj_one [DecidableEq ι] : adj (1 : Matrix ι ι (Laurent d)) = 1 := by
  apply E.faithful
  funext z
  rw [D.adjoint, eval_one D, conjTranspose_one]

theorem adj_cols (M : Matrix ι κ (Laurent d)) (N : Matrix ι μ (Laurent d)) :
    adj (fromCols M N) = fromRows (adj M) (adj N) := by
  ext1 (i|i) j <;> rfl

theorem adj_rows (M : Matrix κ ι (Laurent d)) (N : Matrix μ ι (Laurent d)) :
    adj (fromRows M N) = fromCols (adj M) (adj N) := by
  ext1 i (j|j) <;> rfl

variable [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι (Laurent d))
  (hp : adj B * B = 2 * (1 : Matrix ι ι (Laurent d)) + adj A * A)

def frame := fromCols (colsY A B) (colV A B)

include hp in
theorem unit_frame : IsUnit (frame A B) := by
  let e : (ι ⊕ ι) ⊕ ι ≃ (ι ⊕ ι) ⊕ ι :=
    (Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _).symm
  have hr : (frame A B).submatrix e (Equiv.refl _) =
      fromBlocks 1 (fromRows A B) (fromCols (-adj A) (adj B)) 1 := by
    ext1 ((i|i)|i) ((j|j)|j) <;>
      simp [e, frame, colsY, colV, Matrix.one_apply]
  let : Invertible (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) (Laurent d)) := isUnit_one.invertible
  rw [← isUnit_submatrix_equiv e (Equiv.refl _), hr,
    isUnit_fromBlocks_iff_of_invertible₁₁, invOf_one, Matrix.mul_one,
    fromCols_mul_fromRows, hp, neg_mul, two_mul]
  convert (isUnit_one.neg : IsUnit (-(1 : Matrix ι ι (Laurent d)))) using 1
  abel

include D in
theorem eval_sig [DecidableEq κ] (z : Torus d) :
    ev (signature ι κ) z = signature ι κ := by
  obtain ⟨f,h⟩ := D.hom z
  unfold signature diagSum
  rw [D.blocks, eval_one D]
  congr 1
  · ext i j
    change evalLaurent (point z) (-((1 : Matrix κ κ (Laurent d)) i j)) = -((1 : Sq κ) i j)
    rw [← h, map_neg]
    exact congrArg Neg.neg (congrArg (fun M : Sq κ => M i j) (show (1 : Matrix κ κ
      (Laurent d)).map f = 1 from Matrix.map_one _ (map_zero f) (map_one f)))

include D E in
theorem adj_sig [DecidableEq κ] :
    adj (signature ι κ : Matrix _ _ (Laurent d)) = signature ι κ := by
  apply E.faithful
  funext z
  rw [D.adjoint, eval_sig D]
  simp [signature, diagSum, fromBlocks_conjTranspose]

include D E in
theorem self_gram : adj (gramG A B) = gramG A B := by
  unfold gramG
  rw [rev D E, rev D E, adj_sig D E, flip_twice D E, Matrix.mul_assoc]

include D E hp in
theorem congr_frame :
    adj (frame A B) * signature (ι ⊕ ι) ι * frame A B =
      diagSum (gramG A B) (-1) := by
  let J := (signature (ι ⊕ ι) ι : Matrix _ _ (Laurent d))
  have hx : adj (colV A B) * J * colsY A B = 0 := by
    simp only [colV, colsY, J, signature, diagSum, adj_rows, adj_one D E,
      fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero,
      mul_neg, fromCols_mul_fromRows]
    simp
    ext1 i (j|j) <;> simp
  have hy := congrArg adj hx
  rw [rev D E, rev D E, flip_twice D E, show adj J = J from adj_sig D E,
    ← Matrix.mul_assoc] at hy
  have hz : adj (0 : Matrix ι (ι ⊕ ι) (Laurent d)) = 0 := by
    ext1 i j
    simp [adj, starLaurent]
  rw [hz] at hy
  have hv : adj (colV A B) * J * colV A B = -1 := by
    simp only [colV, J, signature, diagSum, adj_rows, adj_one D E,
      fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero,
      mul_neg, fromCols_mul_fromRows, neg_mul, hp, two_mul]
    abel
  unfold frame
  rw [adj_cols, fromRows_mul, fromRows_mul_fromCols, hx, hy, hv]
  rfl

include D E hp in
theorem unit_gram : IsUnit (gramG A B) := by
  have hu := unit_frame A B hp
  have ha : IsUnit (adj (frame A B)) := by
    have h := congrArg adj hu.unit.mul_inv
    rw [rev D E, adj_one D E] at h
    exact isUnit_of_mul_isUnit_right (h.symm ▸ isUnit_one : IsUnit (adj (↑hu.unit⁻¹) *
      adj (frame A B)))
  have hj : IsUnit (signature (ι ⊕ ι) ι : Matrix _ _ (Laurent d)) :=
    isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one.neg⟩
  have h := (ha.mul hj).mul hu
  rw [congr_frame D E A B hp] at h
  exact (isUnit_fromBlocks_zero₂₁.mp h).1

end Lau.PfExtension
end

section
noncomputable section
namespace Lau.PfExtension
open OMA.S_mo_514693 Matrix
open scoped ComplexOrder

variable {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem positive (M : Sq (κ ⊕ ι)) (T : Sq κ) (hu : IsUnit M)
    (hb : IsUnit M.toBlocks₂₂) (ht : T.IsHermitian)
    (h : Mᴴ * signature κ ι * M = diagSum T (-1)) : T.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos ht
  intro x hx
  let y := M.toBlocks₂₂⁻¹ *ᵥ (-(M.toBlocks₂₁ *ᵥ x))
  let v := Sum.elim x y
  have hv : v ≠ 0 := fun he => hx (funext fun i => congrFun he (.inl i))
  have hm : M *ᵥ v ≠ 0 := fun he =>
    hv (mulVec_injective_of_isUnit hu (he.trans (mulVec_zero M).symm))
  let u := M.toBlocks₁₁ *ᵥ x + M.toBlocks₁₂ *ᵥ y
  have hz : M *ᵥ v = Sum.elim u 0 := by
    have hy : M.toBlocks₂₂ *ᵥ y = -(M.toBlocks₂₁ *ᵥ x) := by
      unfold y
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hb), one_mulVec]
    conv_lhs => rw [← M.fromBlocks_toBlocks, fromBlocks_mulVec]
    change Sum.elim u (M.toBlocks₂₁ *ᵥ x + M.toBlocks₂₂ *ᵥ y) = _
    rw [hy, add_neg_cancel]
  have hj : (signature κ ι : Sq _) *ᵥ (M *ᵥ v) = M *ᵥ v := by
    rw [hz, signature, diagSum, fromBlocks_mulVec]
    change Sum.elim (1 *ᵥ u + (0 : Matrix κ ι ℂ) *ᵥ 0)
      ((0 : Matrix ι κ ℂ) *ᵥ u + (-1 : Sq ι) *ᵥ 0) = _
    simp
  have hp : 0 < star v ⬝ᵥ (diagSum T (-1) *ᵥ v) := by
    rw [← h, ← mulVec_mulVec, ← mulVec_mulVec, hj, dotProduct_mulVec, ← star_mulVec]
    simpa using (PosDef.one : (1 : Sq (κ ⊕ ι)).PosDef).dotProduct_mulVec_pos hm
  rw [diagSum, fromBlocks_mulVec] at hp
  change 0 < star (Sum.elim x y) ⬝ᵥ Sum.elim (T *ᵥ x + (0 : Matrix κ ι ℂ) *ᵥ y)
    ((0 : Matrix ι κ ℂ) *ᵥ x + (-1 : Sq ι) *ᵥ y) at hp
  simp only [Function.star_sumElim, zero_mulVec, add_zero, zero_add, neg_mulVec,
    one_mulVec, sumElim_dotProduct_sumElim, dotProduct_neg] at hp
  rw [← sub_eq_add_neg, sub_pos] at hp
  have hy : 0 ≤ star y ⬝ᵥ y := by
    simp
  exact hy.trans_lt hp

variable (D : Dictionary) (E : Extraction) (A B : Matrix ι ι (Laurent d))
  (hp : adj B * B = 2 * (1 : Matrix ι ι (Laurent d)) + adj A * A)

include D E hp in
theorem torus_pos (z : Torus d) : (ev (gramG A B) z).PosDef := by
  obtain ⟨f,hf⟩ := D.hom z
  have he : (ev B z)ᴴ * ev B z = 1 + 1 + (ev A z)ᴴ * ev A z := by
    rw [← D.adjoint, ← D.mul, hp, two_mul, ← D.adjoint, ← D.mul]
    ext i j
    simp only [ev, Matrix.map_apply, Matrix.add_apply, ← hf, map_add]
    have ho := congrArg (fun M : Sq ι => M i j) (eval_one D (ι := ι) z)
    simp only [ev, Matrix.map_apply, ← hf] at ho
    rw [ho]
  have hb : IsUnit (ev B z) := by
    apply isUnit_of_mul_isUnit_right (x := (ev B z)ᴴ)
    rw [he]
    exact ((PosDef.one.add PosDef.one).add_posSemidef
      (posSemidef_conjTranspose_mul_self _)).isUnit
  apply positive (ev (frame A B) z) _ ((D.unit (unit_frame A B hp)).2 z).1 hb
  · exact (D.adjoint _ _).symm.trans (congrArg (fun M => ev M z) (self_gram D E A B))
  · rw [← D.adjoint, ← eval_sig D, ← D.mul, ← D.mul, congr_frame D E A B hp,
      diagSum, D.blocks]
    have hs := eval_sig D (ι := ι ⊕ ι) (κ := ι) z
    unfold signature diagSum at hs
    rw [D.blocks] at hs
    rw [show ev (-1 : Matrix ι ι (Laurent d)) z = -1 by
      simpa using congrArg Matrix.toBlocks₂₂ hs]
    rfl

include D E hp in
theorem complete (C : Matrix (ι ⊕ ι) (ι ⊕ ι) (Laurent d)) (hc : IsUnit C)
    (he : gramG A B = adj C * C) :
    ∃ U : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) (Laurent d),
      adj U * signature (ι ⊕ ι) ι * U = signature (ι ⊕ ι) ι ∧ U.toBlocks₂₂ = B := by
  let N := (↑hc.unit⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) (Laurent d))
  let P := diagSum N (1 : Matrix ι ι (Laurent d))
  have hn : C * N = 1 := hc.unit.mul_inv
  have ha : adj P = diagSum (adj N) 1 := by
    have ho := adj_one D E (d := d) (ι := ι)
    ext1 (i|i) (j|j)
    · rfl
    · simp [P, diagSum, adj, starLaurent]
    · simp [P, diagSum, adj, starLaurent]
    · exact congrArg (fun M : Matrix ι ι (Laurent d) => M i j) ho
  refine ⟨frame A B * P, ?_, ?_⟩
  · rw [rev D E, Matrix.mul_assoc (adj P), ← Matrix.mul_assoc _ (frame A B) P,
      Matrix.mul_assoc (adj P) _ (frame A B), congr_frame D E A B hp, ha]
    simp only [P, signature, diagSum, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
    rw [he, ← Matrix.mul_assoc, ← rev D E, hn, adj_one D E, Matrix.one_mul, hn]
  · unfold P diagSum frame
    rw [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_one,
      zero_add, add_zero]
    rfl

theorem main (D : Dictionary) (E : Extraction) : Extension := by
  intro d ι _ _ n e A B hp F
  refine ⟨(isUnit_submatrix_equiv _ _).mpr (unit_gram D E A B hp), ?_, ?_, ?_⟩
  · exact congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) (Laurent d) =>
      M.submatrix e.symm e.symm) (self_gram D E A B)
  · intro z hz
    let t : Torus d := fun i => ⟨z i, mem_sphere_zero_iff_norm.mpr (by
      rw [Complex.norm_def, hz i, Real.sqrt_one])⟩
    exact (torus_pos D E A B hp t).submatrix e.symm.injective
  · intro C hc he
    apply complete D E A B hp (C.submatrix e e) ((isUnit_submatrix_equiv e e).mpr hc)
    change _ = (dagger C).submatrix e e * C.submatrix e e
    rw [submatrix_mul_equiv, ← he]
    ext1 i j
    simp [F]

end Lau.PfExtension
end

section
noncomputable section
namespace Lau.PfSquares
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem circle_id (w : Circle) : star (w : ℂ) * w = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]

theorem cross (w : Circle) :
    star (u (w : ℂ)) * v (w : ℂ) + star (v (w : ℂ)) * u (w : ℂ) = 0 := by
  calc
    _ = (star (w : ℂ) * w - 1) / 2 := by simp [u, v, smul_eq_mul, star_inv₀]; ring
    _ = 0 := by rw [circle_id]; ring

theorem total (w : Circle) :
    (Complex.normSq (u (w : ℂ)) : ℂ) + (Complex.normSq (v (w : ℂ)) : ℂ) = 1 := by
  simp only [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  calc
    _ = (star (w : ℂ) * w + 1) / 2 := by simp [u, v, smul_eq_mul, star_inv₀]; ring
    _ = 1 := by rw [circle_id]; ring

theorem product (S T : Sq ι) (a b c d : ℂ) (hst : Commute S T)
    (h : a*d + b*c = 0) :
    (a • S + b • T) * (c • S + d • T) = (a*c) • (S*S) + (b*d) • (T*T) := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hst.eq]
  rw [mul_comm c a, mul_comm c b, mul_comm d a, mul_comm d b, add_assoc,
    ← add_assoc ((b*c) • (S*T)), ← add_smul, add_comm (b*c), h, zero_smul, zero_add]

theorem pairGram (S T : Sq ι) (a b : ℂ) (hs : S.IsHermitian) (ht : T.IsHermitian)
    (hst : Commute S T) (h : star a * b + star b * a = 0) :
    let X := a • S + b • T
    Xᴴ * X = X * Xᴴ ∧ Xᴴ * X =
      (Complex.normSq a : ℂ) • (S*S) + (Complex.normSq b : ℂ) • (T*T) := by
  dsimp only
  have h' : a * star b + b * star a = 0 := by
    rw [mul_comm a, mul_comm b, add_comm, h]
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hs.eq, ht.eq,
    product _ _ _ _ _ _ hst h, product _ _ _ _ _ _ hst h', mul_comm a, mul_comm b]
  simp only [Complex.normSq_eq_conj_mul_self, Complex.star_def, and_self]

theorem gram (H : Sq ι) (a b : ℝ) (w : Circle) (hh : H.IsHermitian) :
    let F := blend a b w H
    Fᴴ * F = F * Fᴴ ∧ Fᴴ * F =
      (Complex.normSq ((a : ℂ) * u (w : ℂ)) : ℂ) • (1 : Sq ι) +
      (Complex.normSq ((b : ℂ) * v (w : ℂ)) : ℂ) • (H * H) := by
  have hc : star ((a : ℂ) * u (w : ℂ)) * (b * v (w : ℂ)) +
      star ((b : ℂ) * v (w : ℂ)) * (a * u (w : ℂ)) = 0 := by
    calc
      _ = (a : ℂ) * b * (star (u (w : ℂ)) * v (w : ℂ) +
          star (v (w : ℂ)) * u (w : ℂ)) := by simp; ring
      _ = 0 := by rw [cross, mul_zero]
  simpa only [blend, Matrix.one_mul] using
    pairGram 1 H _ _ isHermitian_one hh (Commute.one_left _) hc

theorem general (D S T : Sq ι) (w : Circle) (hd : D.IsHermitian) (hs : S.IsHermitian)
    (ht : T.IsHermitian) (hds : Commute D S) (hdt : Commute D T) (hst : Commute S T) :
    let H := blockH D S T w
    let R := D * D + (Complex.normSq (u (w : ℂ)) : ℂ) • (S * S) +
      (Complex.normSq (v (w : ℂ)) : ℂ) • (T * T)
    H.IsHermitian ∧ H * H = diagSum R R := by
  let L := u (w : ℂ) • S - v (w : ℂ) • T
  have hc : D * L = L * D := by
    simp only [L, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hds.eq, hdt.eq]
  have hc' := congrArg conjTranspose hc
  rw [conjTranspose_mul, conjTranspose_mul, hd.eq] at hc'
  have hm := pairGram S T (u (w : ℂ)) (-v (w : ℂ)) hs ht hst (by
    rw [star_neg, mul_neg, neg_mul, ← neg_add, cross, neg_zero])
  rw [neg_smul, ← sub_eq_add_neg, Complex.normSq_neg] at hm
  change (fromBlocks D L Lᴴ (-D)).IsHermitian ∧
    fromBlocks D L Lᴴ (-D) * fromBlocks D L Lᴴ (-D) = _
  constructor
  · rw [IsHermitian, fromBlocks_conjTranspose, conjTranspose_neg, hd.eq,
      conjTranspose_conjTranspose]
  · rw [fromBlocks_multiply, mul_neg, neg_mul, neg_mul_neg, hc, hc',
      ← hm.1, hm.2]
    simp [diagSum, add_assoc, add_comm]

theorem parts (F : Sq ι) (hf : Fᴴ * F = F * Fᴴ) :
    (realPart F).IsHermitian ∧ (imagPart F).IsHermitian ∧
    Commute (realPart F) (imagPart F) ∧
    realPart F * realPart F + imagPart F * imagPart F = Fᴴ * F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [IsHermitian, realPart, conjTranspose_smul, star_inv₀, add_comm]
  · rw [IsHermitian, imagPart, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_conjTranspose]
    have hi : star (2 * Complex.I)⁻¹ = -(2 * Complex.I)⁻¹ := by
      simp [star_inv₀, mul_comm]
    rw [hi, neg_smul, ← smul_neg, neg_sub]
  · show realPart F * imagPart F = imagPart F * realPart F
    simp only [realPart, imagPart, Matrix.smul_mul, Matrix.mul_smul,
      mul_sub, sub_mul, add_mul, mul_add, hf]
    module
  · have hi : (2 * Complex.I)⁻¹ * (2 * Complex.I)⁻¹ = -(4 : ℂ)⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Complex.I_mul_I]
      norm_num
    simp only [realPart, imagPart, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, hi,
      mul_sub, sub_mul, add_mul, mul_add, hf]
    module

theorem normal (F : Sq ι) (w : Circle) (hf : Fᴴ * F = F * Fᴴ) :
    let S := imagPart F
    let H := blockH (realPart F) S (S * S) w
    let Q := u (w : ℂ) • (1 : Sq ι) + (2 * v (w : ℂ)) • (S * S - (2 : ℂ)⁻¹ • (1 : Sq ι))
    let R := Fᴴ * F - (4 : ℂ)⁻¹ • (1 : Sq ι) + (4 : ℂ)⁻¹ • (Qᴴ * Q)
    H.IsHermitian ∧ H * H = diagSum R R ∧ Qᴴ * Q = Q * Qᴴ := by
  obtain ⟨hd,hs,hc,hf'⟩ := parts F hf
  have ht : (imagPart F * imagPart F).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, hs.eq]
  obtain ⟨hh, he⟩ := general _ _ _ w hd hs ht hc (hc.mul_right hc)
    ((Commute.refl _).mul_right (Commute.refl _))
  have hk : (imagPart F * imagPart F - (2 : ℂ)⁻¹ • (1 : Sq ι)).IsHermitian := by
    simp [IsHermitian, ht.eq, conjTranspose_smul, star_inv₀]
  have hg := gram _ 1 2 w hk
  simp only [blend, Complex.ofReal_one, Complex.ofReal_ofNat, one_mul] at hg
  refine ⟨hh, ?_, hg.1⟩
  rw [he, hg.2, ← hf']
  have h2 (x : ℂ) : (Complex.normSq (2 * x) : ℂ) = 4 * (Complex.normSq x : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, map_mul, map_ofNat]
    ring
  have hu := eq_sub_of_add_eq (total w)
  simp only [h2, hu, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul]
  unfold diagSum
  congr 1 <;> module

theorem main : Squares where
  general := general
  normal := normal
  gram := gram

end Lau.PfSquares
end

section
noncomputable section
namespace Lau.PfPacking
open OMA.S_mo_514693 Matrix

variable {d : ℕ} {ι κ : Type} (D : Dictionary) (E : Extraction) (S : Squares)
  (z : Torus d)

def val (D : Dictionary) (z : Torus d) := (D.hom z).choose

theorem val_eq (x : Laurent d) : val D z x = evalLaurent (point z) x :=
  (D.hom z).choose_spec x

theorem val_star (x : Laurent d) : val D z (starLaurent x) = star (val D z x) := by
  rw [val_eq, D.starEval, val_eq]

include D in
theorem ev_add (X Y : Matrix ι κ (Laurent d)) :
    ev (X+Y) z = ev X z + ev Y z := by
  ext i j
  simp only [ev, Matrix.map_apply, Matrix.add_apply, ← val_eq D, map_add]

include D in
theorem ev_sub (X Y : Matrix ι κ (Laurent d)) :
    ev (X-Y) z = ev X z - ev Y z := by
  ext i j
  simp only [ev, Matrix.map_apply, Matrix.sub_apply, ← val_eq D, map_sub]

include D in
theorem ev_neg (X : Matrix ι κ (Laurent d)) : ev (-X) z = -ev X z := by
  ext i j
  change evalLaurent (point z) (-(X i j)) = -evalLaurent (point z) (X i j)
  rw [← val_eq D, ← val_eq D, map_neg]

include D in
theorem ev_c (a : ℂ) (X : Matrix ι κ (Laurent d)) :
    ev (a • X) z = a • ev X z := by
  ext i j
  change evalLaurent (point z) (a • X i j) = a • evalLaurent (point z) (X i j)
  rw [← val_eq D, ← val_eq D, map_smul]

theorem ev_l (p : Laurent d) (X : Matrix ι κ (Laurent d)) :
    ev (p • X) z = val D z p • ev X z := by
  ext i j
  change evalLaurent (point z) (p * X i j) = val D z p * evalLaurent (point z) (X i j)
  rw [← val_eq D, ← val_eq D, map_mul]

theorem val_u (p : Laurent d) : val D z (u p) = u (val D z p) := by
  rw [u, u, map_smul, map_add, map_one]

theorem val_v (p : Laurent d) : val D z (v p) = v (val D z p) := by
  rw [v, v, map_smul, map_sub, map_one]

include D in
theorem ev_diag (X : Matrix ι ι (Laurent d)) :
    ev (diagSum X X) z = diagSum (ev X z) (ev X z) := by
  rw [diagSum, D.blocks]
  rfl

variable [DecidableEq ι] [Fintype ι]

include D in
theorem ev_one : ev (1 : Matrix ι ι (Laurent d)) z = 1 := by
  convert (Matrix.map_one (val D z) (map_zero _) (map_one _) :
    (1 : Matrix ι ι (Laurent d)).map (val D z) = 1) using 1
  ext i j
  exact (val_eq D z _).symm

def turn (F : Sq ι) (w : Circle) :=
  u (w : ℂ) • (1 : Sq ι) + (2 * v (w : ℂ)) •
    (imagPart F * imagPart F - (2 : ℂ)⁻¹ • (1 : Sq ι))

theorem ev_H (F : Matrix ι ι (Laurent d)) (p : Laurent d) (w : Circle)
    (hw : val D z p = (w : ℂ)) :
    ev (laurH F p) z = blockH (realPart (ev F z)) (imagPart (ev F z))
      (imagPart (ev F z) * imagPart (ev F z)) w := by
  simp only [laurH, laurS, D.blocks, ev_neg D, D.adjoint, ev_c D, ev_add D,
    ev_sub D, ev_l D, D.mul, val_u, val_v, hw]
  rfl

theorem ev_R (F : Matrix ι ι (Laurent d)) (p : Laurent d) (w : Circle)
    (hw : val D z p = (w : ℂ)) :
    ev (laurR F p) z = turn (ev F z) w := by
  simp only [laurR, laurS, D.adjoint, ev_c D, ev_add D, ev_sub D, ev_l D,
    D.mul, val_u, map_mul, map_ofNat, val_v, hw, ev_one D]
  rfl

include D E S in
theorem square (F : Matrix ι ι (Laurent d)) (p : Laurent d)
    (hn : adj F * F = F * adj F) (hp : starLaurent p * p = 1) :
    let H := laurH F p
    let R := laurR F p
    let T := adj F * F - (4 : ℂ)⁻¹ • (1 : Matrix ι ι (Laurent d)) + (4 : ℂ)⁻¹ • (adj R * R)
    adj H = H ∧ H * H = diagSum T T ∧ adj R * R = R * adj R := by
  have pt (z : Torus d) :
      let H := ev (laurH F p) z
      let Q := ev (laurR F p) z
      let T := (ev F z)ᴴ * ev F z - (4 : ℂ)⁻¹ • (1 : Sq ι) + (4 : ℂ)⁻¹ • (Qᴴ * Q)
      H.IsHermitian ∧ H * H = diagSum T T ∧ Qᴴ * Q = Q * Qᴴ := by
    have h := congrArg (val D z) hp
    rw [map_mul, val_star, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      map_one, Complex.ofReal_eq_one] at h
    let w : Circle := ⟨val D z p, mem_sphere_zero_iff_norm.mpr (by
      rw [Complex.norm_def, h, Real.sqrt_one])⟩
    have hf := congrArg (fun X => ev X z) hn
    simp only [D.mul, D.adjoint] at hf
    rw [ev_H D z F p w rfl, ev_R D z F p w rfl]
    exact S.normal _ _ hf
  refine ⟨?_, ?_, ?_⟩ <;> apply E.faithful <;> funext z
  · rw [D.adjoint]
    exact (pt z).1
  · simp only [D.mul, ev_diag D, ev_add D, ev_sub D, ev_c D, ev_one D, D.adjoint]
    exact (pt z).2.1
  · rw [D.mul, D.mul, D.adjoint]
    exact (pt z).2.2

theorem val_mon (z : Torus 5) (i : Fin 5) (n : ℤ) :
    val D z (mon i n) = ((z i ^ n : Circle) : ℂ) := by
  rw [val_eq, Circle.coe_zpow]
  simp only [evalLaurent, mon, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index,
    zero_mul, one_mul, point]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem val_lc (z : Torus 5) (a : ℂ) : val D z (lc a) = a := by
  simp [val_eq, evalLaurent, lc]

end Lau.PfPacking
end

section
noncomputable section
namespace Lau.PfPacking
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : Squares)

def mag (a : ℂ) : ℂ := Complex.normSq a

theorem mag_mul (a b : ℂ) : mag (a*b) = mag a * mag b := by
  simp [mag]

theorem mag_real (a : ℝ) : mag (a : ℂ) = ↑(a*a) := by
  rw [mag, Complex.normSq_ofReal]

theorem mag_star (a : ℂ) : star a * a = mag a := by
  rw [mag, Complex.star_def, Complex.normSq_eq_conj_mul_self]

theorem mag_u (w : Circle) : mag (u (w : ℂ)) = 1 - mag (v (w : ℂ)) := by
  have h : star (w : ℂ) * w = 1 := by rw [mag_star, mag, Circle.normSq_coe, Complex.ofReal_one]
  apply eq_sub_of_add_eq
  rw [← mag_star, ← mag_star]
  calc
    _ = (star (w : ℂ) * w + 1)/2 := by simp [u,v,smul_eq_mul]; ring
    _ = 1 := by rw [h]; ring

theorem scalar_gram (R : Sq (Fin 1)) : Rᴴ * R = mag (R 0 0) • (1 : Sq (Fin 1)) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  simp [hi, hj, Matrix.mul_apply, ← mag_star]

omit [Fintype ι] in
theorem lift_pair (a : ℂ) :
    diagSum (a • (1 : Sq ι)) (a • (1 : Sq ι)) = a • (1 : Sq (ι ⊕ ι)) := by
  rw [← fromBlocks_one (l := ι) (m := ι), fromBlocks_smul, smul_zero]
  rfl

include S in
theorem middle (H : Sq Pair) (R : Sq (Fin 1)) (w : Circle)
    (hh : H.IsHermitian)
    (he : H * H = diagSum
      (1 - (4 : ℂ)⁻¹ • (1 : Sq (Fin 1)) + (4 : ℂ)⁻¹ • (Rᴴ * R))
      (1 - (4 : ℂ)⁻¹ • (1 : Sq (Fin 1)) + (4 : ℂ)⁻¹ • (Rᴴ * R))) :
    let X := blend (Real.sqrt 3 / 2) 1 w H
    Xᴴ * X = X * Xᴴ ∧ Xᴴ * X =
      ((3 + mag (v (w : ℂ) * R 0 0))/4) • (1 : Sq Pair) := by
  have h2 : H * H = ((3 + mag (R 0 0))/4) • (1 : Sq Pair) := by
    rw [he, scalar_gram, ← lift_pair (ι := Fin 1)]
    unfold diagSum
    congr 1 <;> module
  have ha : mag ((Real.sqrt 3 / 2 : ℝ) : ℂ) = 3/4 := by
    rw [mag_real, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  obtain ⟨hn, hg⟩ := S.gram _ (Real.sqrt 3 / 2) 1 w hh
  refine ⟨hn, ?_⟩
  rw [hg, h2, Complex.ofReal_one, one_mul]
  change mag _ • (1 : Sq Pair) + mag _ • _ = _
  rw [mag_mul, ha, mag_u, mag_mul]
  module

def packedBlock (r : ℂ) (Q : Sq ι) :=
  fromBlocks (r • (1 : Sq ι)) (-Qᴴ) Q (star r • (1 : Sq ι))

def targetBlock (r : ℂ) (Q : Sq ι) := mag r • (1 : Sq ι) + Qᴴ * Q

theorem packedBlock_gram (r : ℂ) (Q : Sq ι) (hn : Qᴴ * Q = Q * Qᴴ) :
    (packedBlock r Q)ᴴ * packedBlock r Q =
      diagSum (targetBlock r Q) (targetBlock r Q) := by
  simp only [packedBlock, targetBlock, diagSum, fromBlocks_conjTranspose, conjTranspose_neg,
    conjTranspose_smul, conjTranspose_one, star_star, conjTranspose_conjTranspose,
    fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, neg_neg, mul_neg, neg_mul,
    Matrix.mul_one, Matrix.one_mul, smul_smul, ← hn, neg_add_cancel]
  rw [mag_star, mul_comm r, mag_star, add_comm (Qᴴ * Q)]

theorem scalar_outer (r : ℂ) (Q : Sq ι) :
    let X := ((3 + mag r)/4) • (1 : Sq ι) - (4 : ℂ)⁻¹ • (1 : Sq ι) +
      (4 : ℂ)⁻¹ • (Qᴴ * Q)
    diagSum X X = (2 : ℂ)⁻¹ • (1 : Sq (ι ⊕ ι)) +
      (4 : ℂ)⁻¹ • diagSum (targetBlock r Q) (targetBlock r Q) := by
  rw [← lift_pair]
  simp only [targetBlock, diagSum, fromBlocks_smul, fromBlocks_add, smul_zero, zero_add]
  congr 1 <;> module

include S in
theorem outer (H : Sq Four) (r : ℂ) (Q : Sq Pair) (w : Circle)
    (hh : H.IsHermitian) (hn : Qᴴ * Q = Q * Qᴴ)
    (he : H * H = (2 : ℂ)⁻¹ • (1 : Sq Four) +
      (4 : ℂ)⁻¹ • diagSum (targetBlock r Q) (targetBlock r Q)) :
    let X := blend (Real.sqrt 2) 2 w H
    let Y := v (w : ℂ) • packedBlock r Q
    Xᴴ * X = 1 + 1 + Yᴴ * Y := by
  have ha : mag ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [mag_real, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hb : mag ((2 : ℝ) : ℂ) = 4 := by rw [mag_real]; norm_num
  dsimp only
  rw [(S.gram _ _ _ _ hh).2, he, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    packedBlock_gram _ _ hn, smul_smul, mag_star]
  change mag _ • (1 : Sq Four) + mag _ • _ = _
  rw [mag_mul, mag_mul, mag_u, ha, hb]
  module

end Lau.PfPacking
end

section
noncomputable section
namespace Lau.PfPacking
open OMA.S_mo_514693 Matrix

variable (D : Dictionary) (E : Extraction) (S : Squares) (z : Torus 5)

theorem mon_pos (i : Fin 5) : val D z (mon i 1) = (z i : ℂ) := by
  rw [val_mon, zpow_one]

theorem mon_inv (i : Fin 5) : val D z (mon i (-1)) = ((z i)⁻¹ : Circle) := by
  rw [val_mon, _root_.zpow_neg_one]

include D in
theorem first :
    (ev F1 z)ᴴ * ev F1 z = 1 ∧ ev F1 z * (ev F1 z)ᴴ = 1 := by
  have hf (i j : Fin 1) : ev F1 z i j = (((z 0)⁻¹ : Circle) : ℂ) := by
    exact (val_eq D z (mon 0 (-1))).symm.trans (mon_inv D z 0)
  have hm : star (((z 0)⁻¹ : Circle) : ℂ) * (((z 0)⁻¹ : Circle) : ℂ) = 1 := by
    rw [mag_star, mag, Circle.normSq_coe, Complex.ofReal_one]
  constructor <;> ext i j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, hf,
      Matrix.one_apply, Subsingleton.elim i j, if_true]
  · exact hm
  · rw [mul_comm]
    exact hm

include D in
theorem third : ev F3 z = blend (Real.sqrt 3 / 2) 1 (z 2)⁻¹ (ev H2 z) := by
  simp only [F3, blend, ev_add D, ev_l D, ev_one D, val_u, val_v, map_mul, val_lc,
    mon_inv, Complex.ofReal_one, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat]

include D in
theorem fifth : ev B z = blend (Real.sqrt 2) 2 (z 4) (ev H4 z) := by
  simp only [B, blend, ev_add D, ev_l D, ev_one D, val_u, val_v, map_mul, val_lc,
    mon_pos, Complex.ofReal_ofNat, map_ofNat]

theorem scalar :
    val D z smallR = v (((z 2)⁻¹ : Circle) : ℂ) * ev (laurR F1 (mon 1 1)) z 0 0 := by
  rw [smallR, map_mul, val_v, mon_inv, val_eq D z (laurR F1 (mon 1 1) 0 0)]
  rfl

theorem fourth : ev A z = v (z 4 : ℂ) • packedBlock (val D z smallR) (ev Q z) := by
  simp only [A, packedBlock, ev_l D, val_v, mon_pos, D.blocks, ev_neg D, D.adjoint,
    val_star, ev_one D]

include D S in
theorem step {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι (Laurent 5))
    (i : Fin 5) (hn : (ev F z)ᴴ * ev F z = ev F z * (ev F z)ᴴ) :
    let H := ev (laurH F (mon i 1)) z
    let Q := ev (laurR F (mon i 1)) z
    let T := (ev F z)ᴴ * ev F z - (4 : ℂ)⁻¹ • (1 : Sq ι) + (4 : ℂ)⁻¹ • (Qᴴ * Q)
    H.IsHermitian ∧ H * H = diagSum T T ∧ Qᴴ * Q = Q * Qᴴ := by
  rw [ev_H D _ _ _ (z i) (mon_pos D z i), ev_R D _ _ _ (z i) (mon_pos D z i)]
  exact S.normal _ _ hn

include D S in
theorem third_gram :
    let X := ev F3 z
    Xᴴ * X = X * Xᴴ ∧ Xᴴ * X =
      ((3 + mag (val D z smallR))/4) • (1 : Sq Pair) := by
  obtain ⟨hl, hr⟩ := first D z
  obtain ⟨hh, he, _⟩ := step D S z F1 1 (hl.trans hr.symm)
  rw [hl] at he
  rw [third D, scalar D]
  exact middle S _ _ _ hh he

include D S in
theorem packed_at :
    (ev B z)ᴴ * ev B z = 1 + 1 + (ev A z)ᴴ * ev A z := by
  obtain ⟨hn,hg⟩ := third_gram D S z
  obtain ⟨hh,he,hq⟩ := step D S z F3 3 hn
  rw [hg, scalar_outer] at he
  rw [fifth D, fourth D]
  exact outer S _ _ _ _ hh hq he

theorem main (D : Dictionary) (E : Extraction) (S : Squares) : Packing where
  square := square D E S
  packed := by
    apply E.faithful
    funext z
    rw [two_mul, ev_add D, ev_add D, ev_one D, D.mul, D.mul, D.adjoint, D.adjoint]
    exact packed_at D S z

end Lau.PfPacking
end

section
noncomputable section
namespace Lau.PfFourier
open MeasureTheory Filter
open scoped ComplexConjugate

local instance circleMeas : MeasurableSpace Circle := borel Circle
local instance circleBorel : BorelSpace Circle := ⟨rfl⟩

def vol : Measure Circle := Measure.haarMeasure ⊤
local instance prob : IsProbabilityMeasure vol :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

theorem integ {f : Circle → ℂ} (hf : Continuous f) : Integrable f vol :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem power (j : ℤ) : Continuous fun w : Circle => (w : ℂ) ^ j :=
  continuous_subtype_val.zpow₀ j fun w => Or.inl (Circle.coe_ne_zero w)

theorem msum {α : Type} (s : Finset α) (f : α → Circle → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    mean (fun w => ∑ a ∈ s, f a w) = ∑ a ∈ s, mean (f a) :=
  integral_finsetSum s fun a ha => integ (hf a ha)

theorem msub {f g : Circle → ℂ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun w => f w - g w) = mean f - mean g :=
  integral_sub (integ hf) (integ hg)

theorem mmul (c : ℂ) (f : Circle → ℂ) : mean (fun w => c * f w) = c * mean f :=
  integral_const_mul (μ := vol) c f

theorem mmul' (c : ℂ) (f : Circle → ℂ) : mean (fun w => f w * c) = mean f * c :=
  integral_mul_const (μ := vol) c f

theorem mconj (f : Circle → ℂ) : mean (fun w => conj (f w)) = conj (mean f) :=
  integral_conj (μ := vol)

theorem mbound {f : Circle → ℂ} {c : ℝ} (h : ∀ w, ‖f w‖ ≤ c) : ‖mean f‖ ≤ c := by
  change ‖∫ w, f w ∂vol‖ ≤ c
  simpa using norm_integral_le_of_norm_le_const (μ := vol) (Eventually.of_forall h)

theorem mcont : Continuous (fun f : C(Circle, ℂ) => mean f) := by
  suffices LipschitzWith 1 (fun f : C(Circle, ℂ) => mean f) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [dist_eq_norm_sub, NNReal.coe_one, one_mul, ← msub f.continuous g.continuous]
  exact mbound fun w => (f-g).norm_coe_le_norm w

theorem character (j : ℤ) :
    mean (fun w => (w : ℂ) ^ j) = if j = 0 then 1 else 0 := by
  split
  · next hj =>
      subst j
      change (∫ w : Circle, (w : ℂ) ^ (0 : ℤ) ∂vol) = 1
      simp
  next hj =>
    let u := Circle.exp (Real.pi / (j : ℝ))
    have hu : (u : ℂ) ^ j ≠ 1 := by
      rw [← Circle.coe_zpow, show u ^ j = Circle.exp Real.pi by
        unfold u; rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hj)]]
      exact fun h => Circle.exp_pi_ne_one (Subtype.ext h)
    let f := fun w : Circle => (w : ℂ) ^ j
    have ht : mean (fun w => f (u*w)) = mean f :=
      integral_mul_left_eq_self (μ := Measure.haarMeasure ⊤) f u
    have eq : (u : ℂ) ^ j * mean f = 1 * mean f := by
      rw [one_mul, ← mmul]
      refine Eq.trans ?_ ht
      simp only [f, Circle.coe_mul, mul_zpow]
    exact (mul_eq_mul_right_iff.mp eq).resolve_left hu

theorem orth (k j : ℤ) (c : ℂ) :
    mean (fun w => (w : ℂ) ^ (-k) * ((w : ℂ) ^ j * c)) =
      if j = k then c else 0 := by
  simp_rw [← mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero _)]
  rw [mmul', character]
  by_cases h : j = k
  · subst j; simp
  · simp [h, show -k + j ≠ 0 by omega]
end Lau.PfFourier
end

section
noncomputable section
namespace Lau.PfFourier
open Matrix Filter
open scoped ComplexConjugate

variable {ι κ μ : Type}

def cf (f : Circle → ℂ) (k : ℤ) := mean fun w => (w : ℂ) ^ (-k) * f w

theorem cf_sum {α : Type} (s : Finset α) (f : α → Circle → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a)) (k : ℤ) :
    cf (fun w => ∑ a ∈ s, f a w) k = ∑ a ∈ s, cf (f a) k := by
  unfold cf
  simp_rw [Finset.mul_sum]
  exact msum s (fun a w => (w : ℂ) ^ (-k) * f a w)
    fun a ha => (power _).mul (hf a ha)

theorem cf_poly (s : Finset ℤ) (a : ℤ → ℂ) (k : ℤ) :
    cf (fun w => ∑ j ∈ s, (w : ℂ) ^ j * a j) k = if k ∈ s then a k else 0 := by
  rw [cf_sum s (fun j w => (w : ℂ) ^ j * a j) (fun j _ => (power j).mul continuous_const)]
  simp only [cf, orth]
  simp

theorem read_poly (lo hi : ℤ) (a : ℤ → Matrix ι κ ℂ) (k : ℤ) :
    coeff (fun w => ∑ j ∈ Finset.Icc lo hi, (w : ℂ) ^ j • a j) k =
      if lo ≤ k ∧ k ≤ hi then a k else 0 := by
  ext i l
  simp only [coeff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simpa only [cf, Finset.mem_Icc, Matrix.ite_apply, Matrix.zero_apply] using
    cf_poly (Finset.Icc lo hi) (fun j => a j i l) k

theorem decay_entry (D : Density) {f : Circle → ℂ} (hf : Continuous f) :
    Tendsto (cf f) cofinite (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let F : Unit × Circle → Matrix Unit Unit ℂ := fun x _ _ => f x.2
  obtain ⟨b,a,_,ha⟩ := D F (continuous_matrix fun _ _ => hf.comp continuous_snd)
    (ε/2) (half_pos hε)
  let s := Finset.Icc (-(b : ℤ)) (b : ℤ)
  let c := fun j => a j () () ()
  let p := fun w : Circle => ∑ j ∈ s, (w : ℂ) ^ j * c j
  have hp : Continuous p := continuous_finsetSum _ fun j _ => (power j).mul continuous_const
  filter_upwards [s.finite_toSet.compl_mem_cofinite] with k hk
  have hz : cf p k = 0 := (cf_poly s c k).trans (if_neg hk)
  rw [dist_eq_norm_sub, ← hz, cf, cf, ← msub (f := fun w => (w : ℂ) ^ (-k) * f w)
    (g := fun w => (w : ℂ) ^ (-k) * p w) ((power _).mul hf) ((power _).mul hp)]
  refine lt_of_le_of_lt (mbound (c := ε/2) ?_) (half_lt_self hε)
  intro w
  rw [← mul_sub, norm_mul, norm_zpow, Circle.norm_coe, _root_.one_zpow, one_mul]
  exact (ha () w () ()).le

theorem conjugate {g : Circle → Matrix ι κ ℂ} (j : ℤ) :
    coeff (fun w => (g w)ᴴ) j = (coeff g (-j))ᴴ := by
  ext i l
  simp only [coeff, conjTranspose_apply, neg_neg]
  change mean (fun w => (w : ℂ) ^ (-j) * conj (g w l i)) =
    conj (mean (fun w => (w : ℂ) ^ j * g w l i))
  rw [← mconj]
  simp only [map_mul, ← Circle.coe_zpow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, _root_.zpow_neg]

theorem cf_product (s : Finset ℤ) (a : ℤ → ℂ) (g : Circle → ℂ) (hg : Continuous g)
    (k : ℤ) :
    cf (fun w => (∑ j ∈ s, (w : ℂ) ^ j * a j) * g w) k =
      ∑ j ∈ s, a j * cf g (k-j) := by
  simp_rw [Finset.sum_mul]
  rw [cf_sum s (fun j w => (w : ℂ) ^ j * a j * g w)
    (fun j _ => ((power j).mul continuous_const).mul hg)]
  apply Finset.sum_congr rfl
  intro j _
  rw [cf, cf, ← mmul]
  congr 1
  funext w
  rw [show -(k-j) = -k+j by omega, zpow_add₀ (Circle.coe_ne_zero w)]
  ac_rfl

theorem conv [Fintype κ] {lo hi : ℤ} {f : Circle → Matrix ι κ ℂ}
    {g : Circle → Matrix κ μ ℂ} (hf : Supported lo hi f) (hg : Continuous g) (k : ℤ) :
    coeff (fun w => f w * g w) k =
      ∑ j ∈ Finset.Icc lo hi, coeff f j * coeff g (k-j) := by
  obtain ⟨a,ha⟩ := hf
  have h : ∀ j ∈ Finset.Icc lo hi, coeff f j = a j := by
    intro j hj
    rw [funext ha, read_poly, if_pos (Finset.mem_Icc.mp hj)]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun j hj => congrArg
    (fun A => A * coeff g (k-j)) (h j hj).symm)
  ext i l
  change cf (fun w => (f w * g w) i l) k = _
  simp only [ha, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [cf_sum Finset.univ (fun r w =>
    (∑ j ∈ Finset.Icc lo hi, (w : ℂ) ^ j * a j i r) * g w r l)
    (fun r _ => (continuous_finsetSum _ fun j _ =>
      (power j).mul continuous_const).mul (hg.matrix_elem r l))]
  rw [Finset.sum_comm (s := Finset.Icc lo hi)]
  exact Finset.sum_congr rfl fun r _ =>
    cf_product _ (fun j => a j i r) _ (hg.matrix_elem r l) _

theorem convR [Fintype κ] {lo hi : ℤ} {f : Circle → Matrix ι κ ℂ}
    {g : Circle → Matrix κ μ ℂ} (hf : Continuous f) (hg : Supported lo hi g) (k : ℤ) :
    coeff (fun w => f w * g w) k =
      ∑ j ∈ Finset.Icc lo hi, coeff f (k-j) * coeff g j := by
  have ht : Supported lo hi (fun w => (g w)ᵀ) := by
    obtain ⟨a,ha⟩ := hg
    exact ⟨fun j => (a j)ᵀ, fun w => by simp only [ha, transpose_sum, transpose_smul]⟩
  apply Matrix.transpose_injective
  rw [transpose_sum]
  simp_rw [transpose_mul]
  have e := conv ht hf.matrix_transpose k
  simp_rw [← transpose_mul] at e
  exact e

theorem main (D : Density) : Fourier where
  cont := by
    intro X ι κ _ _ _ g hg j
    apply continuous_matrix
    intro i l
    let f : C(X × Circle, ℂ) :=
      ⟨fun x => (x.2 : ℂ) ^ (-j) * g x.1 x.2 i l,
        ((power _).comp continuous_snd).mul (hg.matrix_elem i l)⟩
    exact mcont.comp f.curry.continuous
  decay := by
    intro ι κ g hg
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l =>
      decay_entry D (hg.matrix_elem i l)
  adjoint := fun _ => conjugate
  extract := read_poly
  left := conv
  right := convR

end Lau.PfFourier
end

section
noncomputable section
namespace Lau.PfCompression
open PfFourier MeasureTheory
open scoped ComplexConjugate
local instance measMass : MeasurableSpace Circle := circleMeas
local instance borelMass : BorelSpace Circle := circleBorel
local instance probMass : IsProbabilityMeasure vol := prob

theorem intReal {f : Circle → ℝ} (hf : Continuous f) : Integrable f vol :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem reMean (f : Circle → ℝ) :
    (mean fun w => (f w : ℂ)).re = ∫ w, f w ∂vol := by
  change (∫ w, (f w : ℂ) ∂vol).re = _
  rw [integral_complex_ofReal, Complex.ofReal_re]

def poly (s : Finset ℤ) (a : ℤ → ℂ) (w : Circle) :=
  ∑ j ∈ s, (w : ℂ) ^ j * a j

theorem poly_cont (s : Finset ℤ) (a : ℤ → ℂ) : Continuous (poly s a) :=
  continuous_finsetSum s fun j _ => (power j).mul continuous_const

theorem pairing (s : Finset ℤ) (a : ℤ → ℂ) {y : Circle → ℂ} (hy : Continuous y) :
    mean (fun w => y w * conj (poly s a w)) = ∑ j ∈ s, cf y j * conj (a j) := by
  have eq : (fun w => y w * conj (poly s a w)) =
      fun w : Circle => ∑ j ∈ s, ((w : ℂ) ^ (-j) * y w) * conj (a j) := by
    funext w
    simp only [poly, map_sum, Finset.mul_sum, map_mul, ← Circle.coe_zpow,
      ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg]
    exact Finset.sum_congr rfl fun j _ => by ac_rfl
  rw [eq, msum s (fun j w => ((w : ℂ) ^ (-j) * y w) * conj (a j))
    (fun j _ => ((power _).mul hy).mul continuous_const)]
  exact Finset.sum_congr rfl fun j _ => mmul' _ _

def sq (y : Circle → ℂ) : ℝ := ∫ w, Complex.normSq (y w) ∂vol

theorem poly_sq (s : Finset ℤ) (a : ℤ → ℂ) :
    sq (poly s a) = ∑ j ∈ s, Complex.normSq (a j) := by
  unfold sq
  rw [← reMean]
  simp_rw [← Complex.mul_conj]
  rw [pairing s a (poly_cont s a), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show cf (poly s a) j = a j from (cf_poly s a j).trans (if_pos hj),
    Complex.mul_conj, Complex.ofReal_re]

theorem expand_sq {y p : Circle → ℂ} (hy : Continuous y) (hp : Continuous p) :
    sq (fun w => y w - p w) = sq y + sq p -
      2 * ∫ w, (y w * conj (p w)).re ∂vol := by
  have hc : Continuous (fun w => y w * conj (p w)) :=
    hy.mul (Complex.continuous_conj.comp hp)
  have hy' : Integrable (fun w => Complex.normSq (y w)) vol :=
    intReal (Complex.continuous_normSq.comp hy)
  have hp' : Integrable (fun w => Complex.normSq (p w)) vol :=
    intReal (Complex.continuous_normSq.comp hp)
  have hc' : Integrable (fun w => (y w * conj (p w)).re) vol :=
    intReal (Complex.continuous_re.comp hc)
  unfold sq
  simp_rw [Complex.normSq_sub]
  rw [integral_sub, integral_add hy' hp', integral_const_mul]
  · exact hy'.add hp'
  · exact hc'.const_mul 2

theorem error_sq (s : Finset ℤ) {y : Circle → ℂ} (hy : Continuous y) :
    sq (fun w => y w - poly s (cf y) w) =
      sq y - ∑ j ∈ s, Complex.normSq (cf y j) := by
  let p := poly s (cf y)
  have hp : Continuous p := poly_cont _ _
  have hc : Continuous (fun w => y w * conj (p w)) :=
    hy.mul (Complex.continuous_conj.comp hp)
  have cross : (∫ w, (y w * conj (p w)).re ∂vol) = ∑ j ∈ s, Complex.normSq (cf y j) := by
    refine (integral_re (integ hc)).trans ?_
    change (mean (fun w => y w * conj (poly s (cf y) w))).re = _
    rw [pairing s (cf y) hy, Complex.re_sum]
    simp only [Complex.mul_conj, Complex.ofReal_re]
  rw [expand_sq hy hp, cross, poly_sq, two_mul, ← sub_sub, add_sub_cancel_right]

variable {ι : Type} [Fintype ι]

def col (y : Circle → ι → ℂ) (j : ℤ) (i : ι) := cf (fun w => y w i) j

def mass (y : Circle → ι → ℂ) : ℝ := ∫ w, energy (y w) ∂vol

theorem mass_sum {y : Circle → ι → ℂ} (hy : Continuous y) :
    mass y = ∑ i, sq (fun w => y w i) :=
  integral_finsetSum Finset.univ (f := fun i w => Complex.normSq (y w i))
    fun i _ => intReal (Complex.continuous_normSq.comp ((continuous_apply i).comp hy))

theorem bessel (s : Finset ℤ) (y : Circle → ι → ℂ) (hy : Continuous y) :
    (∑ j ∈ s, energy (col y j)) ≤ mass y := by
  rw [mass_sum hy]
  unfold energy
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  apply sub_nonneg.mp
  change 0 ≤ sq (fun w => y w i) - ∑ j ∈ s, Complex.normSq (cf (fun w => y w i) j)
  rw [← error_sq s (y := fun w => y w i) ((continuous_apply i).comp hy)]
  exact integral_nonneg fun _ => Complex.normSq_nonneg _

theorem exact_mass (s : Finset ℤ) (y : Circle → ι → ℂ) (hy : Continuous y)
    (h : ∃ c : ℤ → ι → ℂ, ∀ w : Circle, y w = ∑ j ∈ s, (w : ℂ) ^ j • c j) :
    (∑ j ∈ s, energy (col y j)) = mass y := by
  obtain ⟨c,hc⟩ := h
  rw [mass_sum hy]
  unfold energy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun w => y w i) = poly s (fun j => c j i) := by
    funext w
    simp only [hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, poly]
  unfold col
  rw [hi, poly_sq]
  exact Finset.sum_congr rfl fun j hj =>
    congrArg Complex.normSq ((cf_poly s (fun j => c j i) j).trans (if_pos hj))

end Lau.PfCompression
end

section
noncomputable section
namespace Lau.PfCompression
open PfFourier MeasureTheory Matrix
local instance measComp : MeasurableSpace Circle := circleMeas
local instance borelComp : BorelSpace Circle := circleBorel
local instance probComp : IsProbabilityMeasure vol := prob

variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : ℕ}

theorem energy_cont {y : Circle → ι → ℂ} (hy : Continuous y) :
    Continuous (fun w => energy (y w)) :=
  continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp ((continuous_apply i).comp hy)

theorem energy_pos (x : ι → ℂ) (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

theorem drop_mass {g : Circle → Matrix ι κ ℂ} (hg : Continuous g)
    (h : ∀ w x, x ≠ 0 → energy ((g w).mulVec x) < energy x)
    {y : Circle → κ → ℂ} (hy : Continuous y) (hm : 0 < mass y) :
    mass (fun w => g w *ᵥ y w) < mass y := by
  have hex : ∃ w, y w ≠ 0 := by
    by_contra! he
    simp [mass, he, energy] at hm
  obtain ⟨w,hw⟩ := hex
  have hy' := energy_cont hy
  have hz := energy_cont (hg.matrix_mulVec hy)
  have hn : ∀ t, 0 ≤ energy (y t) - energy (g t *ᵥ y t) := by
    intro t
    by_cases ht : y t = 0
    · simp [ht, energy]
    exact sub_nonneg.mpr (h t _ ht).le
  let : vol.IsOpenPosMeasure := by unfold vol; infer_instance
  apply sub_pos.mp
  unfold mass
  rw [← integral_sub (intReal hy') (intReal hz)]
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hy'.sub hz) (HasCompactSupport.of_compactSpace _) hn (sub_pos.mpr (h w _ hw)).ne'

def packet (s : Fin b → ℤ) (x : Win b κ → ℂ) (w : Circle) (l : κ) :=
  ∑ j, (w : ℂ) ^ s j * x (j,l)

omit [Fintype κ] in
theorem packet_cont (s : Fin b → ℤ) (x : Win b κ → ℂ) : Continuous (packet s x) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ => (power _).mul continuous_const

theorem packet_mass {s : Fin b → ℤ} (hs : Function.Injective s) (x : Win b κ → ℂ) :
    mass (packet s x) = energy x := by
  let c := Function.extend s (fun j l => x (j,l)) (0 : ℤ → κ → ℂ)
  have hc : ∀ j l, c (s j) l = x (j,l) :=
    fun j l => congrFun (hs.extend_apply _ _ j) l
  rw [mass_sum (packet_cont s x)]
  unfold energy
  rw [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := Fin b))]
  apply Finset.sum_congr rfl
  intro l _
  have he : (fun w => packet s x w l) =
      poly (Finset.univ.image s) (fun j => c j l) := by
    funext w
    simp only [poly, Finset.sum_image hs.injOn, hc, packet]
  rw [he, poly_sq, Finset.sum_image hs.injOn]
  simp only [hc]

omit [Fintype κ] in
theorem packet_mul {s : Fin b → ℤ} (hs : Function.Injective s) (x : Win b κ → ℂ)
    {g : Circle → ℂ} (hg : Continuous g) (l : κ) (k : ℤ) :
    cf (fun w => g w * packet s x w l) k = ∑ j, cf g (k-s j) * x (j,l) := by
  let a := Function.extend s (fun j => x (j,l)) (0 : ℤ → ℂ)
  have ha : ∀ j, a (s j) = x (j,l) := hs.extend_apply _ _
  have h := cf_product (Finset.univ.image s) a g hg k
  simp only [Finset.sum_image hs.injOn, ha] at h
  simp only [packet, mul_comm (g _)]
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype ι] in
theorem window_col (r : Fin b → ℤ) {s : Fin b → ℤ} (hs : Function.Injective s)
    {g : Circle → Matrix ι κ ℂ} (hg : Continuous g) (x : Win b κ → ℂ) (i : Fin b) (u : ι) :
    (window r s g *ᵥ x) (i,u) =
      col (fun w => g w *ᵥ packet s x w) (r i) u := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, window, col]
  rw [Finset.sum_comm, cf_sum Finset.univ (fun l w => g w u l * packet s x w l)
    (fun l _ => (hg.matrix_elem u l).mul ((continuous_apply l).comp (packet_cont s x)))]
  exact Finset.sum_congr rfl fun l _ => (packet_mul hs x (hg.matrix_elem u l) l (r i)).symm

theorem strict (b : ℕ) (r s : Fin b → ℤ) (hr : Function.Injective r)
    (hs : Function.Injective s) (g : Circle → Matrix ι κ ℂ) (hg : Continuous g)
    (h : ∀ w x, x ≠ 0 → energy ((g w).mulVec x) < energy x)
    (x : Win b κ → ℂ) (hx : x ≠ 0) : energy (window r s g *ᵥ x) < energy x := by
  have hm := packet_mass hs x
  have hl := drop_mass hg h (packet_cont s x) (hm.symm ▸ energy_pos x hx)
  rw [hm] at hl
  refine lt_of_le_of_lt ?_ hl
  have he := bessel (Finset.univ.image r) _ (hg.matrix_mulVec (packet_cont s x))
  rw [Finset.sum_image hr.injOn] at he
  refine le_trans (le_of_eq ?_) he
  simp only [energy, Fintype.sum_prod_type, window_col r hs hg]

theorem main (_F : Fourier) : Compression where
  bessel := by
    intro ι _ s y hy
    dsimp only
    rw [reMean]
    exact ⟨bessel s y hy, exact_mass s y hy⟩
  strict := strict

end Lau.PfCompression
end

section
noncomputable section
namespace Lau.PfCrossing

variable {A : Type} [AddCommGroup A] {b : ℕ}

theorem telescope (b : ℕ) (a : ℤ) (f : ℤ → A) :
    (∑ i : Fin b, (f (i.val + a) - f (i.val + a + 1))) = f a - f (b + a) := by
  have h := Finset.sum_range_sub' (fun n : ℕ => f (n + a)) b
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one,
    add_right_comm _ (1 : ℤ) a] using h

theorem edges (b : ℕ) (f : ℤ → A) (h : f 0 = 0) :
    (∑ i : Fin b, f (negMode i)) + (∑ i : Fin b, f (posMode i + 1)) =
      ∑ k ∈ Finset.Icc (-(b : ℤ)) b, f k := by
  let e : Fin b ⊕ Fin b → ℤ := Sum.elim negMode (fun i => posMode i + 1)
  have he : Function.Injective e := by
    rintro (i|i) (j|j) hij <;> simp only [e, Sum.elim_inl, Sum.elim_inr, negMode, posMode] at hij
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have im : Finset.univ.image e = (Finset.Icc (-(b : ℤ)) b).erase 0 := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_Icc]
    constructor
    · rintro ⟨i|i,rfl⟩ <;> simp only [e, Sum.elim_inl, Sum.elim_inr, negMode, posMode] <;> omega
    · intro hk
      by_cases hn : k < 0
      · exact ⟨Sum.inl ⟨(k+b).toNat, by omega⟩, by simp only [e, Sum.elim_inl, negMode]; omega⟩
      · exact ⟨Sum.inr ⟨(k-1).toNat, by omega⟩, by simp only [e, Sum.elim_inr, posMode]; omega⟩
  have hz : (0 : ℤ) ∈ Finset.Icc (-(b : ℤ)) b := Finset.mem_Icc.mpr (by omega)
  rw [← Finset.add_sum_erase _ f hz, h, zero_add, ← im, Finset.sum_image he.injOn,
    Fintype.sum_sum_type]
  rfl

def rect (b : ℕ) (t : ℤ → ℤ → A) :=
  ∑ r : Fin b, ∑ s : Fin b, (t (negMode r) (posMode s) - t (posMode r) (negMode s))

theorem skew (b : ℕ) (t : ℤ → ℤ → A) :
    rect b t = ∑ r : Fin b, ∑ s : Fin b,
      (t (negMode r) (posMode s) - t (posMode s) (negMode r)) := by
  simp only [rect, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun r s : Fin b => t (posMode r) (negMode s))]

theorem boundary (b : ℕ) (u : ℤ → ℤ → A)
    (h : ∀ i j, (i-j < -(b : ℤ) ∨ (b : ℤ) < i-j) → u i j = 0)
    (ha : ∀ i j, u i j = -u j i) :
    (∑ r : Fin b, ∑ s : Fin b, u (negMode r) (posMode s)) -
      (∑ r : Fin b, ∑ s : Fin b, u (negMode r + 1) (posMode s + 1)) =
    (∑ r : Fin b, u (negMode r) 0) + ∑ s : Fin b, u (posMode s + 1) 0 := by
  let mid := ∑ r : Fin b, ∑ s : Fin b, u (negMode r) (posMode s + 1)
  rw [← sub_add_sub_cancel _ mid]
  congr 1
  · unfold mid
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_sub_distrib]
    have hz : u (negMode r) b = 0 := h _ _ (by unfold negMode; omega)
    simpa only [add_zero, hz, sub_zero, posMode] using telescope b 0 (u (negMode r))
  · unfold mid
    rw [Finset.sum_comm, Finset.sum_comm (f := fun r s : Fin b =>
      u (negMode r + 1) (posMode s + 1)), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_sub_distrib]
    have hz : u (-b) (posMode s + 1) = 0 := h _ _ (by unfold posMode; omega)
    simpa only [negMode, sub_eq_add_neg, add_neg_cancel, hz, zero_add,
      ← ha (posMode s + 1) 0] using telescope b (-b) (fun i => u i (posMode s + 1))

theorem rect_diff (b : ℕ) (t : ℤ → ℤ → A)
    (h : ∀ i j, (i-j < -(b : ℤ) ∨ (b : ℤ) < i-j) → t i j = 0) :
    rect b t - rect b (fun r s => t (r+1) (s+1)) =
      (∑ k ∈ Finset.Icc (-(b : ℤ)) b, t k 0) -
      ∑ k ∈ Finset.Icc (-(b : ℤ)) b, t 0 k := by
  rw [← Finset.sum_sub_distrib (s := Finset.Icc (-(b : ℤ)) b), skew, skew,
    ← edges b (fun k => t k 0 - t 0 k) (sub_self _)]
  exact boundary b (fun r s => t r s - t s r)
    (fun i j hij => by rw [h i j hij, h j i (by omega), sub_self])
    (fun i j => (neg_sub _ _).symm)

end Lau.PfCrossing
end

section
noncomputable section
namespace Lau.PfCrossing
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ} {g : Circle → Sq ι}

theorem cont_inv (hv : Valid .odd g) : Continuous (inverse g) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  refine (continuousAt_matrix_inv (g w) ?_).comp hv.1.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp (hv.2 w).1).ne_zero

omit [Fintype ι] in
theorem unit_coeff (F : Fourier) (k : ℤ) :
    coeff (fun _ => (1 : Sq ι)) k = if k = 0 then 1 else 0 := by
  simpa [← le_antisymm_iff, eq_comm] using F.extract 0 0 (fun _ => (1 : Sq ι)) k

def term (g : Circle → Sq ι) (i j r s : ℤ) :=
  coeff (inverse g) (i-r) * coeff g (r-s) * coeff (inverse g) (s-j)

theorem first_edge (F : Fourier) (hg : Supported (-(b : ℤ)) b g) (hv : Valid .odd g)
    (i j : ℤ) : (∑ k ∈ Finset.Icc (-(b : ℤ)) b, term g i j k 0) =
      if i = 0 then coeff (inverse g) (i-j) else 0 := by
  have he : (fun w => inverse g w * g w) = fun _ => 1 :=
    funext fun w => nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hv.2 w).1)
  simp only [term, sub_zero]
  rw [← Finset.sum_mul, ← F.right (cont_inv hv) hg, he, unit_coeff F]
  split
  · rw [one_mul, ‹i = 0›]
  · rw [Matrix.zero_mul]

theorem second_edge (F : Fourier) (hg : Supported (-(b : ℤ)) b g) (hv : Valid .odd g)
    (i j : ℤ) : (∑ k ∈ Finset.Icc (-(b : ℤ)) b, term g i j 0 k) =
      if j = 0 then coeff (inverse g) (i-j) else 0 := by
  have he : (fun w => g w * inverse g w) = fun _ => 1 :=
    funext fun w => mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hv.2 w).1)
  have eq : (∑ k ∈ Finset.Icc (-(b : ℤ)) b, term g i j 0 k) =
      coeff (inverse g) i * coeff (fun w => g w * inverse g w) (-j) := by
    rw [F.left hg (cont_inv hv), Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · simp only [Finset.mem_Icc]; intros; omega
    · intros; omega
    · intro k hk
      exact ⟨-k, by simp only [Finset.mem_Icc] at *; omega, neg_neg _⟩
    · intro k _
      rw [term, sub_zero, zero_sub, Matrix.mul_assoc, show -j - -k = k-j by omega]
  rw [eq, he, unit_coeff F]
  simp only [neg_eq_zero]
  split
  · rw [Matrix.mul_one, ‹j = 0›, sub_zero]
  · rw [Matrix.mul_zero]

def step (i : ℤ) : ℂ := if 0 ≤ i then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem jump (i : ℤ) (A : Sq ι) :
    (step i - step (i-1)) • A = if i = 0 then A else 0 := by
  by_cases hi : i = 0
  · subst i; simp [step]
  by_cases hp : 0 ≤ i
  · simp [step, hi, hp, show 1 ≤ i by omega]
  · simp [step, hi, hp, show ¬1 ≤ i by omega]

def gap (b : ℕ) (g : Circle → Sq ι) (i j : ℤ) :=
  rect b (term g i j) - (step i - step j) • coeff (inverse g) (i-j)

theorem invariant (F : Fourier) (hg : Supported (-(b : ℤ)) b g) (hv : Valid .odd g)
    (i j : ℤ) : gap b g i j = gap b g (i-1) (j-1) := by
  have hz : ∀ r s, (r-s < -(b : ℤ) ∨ (b : ℤ) < r-s) → term g i j r s = 0 := by
    intro r s hrs
    have h : coeff g (r-s) = 0 := by
      obtain ⟨a,ha⟩ := hg
      rw [funext ha, F.extract, if_neg (by omega)]
    rw [term, h, Matrix.mul_zero, Matrix.zero_mul]
  have ht : term g (i-1) (j-1) = fun r s => term g i j (r+1) (s+1) := by
    funext r s
    unfold term
    rw [show i-1-r = i-(r+1) by omega, show r-s = r+1-(s+1) by omega,
      show s-(j-1) = s+1-j by omega]
  unfold gap
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  rw [ht, rect_diff b _ hz, first_edge F hg hv, second_edge F hg hv,
    show i-1-(j-1) = i-j by omega, ← sub_smul, sub_sub_sub_comm (step i),
    sub_smul, jump, jump]

open Filter

theorem limiting (F : Fourier) (hv : Valid .odd g) (i j r s : ℤ) :
    Tendsto (fun n : ℕ => term g (i-n) (j-n) r s) atTop (nhds 0) := by
  have h := F.decay (cont_inv hv)
  have hr : Function.Injective (fun n : ℕ => i-n-r) := by intro a b hab; dsimp only at hab; omega
  have hs : Function.Injective (fun n : ℕ => s-(j-n)) := by intro a b hab; dsimp only at hab; omega
  have a := h.comp (hr.tendsto_cofinite.mono_left atTop_le_cofinite)
  have c := h.comp (hs.tendsto_cofinite.mono_left atTop_le_cofinite)
  simpa only [Function.comp_def, Matrix.zero_mul, term] using
    (a.mul (tendsto_const_nhds (x := coeff g (r-s)))).mul c

omit [Fintype ι] [DecidableEq ι] in
theorem sum_zero {α : Type} [Fintype α] (f : α → ℕ → Sq ι)
    (hf : ∀ i, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n => ∑ i, f i n) atTop (nhds 0) := by
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (f := f) (a := fun _ => 0) Finset.univ (fun i _ => hf i))

theorem rect_zero (F : Fourier) (hv : Valid .odd g) (b : ℕ) (i j : ℤ) :
    Tendsto (fun n : ℕ => rect b (term g (i-n) (j-n))) atTop (nhds 0) := by
  unfold rect
  apply sum_zero
  intro r
  apply sum_zero
  intro s
  simpa only [sub_zero] using
    (limiting F hv i j (negMode r) (posMode s)).sub
      (limiting F hv i j (posMode r) (negMode s))

theorem shifted (F : Fourier) (hg : Supported (-(b : ℤ)) b g) (hv : Valid .odd g)
    (i j : ℤ) :
    rect b (term g i j) = (step i - step j) • coeff (inverse g) (i-j) := by
  have fixed : ∀ n : ℕ, gap b g i j = gap b g (i-n) (j-n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Nat.cast_succ, ← sub_sub, ← sub_sub]
      exact invariant F hg hv _ _
  have hl : Tendsto (fun n : ℕ => rect b (term g (i-n) (j-n))) atTop
      (nhds (gap b g i j)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max i.toNat j.toNat + 1)] with n hn
    rw [fixed n]
    simp only [gap, step, if_neg (show ¬0 ≤ i-n by omega), if_neg (show ¬0 ≤ j-n by omega),
      sub_zero, zero_smul]
  exact sub_eq_zero.mp (tendsto_nhds_unique hl (rect_zero F hv b i j))

end Lau.PfCrossing
end

section
noncomputable section
namespace Lau.PfCrossing
open Matrix

variable {ι : Type} [Fintype ι] {b : ℕ}

theorem pair_entry (p r s : Fin b → ℤ) (f g : Circle → Sq ι)
    (i j : Win b ι) :
    (window p r f * window r s g) i j =
      ∑ k, (coeff f (p i.1 - r k) * coeff g (r k - s j.1)) i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

variable [DecidableEq ι]

theorem triple_entry (p r s q : Fin b → ℤ) (g : Circle → Sq ι)
    (i j : Win b ι) :
    (window p r (inverse g) * window r s g * window s q (inverse g)) i j =
      ∑ k, ∑ l, term g (p i.1) (q j.1) (r k) (s l) i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [pair_entry, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  rfl

theorem block_entry (F : Fourier) {g : Circle → Sq ι}
    (hg : Supported (-(b : ℤ)) b g) (hv : Valid .odd g)
    (p q : Fin b → ℤ) (i j : Win b ι) :
    (window p negMode (inverse g) * mp b g * window posMode q (inverse g) -
      window p posMode (inverse g) * pm b g * window negMode q (inverse g)) i j =
    (step (p i.1) - step (q j.1)) * window p q (inverse g) i j := by
  have h := congrArg (fun A : Sq ι => A i.2 j.2) (shifted F hg hv (p i.1) (q j.1))
  simp only [rect, Matrix.sum_apply, Matrix.sub_apply, Finset.sum_sub_distrib,
    Matrix.smul_apply, smul_eq_mul] at h
  rw [Matrix.sub_apply, mp, pm, triple_entry, triple_entry]
  exact h

theorem blocks (F : Fourier) {g : Circle → Sq ι}
    (hg : Supported (-(b : ℤ)) b g) (hv : Valid .odd g) :
    let M := inverse g
    let R := fromBlocks (mm b M) (mp b M) (pm b M) (pp b M)
    R * fromBlocks 0 (mp b g) (-pm b g) 0 * R = fromBlocks 0 (-mp b M) (pm b M) 0 := by
  have hn : ∀ i : Fin b, step (negMode i) = 0 := fun i =>
    if_neg (by unfold negMode; omega)
  have hp : ∀ i : Fin b, step (posMode i) = 1 := fun i =>
    if_pos (by unfold posMode; omega)
  simp only [fromBlocks_multiply, Matrix.mul_zero, zero_add, add_zero,
    Matrix.mul_neg, Matrix.neg_mul, neg_add_eq_sub]
  congr 1
  · ext i j
    simpa only [hn, sub_self, zero_mul, Matrix.zero_apply, mm, mp, pm] using
      block_entry F hg hv negMode negMode i j
  · ext i j
    simpa only [hn, hp, zero_sub, neg_one_mul, Matrix.neg_apply, mm, mp, pm, pp] using
      block_entry F hg hv negMode posMode i j
  · ext i j
    simpa only [hn, hp, sub_zero, one_mul, mm, mp, pm, pp] using
      block_entry F hg hv posMode negMode i j
  · ext i j
    simpa only [hp, sub_self, zero_mul, Matrix.zero_apply, mp, pm, pp] using
      block_entry F hg hv posMode posMode i j

theorem main (F : Fourier) : Crossing where
  shifted := fun _ _ hg hv => shifted F hg hv
  blocks := fun _ _ hg hv => blocks F hg hv

end Lau.PfCrossing
end

section
noncomputable section
namespace Lau.PfOddCore
open Matrix

variable {ι κ X : Type} {b : ℕ} {k : Kind}

theorem window_cont (F : Fourier) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (r s : Fin b → ℤ) {g : X → Circle → Sq ι} (hg : Continuous (Function.uncurry g)) :
    Continuous (fun x => window r s (g x)) :=
  continuous_matrix fun i j =>
    (F.cont g hg (r i.1 - s j.1)).matrix_elem i.2 j.2

theorem window_sum (r s : Fin b → ℤ) (f : Circle → Sq ι) (g : Circle → Sq κ) :
    let e := Equiv.prodSumDistrib (Fin b) ι κ
    (window r s (plusF f g)).submatrix e.symm e.symm =
      diagSum (window r s f) (window r s g) := by
  intro e
  ext (i|i) (j|j)
  · rfl
  · change mean (fun w => (w : ℂ) ^ (-(r i.1 - s j.1)) * (0 : ℂ)) = 0
    simp [mean]
  · change mean (fun w => (w : ℂ) ^ (-(r i.1 - s j.1)) * (0 : ℂ)) = 0
    simp [mean]
  · rfl

theorem window_perm (r s : Fin b → ℤ) (e : ι ≃ κ) (f : Circle → Sq ι) :
    let l := Equiv.prodCongr (Equiv.refl (Fin b)) e
    window r s (renameF e f) = (window r s f).submatrix l.symm l.symm := rfl

variable [Fintype ι] [DecidableEq ι]

theorem inverse_cont [TopologicalSpace X] {g : X → Sq ι} (hg : Valid k g) :
    Continuous (fun x => (g x)⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hn := ((isUnit_iff_isUnit_det _).mp (hg.2 x).1).ne_zero
  exact (continuousAt_matrix_inv (g x) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hn)).comp hg.1.continuousAt

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem diag_mul (A C : Sq ι) (B D : Sq κ) :
    diagSum A B * diagSum C D = diagSum (A * C) (B * D) := by
  simp [diagSum, fromBlocks_multiply]

theorem inverse_sum {f : Circle → Sq ι} {g : Circle → Sq κ}
    (hf : Valid k f) (hg : Valid k g) :
    inverse (plusF f g) = plusF (inverse f) (inverse g) := by
  funext w
  unfold inverse plusF
  apply inv_eq_right_inv
  rw [diag_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hf.2 w).1),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hg.2 w).1)]
  exact fromBlocks_one

theorem inverse_perm (e : ι ≃ κ) (f : Circle → Sq ι) :
    inverse (renameF e f) = renameF e (inverse f) :=
  funext fun w => inv_submatrix_equiv (f w) e.symm e.symm

end Lau.PfOddCore
end
end

section
noncomputable section
namespace Lau.PfOddCore
open Matrix

variable {ι : Type} {b : ℕ} {g : Circle → Sq ι}

theorem widen (hg : Supported 0 b g) : Supported (-(b : ℤ)) b g := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun j => if 0 ≤ j then a j else 0, fun w => ?_⟩
  rw [ha]
  have sub : Finset.Icc (0 : ℤ) b ⊆ Finset.Icc (-(b : ℤ)) b := by
    intro j hj
    simp only [Finset.mem_Icc] at *
    omega
  rw [← Finset.sum_subset sub]
  · exact Finset.sum_congr rfl fun j hj => by simp only [if_pos (Finset.mem_Icc.mp hj).1]
  · intro j hj h
    simp only [if_neg (show ¬0 ≤ j by simp only [Finset.mem_Icc] at hj h; omega), smul_zero]

theorem vanishes (F : Fourier) (hg : Supported 0 b g) : mp b g = 0 := by
  obtain ⟨a, ha⟩ := hg
  rw [funext ha]
  ext i j
  unfold mp window
  rw [F.extract, if_neg]
  · rfl
  · unfold negMode posMode
    omega

variable [Fintype ι] [DecidableEq ι]

theorem ndn (F : Fourier) (C : Crossing) (hb : 1 ≤ b) (hg : Supported 0 b g)
    (hv : Valid .odd g) :
    mp b (inverse g) * pm b g * mp b (inverse g) = mp b (inverse g) := by
  have he := congrArg Matrix.toBlocks₁₂ (C.blocks g hb (widen hg) hv)
  simpa only [fromBlocks_multiply, toBlocks_fromBlocks₁₂, vanishes F hg,
    mul_zero, zero_mul, zero_add, add_zero, mul_neg, neg_mul, neg_inj] using he

theorem main (F : Fourier) (C : Crossing) : OddCore := by
  constructor
  · intro ι _ _ b g hb hg hv N E
    have hn : E * N = N := ndn F C hb hg hv
    refine ⟨hn, ?_, Set.Subset.antisymm ?_ ?_⟩
    · change E * (N * pm b g) = E
      rw [← Matrix.mul_assoc, hn]
      rfl
    · rintro _ ⟨x, rfl⟩
      exact ⟨pm b g *ᵥ x, mulVec_mulVec _ _ _⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨N *ᵥ x, by rw [mulVec_mulVec, hn]⟩
  · intro ι X _ _ _ _ _ b g hg
    exact (window_cont F negMode posMode (g := fun x => inverse (g x)) (inverse_cont hg)).mul
      (window_cont F posMode negMode hg.1)
  · intro ι κ _ _ _ _ b f g hf hg e
    unfold oddE mp pm
    rw [inverse_sum hf hg, submatrix_mul _ _ _ e.symm _ e.symm.bijective,
      window_sum, window_sum, diag_mul]
  · intro ι κ _ _ _ _ b e f _ l
    unfold oddE mp pm
    rw [inverse_perm, window_perm, window_perm, submatrix_mul_equiv]

end Lau.PfOddCore
end
end

section
noncomputable section
namespace Lau.PfEvenCore
open Matrix

variable {ι : Type} {b : ℕ}

theorem window_star (F : Fourier) {g : Circle → Sq ι}
    (hc : Continuous g) (hh : ∀ w, (g w)ᴴ = g w) (r s : Fin b → ℤ) :
    (window r s g)ᴴ = window s r g := by
  ext i j
  have e := F.adjoint hc (s i.1 - r j.1)
  rw [funext hh, neg_sub] at e
  exact congrArg (fun M => M i.2 j.2) e.symm

variable [Fintype ι] [DecidableEq ι]

theorem square_blocks {A S D : Sq ι} (hs : Sᴴ = S) (hd : Dᴴ = D)
    (ha : A * A + S * D = A) (has : A * S = S * Aᴴ) (hda : D * A = Aᴴ * D) :
    let P := fromBlocks A S D (1 - Aᴴ)
    P * P = P := by
  intro P
  unfold P
  rw [fromBlocks_multiply, fromBlocks_inj]
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, has]
    abel
  · rw [Matrix.sub_mul, Matrix.one_mul, hda]
    abel
  · have hb := congrArg Matrix.conjTranspose ha
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hs, hd] at hb
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      show D * S + (1 - Aᴴ - (Aᴴ - Aᴴ * Aᴴ)) =
        (1 - Aᴴ) - Aᴴ + (Aᴴ * Aᴴ + D * S) by abel, hb]
    abel

theorem from_crossing {R N S C : Sq ι} (hr : Rᴴ = R) (hs : Sᴴ = S)
    (he : fromBlocks R N Nᴴ S * fromBlocks 0 C (-Cᴴ) 0 * fromBlocks R N Nᴴ S =
      fromBlocks 0 (-N) Nᴴ 0) :
    let A := Nᴴ * C
    let D := -Cᴴ * R * C
    let P := fromBlocks A S D (1 - Aᴴ)
    P * P = P := by
  simp only [fromBlocks_multiply, fromBlocks_inj, mul_zero, add_zero, zero_add,
    mul_neg, neg_mul] at he
  obtain ⟨h₁, _, h₃, h₄⟩ := he
  intro A D P
  apply square_blocks hs
  · simp only [D, conjTranspose_mul, conjTranspose_neg, conjTranspose_conjTranspose, hr,
      neg_mul, Matrix.mul_assoc]
  · have eq := congrArg (fun X => X * C) h₃
    rw [Matrix.add_mul, add_comm] at eq
    simpa only [A, D, Matrix.mul_assoc, neg_mul, mul_neg] using eq
  · rw [add_comm, ← sub_eq_add_neg, sub_eq_zero] at h₄
    simpa only [A, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h₄
  · rw [add_comm, ← sub_eq_add_neg, sub_eq_zero] at h₁
    have eq := congrArg (fun X => -Cᴴ * X * C) h₁
    simpa only [A, D, conjTranspose_mul, conjTranspose_conjTranspose, neg_mul, mul_neg, Matrix.mul_assoc] using eq

theorem initial (F : Fourier) (K : Crossing) {g : Circle → Sq ι} (hb : 1 ≤ b)
    (hg : Supported (-(b : ℤ)) b g) (hv : Valid .even g) :
    proj0 b g * proj0 b g = proj0 b g ∧ (evenS b g)ᴴ = evenS b g ∧ (evenD b g)ᴴ = evenD b g := by
  have hh : ∀ w, (g w)ᴴ = g w := fun w => (hv.2 w).2 rfl
  have hi : ∀ w, (inverse g w)ᴴ = inverse g w := by
    intro w
    rw [inverse, conjTranspose_nonsing_inv, hh]
  have hM : Continuous (inverse g) := PfOddCore.inverse_cont hv
  have hr : (mm b (inverse g))ᴴ = mm b (inverse g) := window_star F hM hi _ _
  have hs : (pp b (inverse g))ᴴ = pp b (inverse g) := window_star F hM hi _ _
  have hn : (mp b (inverse g))ᴴ = pm b (inverse g) := window_star F hM hi _ _
  have hc : (mp b g)ᴴ = pm b g := window_star F hv.1 hh _ _
  have he := K.blocks g hb hg ⟨hv.1, fun w => ⟨(hv.2 w).1, by simp⟩⟩
  dsimp only at he
  rw [← hn, ← hc] at he
  refine ⟨from_crossing hr hs he, hs, ?_⟩
  simp only [evenD, conjTranspose_mul, conjTranspose_neg, conjTranspose_conjTranspose, hr,
    neg_mul, Matrix.mul_assoc]

end Lau.PfEvenCore
end
end

section
noncomputable section
namespace Lau.PfEvenCore
open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def W (ι : Type) [DecidableEq ι] : Sq (ι ⊕ ι) :=
  fromBlocks 1 (Complex.I • (1 : Sq ι)) 1 (-(Complex.I • (1 : Sq ι)))

def V (ι : Type) [DecidableEq ι] : Sq (ι ⊕ ι) :=
  (2 : ℂ)⁻¹ • fromBlocks 1 1 (-(Complex.I • (1 : Sq ι))) (Complex.I • (1 : Sq ι))

omit [Fintype ι] [DecidableEq ι] in
theorem half_twice (A : Sq ι) : (2 : ℂ)⁻¹ • (A + A) = A := by
  rw [← two_smul ℂ A, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem vw : V ι * W ι = 1 := by
  unfold V W
  rw [Matrix.smul_mul, fromBlocks_multiply]
  simp only [neg_mul, mul_neg, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
    neg_neg, neg_add_cancel, add_neg_cancel]
  rw [fromBlocks_smul, half_twice, smul_zero, fromBlocks_one]

theorem change_coords {b : ℕ} {g : Circle → Sq ι}
    (hs : (evenS b g)ᴴ = evenS b g) (hd : (evenD b g)ᴴ = evenD b g) :
    W (Win b ι) * proj0 b g * V (Win b ι) = proj1 b g := by
  unfold W V proj0 proj1 evenTop evenC
  rw [Matrix.mul_smul, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
  simp only [conjTranspose_inv_ofNat_smul, conjTranspose_sub, conjTranspose_add,
    conjTranspose_one, conjTranspose_conjTranspose]
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_I, conjTranspose_add, hs, hd]
  simp only [fromBlocks_inj, Matrix.mul_smul, Matrix.smul_mul, neg_mul, mul_neg,
    Matrix.mul_one, Matrix.one_mul, smul_add, smul_sub, smul_neg, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel

theorem new_square {b : ℕ} {g : Circle → Sq ι}
    (hs : (evenS b g)ᴴ = evenS b g) (hd : (evenD b g)ᴴ = evenD b g)
    (hp : proj0 b g * proj0 b g = proj0 b g) :
    proj1 b g * proj1 b g = proj1 b g := by
  rw [← change_coords hs hd]
  rw [Matrix.mul_assoc (W _ * _) (V _), ← Matrix.mul_assoc (V _),
    ← Matrix.mul_assoc (V _) (W _), vw, Matrix.one_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (W _) (proj0 b g), hp]

theorem parts {b : ℕ} {g : Circle → Sq ι}
    (hs : (evenS b g)ᴴ = evenS b g) (hd : (evenD b g)ᴴ = evenD b g) :
    evenTop b g + (evenTop b g)ᴴ = 1 ∧
    (proj1 b g).toBlocks₂₂ + (proj1 b g).toBlocks₂₂ᴴ = 1 := by
  simp only [proj1, toBlocks_fromBlocks₂₂, evenTop, conjTranspose_inv_ofNat_smul]
  simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_one, conjTranspose_conjTranspose,
    conjTranspose_smul, Complex.star_def, Complex.conj_I, hs, hd, neg_smul, ← smul_add]
  constructor <;> apply Eq.trans _ (half_twice _) <;> congr 1 <;> abel

theorem unit_top {a : Sq ι} (ha : a + aᴴ = 1) : IsUnit a := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y h
  have hz : a *ᵥ (x - y) = 0 := by rw [mulVec_sub, h, sub_self]
  apply sub_eq_zero.mp
  apply dotProduct_star_self_eq_zero.mp
  have he := congrArg (fun M => star (x - y) ⬝ᵥ (M *ᵥ (x - y))) ha
  simp only [add_mulVec, one_mulVec, hz, zero_add, dotProduct_mulVec, ← star_mulVec,
    star_zero, zero_dotProduct] at he
  exact he.symm

theorem gram_unit {a c t : Sq ι} (ha : a + aᴴ = 1)
    (hp : fromBlocks a cᴴ c t * fromBlocks a cᴴ c t = fromBlocks a cᴴ c t) :
    cᴴ * c = aᴴ * a ∧ IsUnit a ∧ IsUnit c := by
  rw [fromBlocks_multiply, fromBlocks_inj] at hp
  have eq : cᴴ * c = aᴴ * a := by
    rw [show aᴴ = 1 - a by rw [← ha]; abel, Matrix.sub_mul, Matrix.one_mul,
      eq_sub_iff_add_eq, add_comm]
    exact hp.1
  refine ⟨eq, unit_top ha, isUnit_of_mul_isUnit_right (x := cᴴ) ?_⟩
  rw [eq]
  exact (unit_top (by rw [conjTranspose_conjTranspose, add_comm, ha])).mul (unit_top ha)

end Lau.PfEvenCore
end
end

section
noncomputable section
namespace Lau.PfEvenCore
open Matrix PfOddCore

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem continuous_cut (F : Fourier) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (b : ℕ) (g : X → Circle → Sq ι) (hg : Valid .even (Function.uncurry g)) :
    Continuous (fun x => proj1 b (g x)) ∧ Continuous (fun x => evenC b (g x)) := by
  have hi : Continuous (Function.uncurry fun x => inverse (g x)) := inverse_cont hg
  have hn : Continuous (fun x => mp b (inverse (g x))) := window_cont F _ _ hi
  have hc : Continuous (fun x => mp b (g x)) := window_cont F _ _ hg.1
  have hr : Continuous (fun x => mm b (inverse (g x))) := window_cont F _ _ hi
  have hs : Continuous (fun x => evenS b (g x)) := window_cont F _ _ hi
  have ha : Continuous (fun x => evenA b (g x)) := hn.matrix_conjTranspose.mul hc
  have hd : Continuous (fun x => evenD b (g x)) := (hc.matrix_conjTranspose.neg.mul hr).mul hc
  have h1 : Continuous (fun _ : X => (1 : Sq (Win b ι))) := continuous_const
  have ht := (h1.add ha).sub ha.matrix_conjTranspose
  have hu := (hd.sub hs).const_smul Complex.I
  have hcut : Continuous (fun x => evenC b (g x)) :=
    (((ha.add ha.matrix_conjTranspose).sub h1).sub
      ((hs.add hd).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  exact ⟨((ht.add hu).const_smul (2 : ℂ)⁻¹).matrix_fromBlocks hcut.matrix_conjTranspose
    hcut ((ht.sub hu).const_smul (2 : ℂ)⁻¹), hcut⟩

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem restrict_mul (e : κ ≃ ι) (A B : Sq ι) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e :=
  (submatrix_mul_equiv A B e e e).symm

theorem sum_cut (b : ℕ) {f : Circle → Sq ι} {g : Circle → Sq κ}
    (hf : Valid .even f) (hg : Valid .even g) :
    let e := Equiv.prodSumDistrib (Fin b) ι κ
    (evenC b (plusF f g)).submatrix e.symm e.symm = diagSum (evenC b f) (evenC b g) := by
  intro e
  dsimp only [e]
  unfold evenC evenA evenD evenS mp mm pp
  rw [inverse_sum hf hg]
  simp only [submatrix_smul, submatrix_add, submatrix_sub, submatrix_neg, submatrix_one_equiv,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
    ← conjTranspose_submatrix, restrict_mul, window_sum]
  simp only [diagSum, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_neg, neg_zero, sub_eq_add_neg,
    fromBlocks_add, fromBlocks_smul, smul_zero, ← fromBlocks_one (l := Win b ι) (m := Win b κ)]

theorem perm_cut (b : ℕ) (e : ι ≃ κ) (f : Circle → Sq ι) :
    let l := Equiv.prodCongr (Equiv.refl (Fin b)) e
    evenC b (renameF e f) = (evenC b f).submatrix l.symm l.symm := by
  intro l
  dsimp only [l]
  unfold evenC evenA evenD evenS mp mm pp
  rw [inverse_perm]
  simp only [window_perm, submatrix_smul, submatrix_add, submatrix_sub, submatrix_neg,
    submatrix_one_equiv, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
    ← conjTranspose_submatrix, restrict_mul]

end Lau.PfEvenCore
end
end

section
noncomputable section
namespace Lau.PfEvenCore
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem identities (F : Fourier) (K : Crossing) {b : ℕ} {g : Circle → Sq ι}
    (hb : 1 ≤ b) (hg : Supported (-(b : ℤ)) b g) (hv : Valid .even g) :
    let P := proj1 b g
    let a := evenTop b g
    let c := evenC b g
    let t := P.toBlocks₂₂
    proj0 b g * proj0 b g = proj0 b g ∧ P * P = P ∧
    a + aᴴ = 1 ∧ t + tᴴ = 1 ∧ cᴴ * c = aᴴ * a ∧ IsUnit a ∧ IsUnit c := by
  obtain ⟨hp, hs, hd⟩ := initial F K hb hg hv
  have hq := new_square hs hd hp
  obtain ⟨ha, ht⟩ := parts hs hd
  exact ⟨hp, hq, ha, ht, gram_unit (c := evenC b g) (t := (proj1 b g).toBlocks₂₂) ha hq⟩

omit [Fintype ι] [DecidableEq ι] in
theorem const_coeff (F : Fourier) (A : Sq ι) (j : ℤ) :
    coeff (fun _ => A) j = if j = 0 then A else 0 := by
  have hj : (0 ≤ j ∧ j ≤ 0) ↔ j = 0 := by omega
  simpa only [Finset.Icc_self, Finset.sum_singleton, zpow_zero, one_smul, hj] using
    F.extract 0 0 (fun _ => A) j

theorem constant (F : Fourier) (K : Crossing) (b : ℕ) {A : Sq ι} (ha : Good .even A) :
    let c := evenC b (fun _ => A)
    IsUnit c ∧ c = (-(2 : ℂ)⁻¹) • (1 + Complex.I • pp b (fun _ => A⁻¹)) ∧
    ∀ i j : Win b ι, pp b (fun _ => A⁻¹) i j = if i.1 = j.1 then A⁻¹ i.2 j.2 else 0 := by
  refine ⟨?_, ?_, ?_⟩
  · cases b with
    | zero => exact isUnit_of_subsingleton _
    | succ n =>
      have hg : Supported (-((n+1 : ℕ) : ℤ)) (n+1 : ℕ) (fun _ => A) := by
        refine ⟨fun j => if j = 0 then A else 0, fun w => ?_⟩
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj
          simp [hj]
        · simp only [Finset.mem_Icc]
          omega
      exact (identities F K (Nat.succ_pos n) hg ⟨continuous_const, fun _ => ha⟩).2.2.2.2.2.2
  · have hz : mp b (fun _ => A) = 0 := by
      ext i j
      unfold mp window
      rw [const_coeff F, if_neg]
      · rfl
      · unfold negMode posMode
        omega
    simp only [evenC, evenA, evenD, evenS, hz, mul_zero, conjTranspose_zero,
      add_zero]
    rw [neg_smul, ← smul_neg]
    congr 1
    abel
  · intro i j
    unfold pp window
    rw [const_coeff F]
    by_cases hij : i.1 = j.1
    · rw [hij, sub_self, if_pos rfl, if_pos rfl]
    · have hne : posMode i.1 - posMode j.1 ≠ 0 := by
        unfold posMode
        omega
      rw [if_neg hne, if_neg hij]
      rfl

theorem main (F : Fourier) (K : Crossing) : EvenCore where
  identities := identities F K
  cont := continuous_cut F
  sum := sum_cut
  perm := by
    intro ι κ _ _ _ _ b e f _
    exact perm_cut b e f
  constant := constant F K

end Lau.PfEvenCore
end
end

section
noncomputable section
namespace Lau.PfLaurentCuts
open OMA.S_mo_514693 Matrix

variable {d b : ℕ} {ι : Type} (D : Dictionary)
variable {f g : Fam d ι}

include D

theorem plus (hf : IsLaurent f) (hg : IsLaurent g) :
    IsLaurent (fun z => f z + g z) := by
  obtain ⟨A,rfl⟩ := hf
  obtain ⟨B,rfl⟩ := hg
  refine ⟨A+B, ?_⟩
  funext z
  obtain ⟨φ,e⟩ := D.hom z
  ext i j
  simp only [ev, map_apply, Matrix.add_apply, ← e, map_add]

theorem minus (hf : IsLaurent f) (hg : IsLaurent g) :
    IsLaurent (fun z => f z - g z) := by
  obtain ⟨A,rfl⟩ := hf
  obtain ⟨B,rfl⟩ := hg
  refine ⟨A-B, ?_⟩
  funext z
  obtain ⟨φ,e⟩ := D.hom z
  ext i j
  simp only [ev, map_apply, Matrix.sub_apply, ← e, map_sub]

theorem scale (x : ℂ) (hf : IsLaurent f) :
    IsLaurent (fun z => x • f z) := by
  obtain ⟨A,rfl⟩ := hf
  refine ⟨x • A, ?_⟩
  funext z
  obtain ⟨φ,e⟩ := D.hom z
  ext i j
  simp only [ev, map_apply, Matrix.smul_apply, ← e, map_smul]

theorem ct (hf : IsLaurent f) : IsLaurent (fun z => (f z)ᴴ) := by
  obtain ⟨A,rfl⟩ := hf
  exact ⟨adj A, funext (D.adjoint A)⟩

theorem block {p q : Fam d ι} (hf : IsLaurent f) (hg : IsLaurent g)
    (hp : IsLaurent p) (hq : IsLaurent q) :
    IsLaurent (fun z => fromBlocks (f z) (g z) (p z) (q z)) := by
  obtain ⟨A,rfl⟩ := hf
  obtain ⟨B,rfl⟩ := hg
  obtain ⟨C,rfl⟩ := hp
  obtain ⟨E,rfl⟩ := hq
  exact ⟨_, funext (D.blocks A B C E)⟩

theorem prod [Fintype ι] (hf : IsLaurent f) (hg : IsLaurent g) :
    IsLaurent (fun z => f z * g z) := by
  obtain ⟨A,rfl⟩ := hf
  obtain ⟨B,rfl⟩ := hg
  exact ⟨_, funext (D.mul A B)⟩

theorem oneEv [DecidableEq ι] (z : Torus d) :
    ev (1 : Matrix ι ι (Laurent d)) z = 1 := by
  obtain ⟨φ,e⟩ := D.hom z
  ext i j
  by_cases h : i = j <;> simp [ev, Matrix.one_apply, h, ← e]

omit D in
theorem win {u : Torus d → Circle → Sq ι}
    (hu : ∀ j, IsLaurent (fun z => coeff (u z) j)) (r s : Fin b → ℤ) :
    IsLaurent (fun z => window r s (u z)) := by
  choose A hA using hu
  refine ⟨fun i j => A (r i.1 - s j.1) i.2 j.2, ?_⟩
  funext z
  ext i j
  exact congrArg (fun F : Fam d ι => F z i.2 j.2) (hA (r i.1 - s j.1))

omit D in
theorem twist (T : Extraction) (A : Matrix ι ι (Laurent (d+1))) (n j : ℤ) :
    IsLaurent (fun z => coeff (fun w : Circle =>
      (w : ℂ) ^ n • slice (ev A) z w) j) := by
  convert T.extract A (j-n) using 1
  funext z
  ext i k
  apply congrArg mean
  funext w
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← zpow_add₀ w.coe_ne_zero,
    show -j + n = -(j-n) by omega]

variable [Fintype ι] [DecidableEq ι]

theorem invSlice {A : Matrix ι ι (Laurent (d+1))} (ha : IsUnit A) :
    ∃ B : Matrix ι ι (Laurent (d+1)), ∀ z, inverse (slice (ev A) z) = slice (ev B) z := by
  obtain ⟨u,rfl⟩ := ha
  refine ⟨↑u⁻¹, fun z => funext fun w => inv_eq_left_inv ?_⟩
  unfold slice
  rw [← D.mul, Units.inv_mul, oneEv D]

theorem herm (T : Extraction) {A : Matrix ι ι (Laurent (d+1))} (ha : IsUnit A) (b : ℕ) :
    IsLaurent (fun z => proj1 b (slice (ev A) z)) ∧ IsLaurent (evenCut b (ev A)) := by
  obtain ⟨B,hB⟩ := invSlice D ha
  let u := slice (ev A)
  have hi : ∀ j, IsLaurent (fun z => coeff (inverse (u z)) j) := by
    simp only [u,hB]
    exact T.extract B
  have hc : IsLaurent (fun z => mp b (u z)) := win (T.extract A) _ _
  have hA : IsLaurent (fun z => evenA b (u z)) :=
    prod D (ct D (win hi negMode posMode)) hc
  have hS : IsLaurent (fun z => evenS b (u z)) := win hi _ _
  have hD : IsLaurent (fun z => evenD b (u z)) := by
    have hn := scale D (-1) (ct D hc)
    simp only [neg_one_smul] at hn
    exact prod D (prod D hn (win hi negMode negMode)) hc
  have h1 : IsLaurent (fun _ : Torus d => (1 : Sq (Win b ι))) := ⟨1, funext (oneEv D)⟩
  have hC : IsLaurent (evenCut b (ev A)) :=
    scale D _ (minus D (minus D (plus D hA (ct D hA)) h1) (scale D _ (plus D hS hD)))
  have x := minus D (plus D h1 hA) (ct D hA)
  have y := scale D Complex.I (minus D hD hS)
  exact ⟨block D (scale D _ (plus D x y)) (ct D hC) hC (scale D _ (minus D x y)), hC⟩

theorem mainAux (T : Extraction) : LaurentCuts := by
  constructor
  · intro d ι _ _ b G hg _
    obtain ⟨B,hB⟩ := invSlice D hg
    simp only [oddE,hB]
    exact prod D (win (T.extract B) negMode posMode) (win (T.extract G) posMode negMode)
  · intro d ι _ _ m F hf _
    obtain ⟨B,hB⟩ := invSlice D hf
    have hshift (z : Torus d) : inverse (shift m (slice (ev F) z)) =
        fun w : Circle => (w : ℂ) ^ (-(m : ℤ)) • slice (ev B) z w := by
      funext w
      apply inv_eq_left_inv
      rw [← hB, inverse, shift, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ w.coe_ne_zero), one_smul]
      exact Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
        (((D.unit hf).2 (append z w)).1))
    unfold cutE oddE
    simp only [hshift]
    exact prod D (win (twist T B (-(m : ℤ))) negMode posMode)
      (win (twist T F m) posMode negMode)
  · intro d ι _ _ H hh _
    exact herm D T hh

omit D in
theorem main : Dictionary → Extraction → Fourier → LaurentCuts :=
  fun dict extn _ => mainAux dict extn

end Lau.PfLaurentCuts
end
end

section
noncomputable section
namespace Lau.PfCutSums
open Matrix

variable {d m b : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {f : Fam (d+1) ι} {g : Fam (d+1) κ} {k : Kind}

theorem sliceValid (hf : Valid k f) (z : Torus d) : Valid k (slice f z) :=
  ⟨hf.1.comp (Continuous.finSnoc (A := fun _ : Fin (d+1) => Circle)
    (continuous_const (y := z)) continuous_id), fun _ => hf.2 _⟩

theorem joint (hf : Valid k f) : Valid k (Function.uncurry (slice f)) :=
  ⟨hf.1.comp (Continuous.finSnoc (A := fun _ : Fin (d+1) => Circle)
    continuous_fst continuous_snd), fun _ => hf.2 _⟩

theorem shiftGood {A : Sq ι} (hA : Good .odd A) (m : ℕ) (w : Circle) :
    Good .odd ((w : ℂ)^m • A) :=
  ⟨IsUnit.smul (Units.mk0 _ (pow_ne_zero m w.coe_ne_zero)) hA.1, by simp⟩

theorem shiftedValid (hf : Valid .odd f) (m : ℕ) (z : Torus d) :
    Valid .odd (shift m (slice f z)) :=
  ⟨(continuous_subtype_val.pow m).smul (sliceValid hf z).1,
    fun w => shiftGood (hf.2 _) m w⟩

theorem idem (B : Bands) (O : OddCore) (hm : 1 ≤ m) (hf : Valid .odd f)
    (hb : Banded m f) (z : Torus d) : cutE m f z * cutE m f z = cutE m f z :=
  (O.polynomial (b := 2*m) (by omega) (B.shifted (hb z)) (shiftedValid hf m z)).2.1

theorem splitE (O : OddCore) (hf : Valid .odd f) (hg : Valid .odd g) (m : ℕ) (z : Torus d) :
    let e := Equiv.prodSumDistrib (Fin (2*m)) ι κ
    (cutE m (plusF f g) z).submatrix e.symm e.symm = diagSum (cutE m f z) (cutE m g z) := by
  have eq : shift m (slice (plusF f g) z) =
      plusF (shift m (slice f z)) (shift m (slice g z)) := by
    funext w
    simp [shift, slice, plusF, diagSum, fromBlocks_smul]
  unfold cutE
  rw [eq]
  exact O.sum _ (shiftedValid hf m z) (shiftedValid hg m z)

theorem splitH {μ : Type} [DecidableEq μ] (e : μ ≃ (ι ⊕ κ)) (A : Sq μ)
    (B : Sq ι) (C : Sq κ) (he : A.submatrix e.symm e.symm = diagSum B C) :
    (h A).submatrix e.symm e.symm = diagSum (h B) (h C) := by
  unfold h
  change A.submatrix e.symm e.symm + Aᴴ.submatrix e.symm e.symm -
    (1 : Sq μ).submatrix e.symm e.symm = _
  rw [← conjTranspose_submatrix, he, submatrix_one_equiv]
  ext (i|i) (j|j) <;> simp [diagSum, Matrix.one_apply]

theorem oddValid (S : Signs) (B : Bands) (O : OddCore) (hm : 1 ≤ m) (hf : Valid .odd f)
    (hb : Banded m f) : Valid .even (oddCut m f) := by
  apply S.valid (E := cutE m f) _ (idem B O hm hf hb)
  apply O.cont (2*m) (fun z => shift m (slice f z))
  exact ⟨((continuous_subtype_val.comp continuous_snd).pow m).smul (joint hf).1,
    fun x => shiftGood (hf.2 _) m x.2⟩

theorem evenValid (E : EvenCore) (hb : 1 ≤ b) (hf : Valid .even f)
    (hs : Banded b f) : Valid .odd (evenCut b f) :=
  ⟨(E.cont b (slice f) (joint hf)).2, fun z =>
    ⟨(E.identities hb (hs z) (sliceValid hf z)).2.2.2.2.2.2, by simp⟩⟩

theorem main : Paths → Ranks → Signs → Bands → Dictionary → FreeImage → OddCore →
    EvenCore → LaurentCuts → CutSums := by
  intro P R S B D F O E L
  constructor
  · intro d ι κ _ _ _ _ m f g hm hv hb
    obtain ⟨hf,hg⟩ := P.parts hv
    let e := Equiv.prodSumDistrib (Fin (2*m)) ι κ
    have he : renameF e (oddCut m (plusF f g)) = plusF (oddCut m f) (oddCut m g) :=
      funext fun z => splitH e _ _ _ (splitE O hf hg m z)
    rw [← he]
    exact P.perm e (oddValid S B O hm hv hb)
  · intro d ι κ _ _ _ _ b f g hb hv hs
    obtain ⟨hf,hg⟩ := P.parts hv
    let e := Equiv.prodSumDistrib (Fin b) ι κ
    have he : renameF e (evenCut b (plusF f g)) = plusF (evenCut b f) (evenCut b g) :=
      funext fun z => E.sum b (sliceValid hf z) (sliceValid hg z)
    rw [← he]
    exact P.perm e (evenValid E hb hv hs)
  · intro d ι κ _ _ _ _ m f g hf hg z
    let e := Equiv.prodSumDistrib (Fin (2*m)) ι κ
    unfold oddRank
    rw [← rank_submatrix (cutE m (plusF f g) z) e.symm e.symm, splitE O hf hg, R.sum]
  · intro d ι _ _ b G hb hu hs
    exact F.constant (L.polynomial hu hs) fun z =>
      (O.polynomial hb (hs z) (sliceValid (D.unit hu) z)).2.1
  · intro d ι _ _ m A hm hu hb
    exact F.constant (L.shifted hu hb) (idem B O hm (D.unit hu) hb)
  · intro d b _
    have hg : Good .even (1 : Sq (Fin 1)) := ⟨isUnit_one, fun _ => isHermitian_one⟩
    exact P.constants (k := .odd) (A := evenC b (fun _ => (1 : Sq (Fin 1))))
      (B := 1) ⟨(E.constant b hg).1, by simp⟩ ⟨isUnit_one, by simp⟩

end Lau.PfCutSums
end
end

section
noncomputable section
namespace Lau.PfDoubling
open OMA.S_mo_514693 Matrix

variable {d : ℕ} {ι κ μ : Type}

theorem evalOne (D : Dictionary) [DecidableEq ι] (z : Torus d) :
    ev (1 : Matrix ι ι (Laurent d)) z = 1 := by
  obtain ⟨φ,e⟩ := D.hom z
  ext i j
  by_cases h : i = j <;> simp [ev, Matrix.one_apply, h, ← e]

theorem evalZero (D : Dictionary) (z : Torus d) :
    ev (0 : Matrix ι κ (Laurent d)) z = 0 := by
  obtain ⟨φ,e⟩ := D.hom z
  ext i j
  simp [ev, ← e]

def half (ι : Type) [DecidableEq ι] : Sq ι := (2 : ℂ)⁻¹ • (1 : Sq ι)


variable [DecidableEq ι] [DecidableEq κ]

def inc (ι κ R : Type) [DecidableEq ι] [DecidableEq κ] [Ring R] :
    Matrix ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ((ι ⊕ ι) ⊕ κ) R :=
  fromRows (fromBlocks (fromCols 1 0) 0 0 1) (fromBlocks (fromCols 0 1) 0 0 1)

def ret (ι : Type) [DecidableEq ι] {R : Type} [Ring R] (q : Matrix κ κ R) :
    Matrix ((ι ⊕ ι) ⊕ κ) ((ι ⊕ κ) ⊕ (ι ⊕ κ)) R :=
  fromCols (fromBlocks (fromRows 1 0) 0 0 q) (fromBlocks (fromRows 0 1) 0 0 q)

theorem evalInc (D : Dictionary) (z : Torus d) :
    ev (inc ι κ (Laurent d)) z = inc ι κ ℂ := by
  obtain ⟨φ,e⟩ := D.hom z
  ext ((i|i)|(i|i)) ((j|j)|j) <;>
    simp [ev,inc, Matrix.one_apply, ← e, apply_ite φ]

theorem evalRet (D : Dictionary) (z : Torus d) :
    ev (ret ι ((2 : ℂ)⁻¹ • (1 : Matrix κ κ (Laurent d)))) z = ret ι (half κ) := by
  obtain ⟨φ,e⟩ := D.hom z
  ext ((i|i)|i) ((j|j)|(j|j)) <;>
    simp [ev,ret,half, Matrix.one_apply, ← e, apply_ite φ, map_smul]

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem half_add : half κ + half κ = 1 := by
  unfold half
  rw [← add_smul, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]

theorem retract : ret ι (half κ) * inc ι κ ℂ = 1 := by
  simp only [ret, inc, fromCols_mul_fromRows, fromBlocks_multiply, fromRows_mul_fromCols,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, fromBlocks_add,
    half_add, fromBlocks_one]

theorem enlarge (A B C U : Sq ι) :
    inc ι κ ℂ * diagSum (fromBlocks A B C U) (1 : Sq κ) * ret ι (half κ) =
    fromBlocks (diagSum A (half κ)) (diagSum B (half κ))
      (diagSum C (half κ)) (diagSum U (half κ)) := by
  unfold inc ret
  rw [fromRows_mul, fromRows_mul_fromCols]
  simp [diagSum, fromBlocks_multiply, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem squareSize (R : Ranks) (Z : Matrix (ι ⊕ ι) κ ℂ) (L : Matrix κ (ι ⊕ ι) ℂ)
    (hl : L * Z = 1) (hp : Z * L + signature ι ι * (Z * L)ᴴ * signature ι ι = 1) :
    Fintype.card ι = Fintype.card κ := by
  have hj : (signature ι ι : Sq _) * signature ι ι = 1 := by
    simp [signature,diagSum,fromBlocks_multiply]
  have hr : (Z * L).trace = ((Z * L).rank : ℂ) :=
    R.trace _ (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc L,hl,Matrix.one_mul])
  have ht := congrArg Matrix.trace hp
  rw [trace_add, trace_mul_comm (_ * _), ← Matrix.mul_assoc, hj, one_mul,
    trace_conjTranspose, hr, star_natCast, trace_one, Fintype.card_sum] at ht
  have he := hr.symm
  rw [trace_mul_comm,hl,trace_one] at he
  rw [he, Nat.cast_add] at ht
  have hn : Fintype.card κ + Fintype.card κ = Fintype.card ι + Fintype.card ι := by
    exact_mod_cast ht
  omega

theorem squareSplit (R : Ranks)
    (Z : Matrix (ι ⊕ ι) κ (Laurent d)) (L : Matrix κ (ι ⊕ ι) (Laurent d))
    (hl : ∀ z, ev L z * ev Z z = 1)
    (hp : ∀ z, let P := ev Z z * ev L z
               P + signature ι ι * Pᴴ * signature ι ι = 1) :
    ∃ (W : Matrix (ι ⊕ ι) ι (Laurent d)) (V : Matrix ι (ι ⊕ ι) (Laurent d)),
      (∀ z, ev V z * ev W z = 1) ∧ (∀ z, ev W z * ev V z = ev Z z * ev L z) := by
  let e : ι ≃ κ := Fintype.equivOfCardEq (squareSize R _ _ (hl 1) (hp 1))
  refine ⟨Z.submatrix id e,L.submatrix e id,fun z => ?_,fun z => ?_⟩
  · change (ev L z).submatrix e (Equiv.refl _) * (ev Z z).submatrix (Equiv.refl _) e = _
    rw [submatrix_mul_equiv,hl,submatrix_one_equiv]
  · change (ev Z z).submatrix id e * (ev L z).submatrix e id = _
    rw [submatrix_mul_equiv,submatrix_id_id]

omit [Fintype ι] in
theorem half_adj : (half ι)ᴴ = half ι := by
  simp [half]

theorem complement (A C U : Sq ι) (ha : A + Aᴴ = 1) (hu : U + Uᴴ = 1) :
    let P := fromBlocks A Cᴴ C U
    P + signature ι ι * Pᴴ * signature ι ι = 1 := by
  simp [signature,diagSum,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_add,ha,hu]

omit [Fintype ι] [Fintype κ] in
theorem extendEq (A : Sq ι) (ha : A + Aᴴ = 1) :
    diagSum A (half κ) + (diagSum A (half κ))ᴴ = 1 := by
  simp [diagSum,fromBlocks_conjTranspose,fromBlocks_add,ha,half_adj,half_add]

theorem getSplit (D : Dictionary) (T : Extraction) (R : Ranks) (F : FreeImage)
    (A C U : Fam d ι) (ha : ∀ z, A z + (A z)ᴴ = 1) (hu : ∀ z, U z + (U z)ᴴ = 1)
    (hl : IsLaurent (fun z => fromBlocks (A z) (C z)ᴴ (C z) (U z)))
    (hi : ∀ z, let p := fromBlocks (A z) (C z)ᴴ (C z) (U z)
               p * p = p) :
    ∃ (k : ℕ) (Z : Matrix ((ι ⊕ Fin k) ⊕ (ι ⊕ Fin k)) (ι ⊕ Fin k) (Laurent d))
      (L : Matrix (ι ⊕ Fin k) ((ι ⊕ Fin k) ⊕ (ι ⊕ Fin k)) (Laurent d)),
      (∀ z, ev L z * ev Z z = 1) ∧
      (∀ z, let q := half (Fin k)
            ev Z z * ev L z = fromBlocks (diagSum (A z) q) (diagSum (C z) q)ᴴ
              (diagSum (C z) q) (diagSum (U z) q)) := by
  obtain ⟨P,hP⟩ := hl
  have hiP : P * P = P := by
    apply T.faithful
    funext z
    rw [D.mul,hP]
    exact hi z
  obtain ⟨k,m,W,V,hw,hv⟩ := F.split P hiP
  let Z := inc ι (Fin k) (Laurent d) * W
  let L := V * ret ι ((2 : ℂ)⁻¹ • (1 : Matrix (Fin k) (Fin k) (Laurent d)))
  have hL (z : Torus d) : ev L z * ev Z z = 1 := by
    unfold L Z
    rw [D.mul,D.mul,evalInc D,evalRet D,Matrix.mul_assoc,← Matrix.mul_assoc (ret _ _),
      retract,Matrix.one_mul,← D.mul,hv,evalOne D]
  have hZ (z : Torus d) : ev Z z * ev L z =
      fromBlocks (diagSum (A z) (half (Fin k))) (diagSum (C z) (half (Fin k)))ᴴ
        (diagSum (C z) (half (Fin k))) (diagSum (U z) (half (Fin k))) := by
    unfold L Z
    rw [D.mul,D.mul,evalInc D,evalRet D,← Matrix.mul_assoc,Matrix.mul_assoc _ (ev W z),
      ← D.mul,hw,D.blocks,hP,evalZero D,evalZero D,evalOne D]
    simpa only [diagSum,fromBlocks_conjTranspose,conjTranspose_zero,half_adj] using
      (enlarge (κ := Fin k) (A z) (C z)ᴴ (C z) (U z))
  obtain ⟨X,Y,hx,hy⟩ := squareSplit R Z L hL (by
    intro z
    dsimp only
    rw [hZ]
    exact complement _ _ _ (extendEq _ (ha z)) (extendEq _ (hu z)))
  exact ⟨k,X,Y,hx,fun z => (hy z).trans (hZ z)⟩

end Lau.PfDoubling
end
end

section
noncomputable section
namespace Lau.PfDoubling
open OMA.S_mo_514693 Matrix
open scoped ComplexOrder

variable {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℕ}

theorem sigSq : (signature ι ι : Sq _) * signature ι ι = 1 := by
  simp [signature,diagSum,fromBlocks_multiply]

omit [Fintype ι] in
theorem sigEv (D : Dictionary) (z : Torus d) :
    ev (signature ι ι) z = signature ι ι := by
  have hneg : ev (-1 : Matrix ι ι (Laurent d)) z = -1 := by
    obtain ⟨φ,e⟩ := D.hom z
    ext i j
    by_cases h : i = j <;> simp [ev,h,← e]
  unfold signature diagSum
  rw [D.blocks,evalOne D,evalZero D,hneg]

def completeM (Z : Matrix (ι ⊕ ι) ι (Laurent d)) (L : Matrix ι (ι ⊕ ι) (Laurent d)) :=
  fromCols Z (signature ι ι * adj L)

theorem completeEv (D : Dictionary) (Z : Matrix (ι ⊕ ι) ι (Laurent d))
    (L : Matrix ι (ι ⊕ ι) (Laurent d)) (z : Torus d) :
    ev (completeM Z L) z = fromCols (ev Z z) (signature ι ι * (ev L z)ᴴ) := by
  rw [← D.adjoint,← sigEv D z,← D.mul]
  exact fromCols_map _ _ _

theorem completeUnit (D : Dictionary) (T : Extraction) (Z : Matrix (ι ⊕ ι) ι (Laurent d))
    (L : Matrix ι (ι ⊕ ι) (Laurent d))
    (hp : ∀ z, let P := ev Z z * ev L z
               P + signature ι ι * Pᴴ * signature ι ι = 1) :
    IsUnit (completeM Z L) := by
  let N := fromRows L (adj Z * signature ι ι)
  have hn : completeM Z L * N = 1 := by
    apply T.faithful
    funext z
    have he : ev N z = fromRows (ev L z) (ev (adj Z * signature ι ι) z) :=
      fromRows_map _ _ _
    rw [D.mul,completeEv D,he,D.mul,D.adjoint,sigEv D,fromCols_mul_fromRows,evalOne D]
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using hp z
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hn)

theorem isotropic (Z : Matrix (ι ⊕ ι) ι ℂ) (L : Matrix ι (ι ⊕ ι) ℂ)
    (hl : L * Z = 1) (hp : Z * L + signature ι ι * (Z * L)ᴴ * signature ι ι = 1) :
    Zᴴ * (signature ι ι : Sq _) * Z = (0 : Sq ι) := by
  have hz := congrArg (fun P => P * Z) hp
  change (Z * L + signature ι ι * (Z * L)ᴴ * signature ι ι) * Z = (1 : Sq (ι ⊕ ι)) * Z at hz
  rw [Matrix.add_mul,Matrix.mul_assoc Z,hl,Matrix.mul_one,Matrix.one_mul] at hz
  have h0 := add_left_cancel (hz.trans (add_zero Z).symm)
  have h1 := congrArg (fun A => Zᴴ * (signature ι ι : Sq _) * A) h0
  change Zᴴ * (signature ι ι : Sq _) * (signature ι ι * (Z * L)ᴴ * signature ι ι * Z) =
    Zᴴ * (signature ι ι : Sq _) * (0 : Matrix (ι ⊕ ι) ι ℂ) at h1
  rw [Matrix.mul_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Zᴴ
    (signature ι ι) (signature ι ι), sigSq, Matrix.mul_one,← conjTranspose_mul,
    Matrix.mul_assoc Z,hl,Matrix.mul_one] at h1
  exact h1

theorem gramUnit (Z : Matrix (ι ⊕ ι) ι ℂ) (L : Matrix ι (ι ⊕ ι) ℂ)
    (hl : L * Z = 1) (t : unitInterval) :
    IsUnit ((1 - (t : ℝ)) • (1 : Sq ι) + (t : ℝ) • (Zᴴ * Z)) := by
  apply PosDef.isUnit
  have hi : Function.Injective Z.mulVec := by
    intro x y h
    have e := congrArg L.mulVec h
    simpa only [mulVec_mulVec,hl,one_mulVec] using e
  have hg := PosDef.conjTranspose_mul_self Z hi
  rcases t.2.2.eq_or_lt with h|h
  · simpa [h] using hg
  · exact (PosDef.one.smul (sub_pos.mpr h)).add_posSemidef (hg.posSemidef.smul t.2.1)

def interp (Z : Matrix (ι ⊕ ι) ι ℂ) (L : Matrix ι (ι ⊕ ι) ℂ) (t : unitInterval) :=
  fromCols Z (signature ι ι * ((1 - (t : ℝ)) • Lᴴ + (t : ℝ) • Z))

theorem interpUnit (Z : Matrix (ι ⊕ ι) ι ℂ) (L : Matrix ι (ι ⊕ ι) ℂ)
    (hl : L * Z = 1) (hi : Zᴴ * (signature ι ι : Sq _) * Z = (0 : Sq ι)) (t : unitInterval) :
    IsUnit (interp Z L t) := by
  have hu : IsUnit (fromRows L (Zᴴ * signature ι ι) * interp Z L t) := by
    unfold interp
    rw [fromRows_mul_fromCols,hi,hl,← Matrix.mul_assoc (Zᴴ * _), Matrix.mul_assoc Zᴴ,
      sigSq,Matrix.mul_one,isUnit_iff_isUnit_det,det_fromBlocks_zero₂₁,det_one,one_mul,
      Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,← conjTranspose_mul,hl,conjTranspose_one]
    exact (isUnit_iff_isUnit_det _).mp (gramUnit Z L hl t)
  exact isUnit_of_mul_isUnit_right hu

theorem interpPath (D : Dictionary) (P : Paths) (Z : Matrix (ι ⊕ ι) ι (Laurent d))
    (L : Matrix ι (ι ⊕ ι) (Laurent d)) (hl : ∀ z, ev L z * ev Z z = 1)
    (hp : ∀ z, let Q := ev Z z * ev L z
               Q + signature ι ι * Qᴴ * signature ι ι = 1) :
    Stable .odd (ev (completeM Z L)) (fun z => fromCols (ev Z z) (signature ι ι * ev Z z)) := by
  apply P.ofPath (p := fun x => interp (ev Z x.2) (ev L x.2) x.1)
  refine ⟨⟨?_,fun x => ⟨interpUnit _ _ (hl x.2) (isotropic _ _ (hl x.2) (hp x.2)) x.1,
    by simp⟩⟩,?_,?_⟩
  · have ht : Continuous (fun x : unitInterval × Torus d => (x.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hz := (D.cont Z).comp (continuous_snd (X := unitInterval))
    have hw := (continuous_const (y := (signature ι ι : Sq _))).matrix_mul
      (((continuous_const (y := (1 : ℝ))).sub ht).smul
        ((D.cont L).comp continuous_snd).matrix_conjTranspose |>.add (ht.smul hz))
    apply continuous_matrix
    intro i j
    cases j with
    | inl j => exact hz.matrix_elem i j
    | inr j => exact hw.matrix_elem i j
  · intro z
    simp [interp,completeEv D]
  · intro z
    simp [interp]

end Lau.PfDoubling
end
end

section
noncomputable section
namespace Lau.PfDoubling
open Matrix
open scoped ComplexOrder

variable {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem accUnit (A : Sq ι) (h : (A + Aᴴ).PosDef) : IsUnit A := by
  by_contra hu
  obtain ⟨a,b,hab⟩ := Function.not_injective_iff.mp <| mulVec_injective_iff_isUnit.not.mpr hu
  have hx : a - b ≠ 0 := sub_ne_zero.mpr hab.2
  have hz : A *ᵥ (a - b) = 0 := by rw [mulVec_sub,hab.1,sub_self]
  have hp := h.dotProduct_mulVec_pos hx
  rw [add_mulVec,hz,zero_add,dotProduct_mulVec,vecMul_conjTranspose,star_star,hz] at hp
  simpa using hp

theorem accLine (A : Sq ι) (ha : A + Aᴴ = 1) (t : unitInterval) :
    IsUnit (A + (t : ℝ) • Aᴴ) := by
  apply accUnit
  rw [conjTranspose_add,conjTranspose_smul,star_trivial,conjTranspose_conjTranspose,
    add_add_add_comm,← smul_add,add_comm Aᴴ,ha]
  exact PosDef.one.add_posSemidef (PosSemidef.one.smul t.2.1)

theorem accPath (P : Paths) {A : Fam d ι} (hc : Continuous A) (ha : ∀ z, A z + (A z)ᴴ = 1) :
    Stable .odd A (fun _ => (1 : Sq ι)) := by
  apply P.ofPath (p := fun x => A x.2 + (x.1 : ℝ) • (A x.2)ᴴ)
  refine ⟨⟨?_,fun x => ⟨accLine _ (ha _) _,by simp⟩⟩,?_,?_⟩
  · exact (hc.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      (hc.comp continuous_snd).matrix_conjTranspose)
  · simp
  · simpa using ha

theorem prods (P : Paths) {f g : Fam d ι} (hf : Valid .odd f) (hg : Valid .odd g) :
    Stable .odd (plusF f g) (fun z => f z * g z) := by
  have h := P.product hf hg
  exact P.trans h (P.discard (P.parts (P.endpoints h).2).1 ⟨isUnit_one,by simp⟩)

theorem commuteF (P : Paths) {f : Fam d ι} {g : Fam d κ} (h : Valid .odd (plusF f g)) :
    Stable .odd (plusF f g) (plusF g f) := by
  have e : renameF (Equiv.sumComm ι κ) (plusF f g) = plusF g f := by
    funext z
    ext (i|i) (j|j) <;> rfl
  exact e ▸ P.perm (Equiv.sumComm ι κ) h

theorem rearrange (P : Paths) {Y R X : Fam d ι}
    (h : Valid .odd (plusF (plusF Y R) X)) :
    Stable .odd (plusF (plusF Y R) X) (plusF Y (plusF X R)) := by
  let e := (Equiv.sumAssoc ι ι ι).trans
    (Equiv.sumCongr (Equiv.refl ι) (Equiv.sumComm ι ι))
  have he : renameF e (plusF (plusF Y R) X) = plusF Y (plusF X R) := by
    funext z
    ext (i|(i|i)) (j|(j|j)) <;> rfl
  rw [← he]
  exact P.perm e h

theorem cancelFactors (P : Paths) {c : Fam d κ} {X Y R : Fam d ι}
    (hx : Valid .odd X) (hy : Valid .odd Y) (hr : Valid .odd R)
    (h1 : Stable .odd c (fun z => Y z * R z))
    (h2 : Stable .odd (fun z => X z * R z) (fun _ => (1 : Sq ι))) :
    Stable .odd (twice c X) (plusF X Y) := by
  have a := P.add (P.trans h1 (P.symm (prods P hy hr))) (P.refl hx)
  have b := P.trans a (rearrange P (P.endpoints a).2)
  have e := P.trans b (P.add (P.refl hy) (P.trans (prods P hx hr) h2))
  have f := P.trans e (P.discard hy (A := 1) ⟨isUnit_one,by simp⟩)
  have g := P.add f (P.refl hx)
  exact P.trans g (commuteF P (P.endpoints g).2)

def mix (ι : Type) [DecidableEq ι] : Sq (ι ⊕ ι) := fromBlocks 1 1 1 (-1)

theorem mixUnit : IsUnit (mix ι) := by
  apply (isUnit_iff_isUnit_det _).mpr
  apply isUnit_det_of_right_inverse (B := fromBlocks (half ι) (half ι) (half ι) (-half ι))
  simp [mix,fromBlocks_multiply,half_add]

theorem finishMix (P : Paths) {X Y : Fam d ι} (hv : Valid .odd (plusF X Y)) :
    Stable .odd (plusF X Y) (fun z => fromCols (fromRows (X z) (Y z))
      (signature ι ι * fromRows (X z) (Y z))) := by
  have hg : Good .odd (mix ι) := ⟨mixUnit,by simp⟩
  have e : (fun z => fromCols (fromRows (X z) (Y z))
      (signature ι ι * fromRows (X z) (Y z))) =
      (fun z => plusF X Y z * mix ι) := by
    funext z
    simp [signature,diagSum,plusF,mix,fromBlocks_mul_fromRows,fromBlocks_multiply,
      fromCols_fromRows_eq_fromBlocks]
  rw [e]
  exact P.trans (P.symm (P.discard hv hg)) (prods P hv ⟨continuous_const,fun _ => hg⟩)

theorem halfUnit : IsUnit (half ι) :=
  accUnit _ (by rw [half_adj,half_add]; exact PosDef.one)

theorem compare (P : Paths) (C : Fam d κ) (X Y R : Fam d (κ ⊕ ι))
    (hc : Valid .odd C) (cx : Continuous X) (cy : Continuous Y) (cr : Continuous R)
    (ha : ∀ z, X z * R z + (X z * R z)ᴴ = 1)
    (he : ∀ z, Y z * R z = diagSum (C z) (half ι)) :
    Valid .odd X ∧ Stable .odd (twice C X) (fun z => fromCols (fromRows (X z) (Y z))
      (signature (κ ⊕ ι) (κ ⊕ ι) * fromRows (X z) (Y z))) := by
  have h1 : Stable .odd C (fun z => Y z * R z) := by
    rw [show (fun z => Y z * R z) = plusF C (fun _ => half ι) from funext he]
    exact P.symm (P.discard hc ⟨halfUnit,by simp⟩)
  have h2 := accPath P (cx.mul cr) ha
  have hx : Valid .odd X :=
    ⟨cx,fun z => ⟨isUnit_of_mul_isUnit_left (((P.endpoints h2).1.2 z).1),by simp⟩⟩
  have hy : Valid .odd Y :=
    ⟨cy,fun z => ⟨isUnit_of_mul_isUnit_left (((P.endpoints h1).2.2 z).1),by simp⟩⟩
  have hr : Valid .odd R :=
    ⟨cr,fun z => ⟨isUnit_of_mul_isUnit_right (((P.endpoints h2).1.2 z).1),by simp⟩⟩
  have h := cancelFactors P hx hy hr h1 h2
  exact ⟨hx, P.trans h (finishMix P (P.endpoints h).2)⟩

end Lau.PfDoubling
end
end

section
noncomputable section
namespace Lau.PfDoubling
open OMA.S_mo_514693 Matrix

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem assemble (D : Dictionary) (T : Extraction) (P : Paths)
    (R : Ranks) (F : FreeImage) (A C U : Fam d ι)
    (hc : Valid .odd C) (ha : ∀ z, A z + (A z)ᴴ = 1) (hu : ∀ z, U z + (U z)ᴴ = 1)
    (hl : IsLaurent (fun z => fromBlocks (A z) (C z)ᴴ (C z) (U z)))
    (hi : ∀ z, let p := fromBlocks (A z) (C z)ᴴ (C z) (U z)
               p * p = p) :
    ∃ (k : ℕ) (X : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) (Laurent d))
      (M : Matrix ((ι ⊕ Fin k) ⊕ (ι ⊕ Fin k)) ((ι ⊕ Fin k) ⊕ (ι ⊕ Fin k)) (Laurent d)),
      Valid .odd (ev X) ∧ IsUnit M ∧ Stable .odd (twice C (ev X)) (ev M) := by
  obtain ⟨k,Z,L,hL,hZ⟩ := getSplit D T R F A C U ha hu hl hi
  have hp (z : Torus d) :
      let Q := ev Z z * ev L z
      Q + signature (ι ⊕ Fin k) (ι ⊕ Fin k) * Qᴴ * signature (ι ⊕ Fin k) (ι ⊕ Fin k) = 1 := by
    dsimp only
    rw [hZ]
    exact complement _ _ _ (extendEq _ (ha z)) (extendEq _ (hu z))
  let X := Z.toRows₁
  let Y := Z.toRows₂
  let B := L.toCols₁
  have rows (z : Torus d) : fromRows (ev X z) (ev Y z) = ev Z z :=
    fromRows_toRows (ev Z z)
  have cols (z : Torus d) : fromCols (ev B z) (ev L.toCols₂ z) = ev L z :=
    fromCols_toCols (ev L z)
  have pair (z : Torus d) : ev X z * ev B z = diagSum (A z) (half (Fin k)) ∧
      ev Y z * ev B z = diagSum (C z) (half (Fin k)) := by
    have h := hZ z
    rw [← rows,← cols,fromRows_mul_fromCols] at h
    exact ⟨congrArg toBlocks₁₁ h,congrArg toBlocks₂₁ h⟩
  obtain ⟨hx,hs⟩ := compare P C (ev X) (ev Y) (ev B) hc (D.cont X) (D.cont Y) (D.cont B)
    (fun z => by rw [(pair z).1]; exact extendEq _ (ha z)) (fun z => (pair z).2)
  simp only [rows] at hs
  exact ⟨k,X,completeM Z L,hx,completeUnit D T Z L hp,
    P.trans hs (P.symm (interpPath D P Z L hL hp))⟩

theorem main : Dictionary → Extraction → Paths → Ranks → FreeImage → EvenCore →
    LaurentCuts → Doubling := by
  intro D T P R F E K d ι _ _ b H hH hAdj hb hs
  let g := slice (ev H)
  have hv (z : Torus d) : Valid .even (g z) := by
    refine ⟨(D.cont H).comp (Continuous.finSnoc (A := fun _ : Fin (d+1) => Circle)
      (continuous_const (y := z)) continuous_id),fun w => ⟨((D.unit hH).2 (append z w)).1,?_⟩⟩
    intro _
    change (ev H (append z w))ᴴ = ev H (append z w)
    rw [← D.adjoint,hAdj]
  have he := fun z => E.identities hb (hs z) (hv z)
  obtain ⟨hl,hc⟩ := K.hermitian hH hAdj b
  have vc : Valid .odd (evenCut b (ev H)) := by
    obtain ⟨V,hV⟩ := hc
    exact ⟨hV ▸ D.cont V, fun z => ⟨(he z).2.2.2.2.2.2,by simp⟩⟩
  exact assemble D T P R F (fun z => evenTop b (g z)) (evenCut b (ev H))
    (fun z => (proj1 b (g z)).toBlocks₂₂) vc (fun z => (he z).2.2.1)
    (fun z => (he z).2.2.2.1) hl (fun z => (he z).2.1)

end Lau.PfDoubling
end
end

section
noncomputable section
namespace Lau.PfOddValues
open Matrix

variable {ι : Type} {m : ℕ}

theorem pairCoeff (F : Fourier) (a b : ℤ) (A B : Sq ι) (k : ℤ) :
    coeff (fun w : Circle => (w : ℂ)^a • A + (w : ℂ)^b • B) k =
      (if k = a then A else 0) + (if k = b then B else 0) := by
  let u := fun j : ℤ => (if j = a then A else 0) + (if j = b then B else 0)
  have he : (fun w : Circle => (w : ℂ)^a • A + (w : ℂ)^b • B) =
      fun w : Circle => ∑ j ∈ Finset.Icc (min a b) (max a b), (w : ℂ)^j • u j := by
    funext w
    simp [u, smul_add, smul_ite, Finset.sum_add_distrib]
  rw [he, F.extract]
  split
  · rfl
  · have h₁ : k ≠ a := by omega
    have h₂ : k ≠ b := by omega
    simp [h₁, h₂]

theorem crossing {b : ℕ} (i j : Fin b) (a : ℤ) (ha : a ≤ b) (x : ℂ) :
    (∑ k : Fin b, if negMode i - posMode k = -a ∧ posMode k - negMode j = a
      then x else 0) = if -a ≤ negMode i ∧ i = j then x else 0 := by
  unfold negMode posMode
  split
  · next h =>
    let r : Fin b := ⟨((i.val : ℤ) - b + a).toNat, by omega⟩
    rw [Finset.sum_eq_single r]
    · rw [if_pos (by dsimp [r]; omega)]
    · intro k _ hn
      rw [if_neg (by intro he; apply hn; apply Fin.ext; dsimp [r]; omega)]
    · simp
  · next h =>
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (by omega)]

variable [Fintype ι] [DecidableEq ι]

theorem twoModes (F : Fourier) (hm : 1 ≤ m) (A B C D : Sq ι)
    (hcb : C * B = 0) (hda : D * A = 0) (hu : C * A + D * B = 1)
    (i j : Win (2*m) ι) :
    oddE (2*m) (shift m (fun w : Circle => (w : ℂ) • B + A)) i j =
      if -(m : ℤ) ≤ negMode i.1 then (1 : Sq (Win (2*m) ι)) i j
      else if negMode i.1 = -(m : ℤ) - 1 ∧ i.1 = j.1 then (D * B) i.2 j.2 else 0 := by
  let a : ℤ := m
  let b := a + 1
  let g := fun w : Circle => (w : ℂ)^a • A + (w : ℂ)^b • B
  have hg : shift m (fun w : Circle => (w : ℂ) • B + A) = g := by
    funext w
    simp only [shift, g, b, a, ← Nat.cast_succ, zpow_natCast, pow_succ, smul_add, smul_smul]
    exact add_comm _ _
  have hi : inverse g = fun w : Circle => (w : ℂ)^(-a) • C + (w : ℂ)^(-b) • D := by
    funext w
    apply Matrix.inv_eq_left_inv
    have hn : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
    simp only [g, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      hcb, hda, smul_zero, add_zero, zero_add, ← zpow_add₀ hn, add_neg_cancel,
      zpow_zero, one_smul, hu]
  rw [hg, oddE, hi, Matrix.mul_apply, Fintype.sum_prod_type]
  change (∑ k : Fin (2*m), (coeff (fun w : Circle => (w : ℂ)^(-a) • C + (w : ℂ)^(-b) • D) (negMode i.1 - posMode k) *
    coeff g (posMode k - negMode j.1)) i.2 j.2) = _
  have hp (s t : ℤ) :
      (coeff (fun w : Circle => (w : ℂ)^(-a) • C + (w : ℂ)^(-b) • D) s * coeff g t) i.2 j.2 =
      (if s = -a ∧ t = a then (C*A) i.2 j.2 else 0) +
      (if s = -b ∧ t = b then (D*B) i.2 j.2 else 0) := by
    rw [pairCoeff F, show coeff g t = _ from pairCoeff F a b A B t]
    simp only [add_mul, mul_add, ite_mul, mul_ite, hcb, hda, zero_mul, mul_zero,
      ite_self, add_zero, zero_add, Matrix.add_apply, ite_and]
    split_ifs <;> rfl
  simp only [hp, Finset.sum_add_distrib]
  rw [crossing _ _ a (by dsimp [a]; omega), crossing _ _ b (by dsimp [b,a]; omega)]
  by_cases he : i.1 = j.1
  · by_cases ht : -(m : ℤ) ≤ negMode i.1
    · have ht' : -b ≤ negMode i.1 := by dsimp [b,a]; omega
      rw [if_pos ⟨ht,he⟩, if_pos ⟨ht',he⟩, if_pos ht, ← Matrix.add_apply, hu]
      simp [Matrix.one_apply, Prod.ext_iff, he]
    · have hb : -b ≤ negMode i.1 ↔ negMode i.1 = -(m : ℤ) - 1 := by dsimp [b,a]; omega
      simp [a, ht, ← he, hb]
  · have hn : i ≠ j := fun h => he (congrArg Prod.fst h)
    simp [he, hn]

end Lau.PfOddValues
end

section
noncomputable section
namespace Lau.PfOddValues
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m d : ℕ}

theorem maskIdem {α : Type} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    let E : Sq α := diagonal fun i => if p i then 1 else 0
    E * E = E := by
  dsimp only
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

theorem maskRank (R : Ranks) {r : ℕ} (hr : 1 ≤ r) (hb : r ≤ 2*m)
    (E : Sq (Win (2*m) ι))
    (he : ∀ i j, E i j = if -(r : ℤ) ≤ negMode i.1 then
      (1 : Sq (Win (2*m) ι)) i j else 0) : E.rank = r * Fintype.card ι := by
  let a : Fin (2*m) := ⟨2*m-r, by omega⟩
  let p := fun i : Win (2*m) ι => a ≤ i.1
  have eq : E = diagonal (fun i => if p i then 1 else 0) := by
    ext i j
    have ha : -(r : ℤ) ≤ negMode i.1 ↔ p i := by
      unfold negMode p
      change _ ↔ a.val ≤ i.1.val
      dsimp [a]
      omega
    simp only [he, Matrix.one_apply, diagonal_apply, ha]
    split_ifs <;> rfl
  have hs : (Finset.univ.filter fun i : Fin (2*m) => a ≤ i) = Finset.Ici a := by
    ext
    simp
  apply Nat.cast_injective (R := ℂ)
  rw [← R.trace E (eq.symm ▸ maskIdem p), eq, trace_diagonal, Fintype.sum_prod_type]
  simp [p, ← Finset.sum_filter, hs, show 2*m-a.val = r by dsimp [a]; omega]

theorem constEntry (F : Fourier) (hm : 1 ≤ m) {A : Sq ι} (ha : IsUnit A)
    (i j : Win (2*m) ι) :
    oddE (2*m) (shift m (fun _ => A)) i j =
      if -(m : ℤ) ≤ negMode i.1 then (1 : Sq (Win (2*m) ι)) i j else 0 := by
  have hi := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp ha)
  simpa using twoModes F hm A 0 A⁻¹ 0 (mul_zero _) (zero_mul _) (by simp [hi]) i j

theorem extraEntry (F : Fourier) (hm : 1 ≤ m) {P : Sq ι} (hp : P * P = P)
    (i j : Win (2*m) ι) :
    oddE (2*m) (shift m (fun w => (w : ℂ) • P + (1-P))) i j =
      if -(m : ℤ) ≤ negMode i.1 then (1 : Sq (Win (2*m) ι)) i j
      else if negMode i.1 = -(m : ℤ) - 1 ∧ i.1 = j.1 then P i.2 j.2 else 0 := by
  have hx : (1-P) * P = 0 := by simp [sub_mul, hp]
  simpa only [hp] using twoModes F hm (1-P) P (1-P) P hx (by simp [mul_sub, hp])
    (by rw [mul_sub, hx, mul_one, sub_zero, hp, sub_add_cancel]) i j

theorem lastRank (F : Fourier) (R : Ranks) (hm : 1 ≤ m) (z : Torus 0) :
    oddRank m zOne z = m + 1 := by
  have hz : slice zOne z = fun w : Circle => (w : ℂ) • (1 : Sq (Fin 1)) + (1 - 1) := by
    funext w
    ext i j
    have hw : append z w 0 = w := Fin.snoc_last _ _
    simp [slice, zOne, hw, Subsingleton.elim i j]
  unfold oddRank cutE
  rw [hz, ← show (m+1) * Fintype.card (Fin 1) = m+1 by simp]
  apply maskRank R (by omega) (by omega)
  intro i j
  rw [extraEntry F hm (mul_one _)]
  have hh : -((↑(m+1 : ℕ)) : ℤ) = -(m : ℤ) - 1 := by omega
  rw [hh]
  by_cases ht : -(m : ℤ) ≤ negMode i.1
  · rw [if_pos ht, if_pos (by omega)]
  by_cases he : negMode i.1 = -(m : ℤ) - 1
  · simp [he, Matrix.one_apply, Prod.ext_iff, Subsingleton.elim i.2 j.2]
  · rw [if_neg ht, if_neg (by tauto), if_neg (by omega)]

abbrev Rest (r : Fin (2*m)) (ι : Type) := {i : Win (2*m) ι // i.1 ≠ r}

def takeMode (r : Fin (2*m)) : ι ⊕ Rest r ι ≃ Win (2*m) ι where
  toFun := Sum.elim (fun i => (r,i)) Subtype.val
  invFun i := if hi : i.1 = r then .inl i.2 else .inr ⟨i,hi⟩
  left_inv := by
    rintro (i|i)
    · simp
    · simp [i.property]
  right_inv := by
    rintro ⟨i,j⟩
    by_cases hi : i = r <;> simp [hi]

theorem splitMode (F : Fourier) (hm : 1 ≤ m) (r : Fin (2*m))
    (hr : negMode r = -(m : ℤ) - 1) {P : Fam d ι} (z : Torus d)
    (hp : P z * P z = P z) :
    (cutE m (roll P) z).submatrix (takeMode r) (takeMode r) =
    diagSum (P z) (diagonal fun i : Rest r ι => if -(m : ℤ) ≤ negMode i.val.1 then 1 else 0) := by
  have hs : slice (roll P) z = fun w : Circle => (w : ℂ) • P z + (1-P z) := by
    funext w
    simp [slice, roll, append]
  have hn (i : Rest r ι) : negMode i.val.1 ≠ -(m : ℤ) - 1 := by
    intro he
    apply i.property
    apply Fin.ext
    unfold negMode at he hr
    omega
  have hl : ¬ -(m : ℤ) ≤ negMode r := by omega
  unfold cutE
  rw [hs]
  ext i j
  rw [submatrix_apply, extraEntry F hm hp]
  rcases i with i|i <;> rcases j with j|j
  · exact (if_neg hl).trans (if_pos ⟨hr,rfl⟩)
  · exact (if_neg hl).trans (if_neg (fun h => j.property h.2.symm))
  · change (if _ then (1 : Sq (Win (2*m) ι)) i.val (r,j) else
        if negMode i.val.1 = _ ∧ i.val.1 = r then _ else _) = (0 : ℂ)
    have hij : i.val ≠ (r,j) := fun e => i.property (congrArg Prod.fst e)
    simp [hn i, hij]
  · simp only [takeMode, Equiv.coe_fn_mk, Sum.elim_inr, diagSum, fromBlocks_apply₂₂,
      hn i, false_and, if_false, Matrix.one_apply, diagonal_apply, Subtype.val_inj]
    split_ifs <;> rfl

omit [Fintype ι] in
theorem hSum {κ : Type} [DecidableEq κ] (A : Sq ι) (B : Sq κ) :
    h (diagSum A B) = diagSum (h A) (h B) := by
  ext i j
  cases i <;> cases j <;> simp [h, diagSum, Matrix.one_apply]

omit [Fintype ι] in
theorem hPerm {κ : Type} [DecidableEq κ] (e : κ ≃ ι) (A : Sq ι) :
    (h A).submatrix e e = h (A.submatrix e e) := by
  ext i j
  simp [h, Matrix.one_apply]

theorem project (F : Fourier) (T : Paths) (S : Signs) (hm : 1 ≤ m)
    {P : Fam d ι} (hc : Continuous P) (hp : ∀ z, (P z).IsHermitian ∧ P z * P z = P z) :
    Stable .even (oddCut m (roll P)) (fun z => (2 : ℂ) • P z - 1) := by
  let r : Fin (2*m) := ⟨m-1, by omega⟩
  have hr : negMode r = -(m : ℤ) - 1 := by unfold negMode; dsimp [r]; omega
  let p := fun i : Rest r ι => -(m : ℤ) ≤ negMode i.val.1
  let E : Sq (Rest r ι) := diagonal fun i => if p i then 1 else 0
  have hg : Good .even (h E) :=
    (S.valid (E := fun _ : Unit => E) continuous_const (fun _ => maskIdem p)).2 ()
  have hv := S.valid hc (fun z => (hp z).2)
  have hd := T.discard hv hg
  let e : ι ⊕ Rest r ι ≃ Win (2*m) ι := takeMode r
  have he : renameF e (plusF (fun z => h (P z)) (fun _ => h E)) = oddCut m (roll P) := by
    funext z
    change (diagSum (h (P z)) (h E)).submatrix e.symm e.symm = h (cutE m (roll P) z)
    have hx : (cutE m (roll P) z).submatrix e e = diagSum (P z) E :=
      splitMode F hm r hr z (hp z).2
    rw [← hSum, ← hx, ← hPerm]
    ext i j
    simp
  have ht := T.perm e (T.endpoints hd).1
  rw [he] at ht
  have hh : (fun z => (2 : ℂ) • P z - 1) = fun z => h (P z) := by
    funext z
    rw [h, (hp z).1.eq, two_smul ℂ]
  rw [hh]
  exact T.trans (T.symm ht) hd

theorem main : Fourier → Paths → OddCore → Ranks → Signs → OddValues := by
  intro F T _ R S
  constructor
  · intro ι _ _ m A hm ha
    exact ⟨constEntry F hm ha, maskRank R hm (by omega) _ (constEntry F hm ha)⟩
  · intro ι _ _ m P hm _ hp
    exact extraEntry F hm hp
  · intro d ι _ _ m P hm hc hp
    exact project F T S hm hc hp
  · intro m hm
    exact lastRank F R hm

end Lau.PfOddValues
end

section
noncomputable section
namespace Lau.PfCutPaths
open Matrix

variable {ι κ X : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace X] {d m b : ℕ} {k : Kind}

theorem pull {Y : Type} [TopologicalSpace Y] {f : X → Sq ι} (hf : Valid k f)
    {q : Y → X} (hq : Continuous q) : Valid k (fun y => f (q y)) :=
  ⟨hf.1.comp hq, fun y => hf.2 (q y)⟩

theorem appendCont : Continuous (fun x : Torus d × Circle => append x.1 x.2) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [append, Fin.snoc_last] using
      (continuous_snd : Continuous (fun x : Torus d × Circle => x.2))
  | cast i => simpa only [append, Fin.snoc_castSucc, Function.comp_def] using
      ((continuous_apply i).comp (continuous_fst : Continuous (fun x : Torus d × Circle => x.1)))

theorem atCircle {f : X → Circle → Sq ι} (hf : Valid k (Function.uncurry f)) (x : X) :
    Valid k (f x) :=
  pull hf (continuous_const.prodMk continuous_id)

theorem shiftGood (m : ℕ) {f : X → Circle → Sq ι}
    (hf : Valid .odd (Function.uncurry f)) :
    Valid .odd (Function.uncurry fun x => shift m (f x)) := by
  constructor
  · exact (continuous_snd.subtype_val.pow m).smul hf.1
  · intro x
    refine ⟨?_, by intro h; cases h⟩
    change IsUnit ((x.2 : ℂ)^m • Function.uncurry f x)
    rw [Algebra.smul_def]
    exact (((isUnit_iff_ne_zero.mpr x.2.coe_ne_zero).pow m).map _).mul (hf.2 x).1

theorem sliceGood {f : Fam (d+1) ι} (hf : Valid k f) (z : Torus d) :
    Valid k (slice f z) :=
  atCircle (f := slice f) (pull hf appendCont) z

theorem shiftSliceGood (m : ℕ) {f : Fam (d+1) ι} (hf : Valid .odd f) (z : Torus d) :
    Valid .odd (shift m (slice f z)) :=
  atCircle (f := fun x => shift m (slice f x)) (shiftGood m (f := slice f) (pull hf appendCont)) z

def circles (p : unitInterval × Torus (d+1) → Sq ι) (x : unitInterval × Torus d) :=
  slice (fun z => p (x.1,z)) x.2

theorem pathGood {p : unitInterval × Torus (d+1) → Sq ι} (hp : Valid k p) :
    Valid k (Function.uncurry (circles p)) := by
  have hc : Continuous (fun x : (unitInterval × Torus d) × Circle =>
      (x.1.1, append x.1.2 x.2)) :=
    continuous_fst.fst.prodMk (appendCont.comp (continuous_fst.snd.prodMk continuous_snd))
  exact pull hp hc

theorem oddPath (T : Paths) (R : Ranks) (S : Signs) (B : Bands) (O : OddCore)
    (hm : 1 ≤ m) {f g : Fam (d+1) ι} {p : unitInterval × Torus (d+1) → Sq ι}
    (hp : Connects .odd f g p) (hb : ∀ t, Banded m (fun z => p (t,z))) :
    Stable .even (oddCut m f) (oddCut m g) ∧ ∀ z, oddRank m f z = oddRank m g z := by
  let q := fun x => shift m (circles p x)
  let E := fun x => oddE (2*m) (q x)
  have hv : Valid .odd (Function.uncurry q) := shiftGood m (f := circles p) (pathGood hp.1)
  have hc : Continuous E := O.cont (2*m) q hv
  have hi : ∀ x, E x * E x = E x := fun x =>
    (O.polynomial (b := 2*m) (by omega) (B.shifted (hb x.1 x.2)) (atCircle hv x)).2.1
  have hl (z : Torus d) : E (0,z) = cutE m f z := by
    change cutE m (fun y => p (0,y)) z = _
    rw [funext hp.2.1]
  have hr (z : Torus d) : E (1,z) = cutE m g z := by
    change cutE m (fun y => p (1,y)) z = _
    rw [funext hp.2.2]
  constructor
  · exact T.ofPath (p := fun x => h (E x))
      ⟨S.valid hc hi, fun z => congrArg h (hl z), fun z => congrArg h (hr z)⟩
  · intro z
    unfold oddRank
    rw [← hl, ← hr]
    exact R.path (fun t => E (t,z)) (hc.comp (continuous_id.prodMk continuous_const))
      (fun t => hi (t,z))

theorem evenPath (T : Paths) (C : EvenCore)
    (hb : 1 ≤ b) {f g : Fam (d+1) ι} {p : unitInterval × Torus (d+1) → Sq ι}
    (hp : Connects .even f g p) (hw : ∀ t, Banded b (fun z => p (t,z))) :
    Stable .odd (evenCut b f) (evenCut b g) := by
  have hv := pathGood hp.1
  apply T.ofPath (p := fun x => evenC b (circles p x))
  refine ⟨⟨(C.cont b (circles p) hv).2, ?_⟩, ?_, ?_⟩
  · intro x
    have h := C.identities hb (hw x.1 x.2) (atCircle hv x)
    exact ⟨h.2.2.2.2.2.2, by intro e; cases e⟩
  · intro z
    change evenCut b (fun y => p (0,y)) z = _
    rw [funext hp.2.1]
  · intro z
    change evenCut b (fun y => p (1,y)) z = _
    rw [funext hp.2.2]

theorem undo (T : Paths) {μ : Type} [Fintype μ] [DecidableEq μ]
    (e : κ ≃ ι) {f : X → Sq μ} {g : X → Sq κ} (hs : Stable k f (renameF e g)) :
    Stable k f g := by
  have ht := T.trans hs (T.perm e.symm (T.endpoints hs).2)
  have he : renameF e.symm (renameF e g) = g := by
    funext x
    ext i j
    simp [renameF]
  rwa [he] at ht

theorem removeBlock (T : Paths) {μ : Type} [Fintype μ] [DecidableEq μ]
    (e : μ ≃ ι ⊕ κ) {f : Torus d → Sq μ} {g : Torus d → Sq ι} {A : Sq κ}
    (hf : Valid k f) (he : renameF e f = plusF g (fun _ => A)) (ha : Good k A) :
    Stable k f g := by
  have hs := T.perm e hf
  rw [he] at hs
  exact T.trans hs (T.discard (T.parts (T.endpoints hs).2).1 ha)

omit [Fintype ι] [Fintype κ] in
theorem hReindex (e : κ ≃ ι) (A : Sq ι) :
    (h A).submatrix e e = h (A.submatrix e e) := by
  ext i j
  simp [h, Matrix.one_apply]

omit [Fintype ι] [Fintype κ] in
theorem hBlock (A : Sq ι) (B : Sq κ) :
    h (diagSum A B) = diagSum (h A) (h B) := by
  ext i j
  cases i <;> cases j <;> simp [h, diagSum, Matrix.one_apply]

theorem cutSum (O : OddCore) (m : ℕ) {f : Fam (d+1) ι} {g : Fam (d+1) κ}
    (hf : Valid .odd f) (hg : Valid .odd g) (z : Torus d) :
    let e := Equiv.prodSumDistrib (Fin (2*m)) ι κ
    (cutE m (plusF f g) z).submatrix e.symm e.symm = diagSum (cutE m f z) (cutE m g z) := by
  have he : shift m (slice (plusF f g) z) =
      plusF (shift m (slice f z)) (shift m (slice g z)) := by
    funext w
    ext i j
    cases i <;> cases j <;> simp [slice, shift, plusF, diagSum]
  dsimp only [cutE]
  rw [he]
  exact O.sum _ (shiftSliceGood m hf z) (shiftSliceGood m hg z)

theorem cutPerm (O : OddCore) (m : ℕ) (e : ι ≃ κ) {f : Fam (d+1) ι}
    (hf : Valid .odd f) (z : Torus d) :
    let l := Equiv.prodCongr (Equiv.refl (Fin (2*m))) e
    cutE m (renameF e f) z = (cutE m f z).submatrix l.symm l.symm := by
  have he : shift m (slice (renameF e f) z) = renameF e (shift m (slice f z)) := by
    funext w
    ext i j
    rfl
  dsimp only [cutE]
  rw [he]
  exact O.perm (2*m) e (shiftSliceGood m hf z)

theorem evenPerm (C : EvenCore) (b : ℕ) (e : ι ≃ κ) {f : Fam (d+1) ι}
    (hf : Valid .even f) :
    evenCut b (renameF e f) =
      renameF (Equiv.prodCongr (Equiv.refl (Fin b)) e) (evenCut b f) := by
  funext z
  have he : slice (renameF e f) z = renameF e (slice f z) := rfl
  unfold evenCut
  rw [he]
  exact C.perm b e (sliceGood hf z)

end Lau.PfCutPaths
end

section
noncomputable section
namespace Lau.PfCutPaths
open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d m b : ℕ}

theorem oddBlock (T : Paths) (R : Ranks) (O : OddCore) (V : OddValues) (hm : 1 ≤ m)
    {f : Fam (d+1) ι} {A : Sq κ}
    (hv : Valid .odd (plusF f (fun _ => A)))
    (hc : Valid .even (oddCut m (plusF f (fun _ => A)))) :
    Stable .even (oddCut m (plusF f (fun _ => A))) (oddCut m f) ∧
      ∀ z, oddRank m (plusF f (fun _ => A)) z = oddRank m f z + m * Fintype.card κ := by
  obtain ⟨hf,ha⟩ := T.parts hv
  let e := Equiv.prodSumDistrib (Fin (2*m)) ι κ
  let D := oddE (2*m) (shift m (fun _ => A))
  have hs (z : Torus d) :
      (cutE m (plusF f (fun _ => A)) z).submatrix e.symm e.symm =
        diagSum (cutE m f z) D := cutSum O m hf ha z
  constructor
  · have he : renameF e (oddCut m (plusF f (fun _ => A))) =
        plusF (oddCut m f) (fun _ => h D) := by
      funext z
      change (h (cutE m (plusF f (fun _ => A)) z)).submatrix e.symm e.symm =
        diagSum (h (cutE m f z)) (h D)
      rw [hReindex, hs, hBlock]
    have ht := T.perm e hc
    rw [he] at ht
    have hg := T.parts (T.endpoints ht).2
    exact T.trans ht (T.discard hg.1 (hg.2.2 1))
  · intro z
    have hr : D.rank = m * Fintype.card κ := (V.constant hm (ha.2 1).1).2
    have ht := congrArg Matrix.rank (hs z)
    rw [Matrix.rank_submatrix, R.sum, hr] at ht
    exact ht

theorem evenBlock (T : Paths) (C : EvenCore) (b : ℕ) {f : Fam (d+1) ι} {A : Sq κ}
    (hv : Valid .even (plusF f (fun _ => A)))
    (hc : Valid .odd (evenCut b (plusF f (fun _ => A)))) :
    Stable .odd (evenCut b (plusF f (fun _ => A))) (evenCut b f) := by
  obtain ⟨hf,ha⟩ := T.parts hv
  let e := Equiv.prodSumDistrib (Fin b) ι κ
  let D := evenC b (fun _ => A)
  have he : renameF e (evenCut b (plusF f (fun _ => A))) =
      plusF (evenCut b f) (fun _ => D) := by
    funext z
    have hx : slice (plusF f (fun _ => A)) z = plusF (slice f z) (fun _ => A) := rfl
    unfold renameF evenCut
    rw [hx]
    exact C.sum b (sliceGood hf z) (sliceGood ha z)
  exact removeBlock T e hc he ⟨(C.constant b (ha.2 1)).1, by intro h; cases h⟩

theorem oddRename (O : OddCore) (m : ℕ) (e : ι ≃ κ) {f : Fam (d+1) ι}
    (hf : Valid .odd f) :
    oddCut m (renameF e f) =
      renameF (Equiv.prodCongr (Equiv.refl (Fin (2*m))) e) (oddCut m f) ∧
    ∀ z, oddRank m (renameF e f) z = oddRank m f z := by
  constructor
  · funext z
    let l := Equiv.prodCongr (Equiv.refl (Fin (2*m))) e
    change h (cutE m (renameF e f) z) = (h (cutE m f z)).submatrix l.symm l.symm
    rw [hReindex]
    exact congrArg h (cutPerm O m e hf z)
  · intro z
    unfold oddRank
    rw [cutPerm O m e hf z, Matrix.rank_submatrix]

theorem oddTransport (T : Paths) (R : Ranks) (S : Signs) (B : Bands) (O : OddCore)
    (V : OddValues) {f : Fam (d+1) ι} {g : Fam (d+1) κ}
    (hm : 1 ≤ m) (hs : StableAt .odd m f g) :
    Stable .even (oddCut m f) (oddCut m g) ∧
    ∃ k l : ℕ, Fintype.card ι + k = Fintype.card κ + l ∧
      ∀ z, oddRank m f z + m*k = oddRank m g z + m*l := by
  obtain ⟨n,l,A,D,e,p,_,_,hp,hb⟩ := hs
  obtain ⟨hf,hg⟩ := T.endpoints (undo T e (T.ofPath hp))
  obtain ⟨hc,hr⟩ := oddPath T R S B O hm hp hb
  obtain ⟨he,her⟩ := oddRename O m e hg
  rw [he] at hc
  have hu := undo T _ hc
  obtain ⟨h₁,r₁⟩ := oddBlock T R O V hm hf (T.endpoints hu).1
  obtain ⟨h₂,r₂⟩ := oddBlock T R O V hm hg (T.endpoints hu).2
  refine ⟨T.trans (T.symm h₁) (T.trans hu h₂), n, l, ?_, ?_⟩
  · simpa only [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr e).symm
  · intro z
    simpa only [Fintype.card_fin] using
      ((r₁ z).symm.trans ((hr z).trans ((her z).trans (r₂ z))))

theorem evenTransport (T : Paths) (C : EvenCore) {f : Fam (d+1) ι} {g : Fam (d+1) κ}
    (hb : 1 ≤ b) (hs : StableAt .even b f g) :
    Stable .odd (evenCut b f) (evenCut b g) := by
  obtain ⟨n,l,A,D,e,p,_,_,hp,hw⟩ := hs
  obtain ⟨hf,hg⟩ := T.endpoints (undo T e (T.ofPath hp))
  have hc := evenPath T C hb hp hw
  rw [evenPerm C b e hg] at hc
  have hu := undo T _ hc
  have h₁ := evenBlock T C b hf (T.endpoints hu).1
  have h₂ := evenBlock T C b hg (T.endpoints hu).2
  exact T.trans (T.symm h₁) (T.trans hu h₂)

theorem main : Paths → Ranks → Signs → Bands → OddCore → EvenCore → OddValues → CutPaths := by
  intro T R S B O C V
  constructor
  · intro d ι κ _ _ _ _ m f g hm hs
    exact (oddTransport T R S B O V hm hs).1
  · intro d ι κ _ _ _ _ b f g hb hs
    exact evenTransport T C hb hs
  · intro d ι κ _ _ _ _ m f g hm hs
    exact (oddTransport T R S B O V hm hs).2

end Lau.PfCutPaths
end

section
noncomputable section
namespace Lau.PfRepresentative
open Matrix

variable {α β δ ν : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype δ] [DecidableEq δ] [Fintype ν] [DecidableEq ν]

/-- R and I project to and include the right window. -/
structure WindowData (E T J : Sq α) (Q : Sq β) (R : Matrix β α ℂ) (I : Matrix α β ℂ) : Prop where
  unit : IsUnit T
  idem : Q * Q = Q
  retract : ∀ y, R *ᵥ (I *ᵥ y) = y
  into : ∀ x, E *ᵥ x = x → Q *ᵥ (R *ᵥ (T *ᵥ x)) = R *ᵥ (T *ᵥ x)
  lift : ∀ y, ∃ x, E *ᵥ x = x ∧ T *ᵥ x = I *ᵥ (Q *ᵥ y)
  pos : ∀ x, x ≠ 0 → E *ᵥ x = x → R *ᵥ (T *ᵥ x) = 0 → 0 < form J x
  neg : ∀ x, x ≠ 0 → E *ᵥ x = x → ∀ y, T *ᵥ x = I *ᵥ y → form J x < 0

def forward (T : Sq α) (R : Matrix β α ℂ) (Z : Matrix (α ⊕ δ) ν ℂ) :=
  R * T * fromCols 1 (0 : Matrix α δ ℂ) * Z

def backward (T : Sq α) (Q : Sq β) (I : Matrix α β ℂ) (L : Matrix ν (α ⊕ δ) ℂ) :=
  L * fromRows (1 : Sq α) (0 : Matrix δ α ℂ) * T⁻¹ * I * Q

variable {E T J : Sq α} {Q : Sq β} {R : Matrix β α ℂ} {I : Matrix α β ℂ}
  {Z : Matrix (α ⊕ δ) ν ℂ} {L : Matrix ν (α ⊕ δ) ℂ}

omit [Fintype β] [DecidableEq β] [DecidableEq δ] [DecidableEq ν] in
theorem forward_vec (x : ν → ℂ) :
    forward T R Z *ᵥ x = R *ᵥ (T *ᵥ ((Z *ᵥ x) ∘ Sum.inl)) := by
  simp only [forward, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, zero_mulVec, add_zero]

omit [DecidableEq α] in
theorem fixed_vec (hz : Z * L = diagSum E 1) (hl : L * Z = 1) (x : ν → ℂ) :
    E *ᵥ ((Z *ᵥ x) ∘ Sum.inl) = (Z *ᵥ x) ∘ Sum.inl := by
  have he : diagSum E (1 : Sq δ) *ᵥ (Z *ᵥ x) = Z *ᵥ x := by
    rw [← hz, mulVec_mulVec, Matrix.mul_assoc, hl, Matrix.mul_one]
  simp only [diagSum, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, one_mulVec] at he
  exact funext fun i => congrFun he (.inl i)

omit [DecidableEq β] [DecidableEq ν] in
theorem lift_vec (w : WindowData E T J Q R I) (hz : Z * L = diagSum E 1) (y : β → ℂ) :
    ∃ u, E *ᵥ u = u ∧ T *ᵥ u = I *ᵥ (Q *ᵥ y) ∧
      Z *ᵥ (backward T Q I L *ᵥ y) = Sum.elim u 0 := by
  obtain ⟨u, he, ht⟩ := w.lift y
  refine ⟨u, he, ht, ?_⟩
  simp only [backward, ← mulVec_mulVec, ← ht]
  rw [mulVec_mulVec u, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp w.unit),
    one_mulVec, mulVec_mulVec, hz]
  simp [diagSum, fromBlocks_mulVec, he, Function.comp_def]
  rfl

theorem pair_eq (w : WindowData E T J Q R I) (hz : Z * L = diagSum E 1)
    (hl : L * Z = 1) :
    forward T R Z * backward T Q I L = Q ∧ Q * forward T R Z = forward T R Z := by
  constructor
  · apply Matrix.mulVec_injective
    funext y
    obtain ⟨u, _, ht, hu⟩ := lift_vec w hz y
    rw [← mulVec_mulVec, forward_vec, hu]
    change R *ᵥ (T *ᵥ u) = _
    rw [ht, w.retract]
  · apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec, forward_vec]
    exact w.into _ (fixed_vec hz hl x)

omit [DecidableEq α] [DecidableEq ν] in
theorem pull_form (Z : Matrix (α ⊕ δ) ν ℂ) (J : Sq α) (x : ν → ℂ) :
    form (-(Zᴴ * diagSum J 1 * Z)) x =
      -(form J ((Z *ᵥ x) ∘ Sum.inl) + energy ((Z *ᵥ x) ∘ Sum.inr)) := by
  have hZ : form (diagSum J 1) (Z *ᵥ x) = form (Zᴴ * diagSum J 1 * Z) x := by
    unfold form
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [show form (-(Zᴴ * diagSum J 1 * Z)) x = -form (Zᴴ * diagSum J 1 * Z) x by
    simp [form, neg_mulVec], ← hZ]
  generalize Z *ᵥ x = v
  simp [form, diagSum, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
    energy, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self]

omit [DecidableEq α] [DecidableEq δ] in
theorem nonzero_vec (hl : L * Z = 1) {x : ν → ℂ} (hx : x ≠ 0) : Z *ᵥ x ≠ 0 := by
  intro h
  apply hx
  rw [← one_mulVec x, ← hl, ← mulVec_mulVec, h, mulVec_zero]

theorem image_pos (w : WindowData E T J Q R I) (hz : Z * L = diagSum E 1)
    (hl : L * Z = 1) (x : ν → ℂ) (hx : x ≠ 0)
    (he : (backward T Q I L * forward T R Z) *ᵥ x = x) :
    0 < form (-(Zᴴ * diagSum J 1 * Z)) x := by
  obtain ⟨u, hu, ht, hz'⟩ := lift_vec w hz (forward T R Z *ᵥ x)
  rw [mulVec_mulVec x, he] at hz'
  have hn : u ≠ 0 := by
    intro h
    apply nonzero_vec hl hx
    rw [hz', h]
    funext i
    cases i <;> rfl
  rw [pull_form, hz']
  change 0 < -(form J u + energy (0 : δ → ℂ))
  simpa [energy] using neg_pos.mpr (w.neg u hn hu _ ht)

theorem kernel_neg (w : WindowData E T J Q R I) (hz : Z * L = diagSum E 1)
    (hl : L * Z = 1) (x : ν → ℂ) (hx : x ≠ 0)
    (he : (backward T Q I L * forward T R Z) *ᵥ x = 0) :
    form (-(Zᴴ * diagSum J 1 * Z)) x < 0 := by
  obtain ⟨hfd, hqf⟩ := pair_eq w hz hl
  have hf : forward T R Z *ᵥ x = 0 := by
    have h := congrArg (forward T R Z).mulVec he
    rwa [mulVec_zero, mulVec_mulVec, ← Matrix.mul_assoc, hfd, hqf] at h
  rw [forward_vec] at hf
  rw [pull_form, neg_lt_zero]
  by_cases h : (Z *ᵥ x) ∘ Sum.inl = 0
  · have hn : (Z *ᵥ x) ∘ Sum.inr ≠ 0 := by
      intro hh
      apply nonzero_vec hl hx
      funext i
      cases i with
      | inl i => exact congrFun h i
      | inr i => exact congrFun hh i
    have h0 : form J (0 : α → ℂ) = 0 := by simp [form]
    rw [h, h0, zero_add]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  · exact add_pos_of_pos_of_nonneg (w.pos _ h (fixed_vec hz hl x) hf)
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem compare {X : Type} [TopologicalSpace X] (p : Paths) (s : Signs)
    {E T : X → Sq α} {Q : X → Sq β} {J : Sq α}
    {Z : X → Matrix (α ⊕ δ) ν ℂ} {L : X → Matrix ν (α ⊕ δ) ℂ}
    {H : X → Sq ν} (ct : Continuous T) (cq : Continuous Q) (cz : Continuous Z)
    (cl : Continuous L) (ch : Continuous H) (hh : ∀ x, (H x).IsHermitian)
    (w : ∀ x, WindowData (E x) (T x) J (Q x) R I)
    (hz : ∀ x, Z x * L x = diagSum (E x) 1) (hl : ∀ x, L x * Z x = 1)
    (he : ∀ x, H x = -((Z x)ᴴ * diagSum J 1 * Z x)) :
    Stable .even H (fun x => h (Q x)) := by
  let F := fun x => forward (T x) R (Z x)
  let D := fun x => backward (T x) (Q x) I (L x)
  have ci : Continuous (fun x => (T x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine (continuousAt_matrix_inv (T x) ?_).comp ct.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp (w x).unit).ne_zero
  have cf : Continuous F :=
    ((continuous_const.matrix_mul ct).matrix_mul continuous_const).matrix_mul cz
  have cd : Continuous D :=
    (((cl.matrix_mul continuous_const).matrix_mul ci).matrix_mul continuous_const).matrix_mul cq
  have hf (x) : F x * D x = Q x ∧ Q x * F x = F x := pair_eq (w x) (hz x) (hl x)
  have hi (x) : D x * F x * (D x * F x) = D x * F x := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F x), (hf x).1, (hf x).2]
  have hs := s.signs (cd.matrix_mul cf) hi ch hh
    (fun x y hy hfix => by rw [he]; exact image_pos (w x) (hz x) (hl x) y hy hfix)
    (fun x y hy hker => by rw [he]; exact kernel_neg (w x) (hz x) (hl x) y hy hker)
  exact p.trans hs.2.1 (s.swap D F cd cf hi (fun x => (w x).idem)
    (fun _ => rfl) (fun x => (hf x).1))

end Lau.PfRepresentative
end
end

section
noncomputable section
namespace Lau.PfRepresentative
open OMA.S_mo_514693 Matrix

variable {d : ℕ} {α β : Type}

theorem eval_zero (a : Dictionary) (z : Torus d) :
    ev (0 : Matrix α β (Laurent d)) z = 0 := by
  obtain ⟨φ, he⟩ := a.hom z
  ext i j
  exact (he 0).symm.trans (map_zero φ)

theorem eval_one (a : Dictionary) [DecidableEq α] (z : Torus d) :
    ev (1 : Matrix α α (Laurent d)) z = 1 := by
  obtain ⟨φ, he⟩ := a.hom z
  exact Matrix.map_one _ ((he 0).symm.trans (map_zero φ)) ((he 1).symm.trans (map_one φ))

theorem eval_neg (a : Dictionary) (A : Matrix α β (Laurent d)) (z : Torus d) :
    ev (-A) z = -ev A z := by
  obtain ⟨φ, he⟩ := a.hom z
  ext i j
  change evalLaurent (point z) (-(A i j)) = -evalLaurent (point z) (A i j)
  rw [← he, ← he, map_neg]

theorem eval_diag (a : Dictionary) (A : Matrix α α (Laurent d))
    (B : Matrix β β (Laurent d)) (z : Torus d) :
    ev (diagSum A B) z = diagSum (ev A z) (ev B z) := by
  rw [diagSum, a.blocks, eval_zero a, eval_zero a]
  rfl

theorem eval_sig (a : Dictionary) [DecidableEq α] [DecidableEq β] (z : Torus d) :
    ev (signature α β) z = signature α β := by
  rw [signature, eval_diag a, eval_neg a, eval_one a, eval_one a]
  rfl

theorem gram_herm {ν : Type} [Fintype α] (Z : Matrix α ν ℂ) {J : Sq α} (hj : Jᴴ = J) :
    (-(Zᴴ * J * Z)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, hj,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem gram_inverse {ν : Type} [Fintype α] [DecidableEq α] [Fintype ν] [DecidableEq ν]
    {Z : Matrix α ν ℂ} {L : Matrix ν α ℂ} {J E : Sq α}
    (hj : J * J = 1) (he : Eᴴ * J = J * E) (hz : Z * L = E) (hl : L * Z = 1) :
    -(Zᴴ * J * Z) * (-(L * J * Lᴴ)) = 1 := by
  have hle : L * E = L := by rw [← hz, ← Matrix.mul_assoc, hl, Matrix.one_mul]
  have hh : Eᴴ * Lᴴ = Lᴴ := by rw [← conjTranspose_mul, hle]
  rw [neg_mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Z L,
    hz, Matrix.mul_assoc Zᴴ J E, ← he, Matrix.mul_assoc _ (Eᴴ * J) J,
    Matrix.mul_assoc Eᴴ J J, hj, Matrix.mul_one, Matrix.mul_assoc, hh,
    ← conjTranspose_mul, hl, conjTranspose_one]

theorem extend_J {δ : Type} [Fintype δ] [DecidableEq δ] [Fintype α] [DecidableEq α]
    {J E : Sq α} (hj : Jᴴ = J) (hs : J * J = 1) (he : Eᴴ * J = J * E) :
    let K := diagSum J (1 : Sq δ)
    let G := diagSum E (1 : Sq δ)
    Kᴴ = K ∧ K * K = 1 ∧ Gᴴ * K = K * G := by
  simp [diagSum, fromBlocks_conjTranspose, fromBlocks_multiply, hj, hs, he, fromBlocks_one]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Split the cut over the Laurent ring. All identities involving the
adjoint can then be checked after evaluation, by faithfulness. -/
theorem realize (a : Dictionary) (ex : Extraction) (p : Paths) (s : Signs) (f : FreeImage)
    {E T : Fam d α} {Q : Fam d β} {R : Matrix β α ℂ} {I : Matrix α β ℂ}
    {J : Sq α} (J₀ : Matrix α α (Laurent d)) (je : ∀ z, ev J₀ z = J)
    (hj : Jᴴ = J) (hs : J * J = 1)
    (el : IsLaurent E) (ei : ∀ z, E z * E z = E z)
    (ej : ∀ z, (E z)ᴴ * J = J * E z)
    (ct : Continuous T) (cq : Continuous Q) (w : ∀ z, WindowData (E z) (T z) J (Q z) R I) :
    ∃ (n : ℕ) (H : Matrix (Fin n) (Fin n) (Laurent d)),
      IsUnit H ∧ adj H = H ∧ Stable .even (ev H) (fun z => h (Q z)) ∧
      ∃ (k : ℕ) (Z : Matrix (α ⊕ Fin k) (Fin n) (Laurent d))
        (L : Matrix (Fin n) (α ⊕ Fin k) (Laurent d)),
        let K := diagSum J₀ (1 : Matrix (Fin k) (Fin k) (Laurent d))
        L * Z = 1 ∧ (∀ z, ev (Z * L) z = diagSum (E z) (1 : Sq (Fin k))) ∧
        H = -(adj Z * K * Z) ∧ H * (-(L * K * adj L)) = 1 := by
  obtain ⟨A, ha⟩ := el
  have hi : A * A = A := by
    apply ex.faithful
    funext z
    rw [a.mul, ha, ei]
  obtain ⟨k, n, Z, L, hz, hl⟩ := f.split A hi
  let K := diagSum J₀ (1 : Matrix (Fin k) (Fin k) (Laurent d))
  let H := -(adj Z * K * Z)
  have hk (z) : ev K z = diagSum J (1 : Sq (Fin k)) := by
    unfold K
    rw [eval_diag a, je, eval_one a]
  have hze (z) : ev (Z * L) z = diagSum (E z) (1 : Sq (Fin k)) := by
    rw [hz, ← diagSum, eval_diag a, ha, eval_one a]
  have hzl (z) : ev Z z * ev L z = diagSum (E z) (1 : Sq (Fin k)) :=
    (a.mul Z L z).symm.trans (hze z)
  have hlz (z) : ev L z * ev Z z = 1 := by rw [← a.mul, hl, eval_one a]
  have hH (z) : ev H z = -((ev Z z)ᴴ * diagSum J 1 * ev Z z) := by
    unfold H
    rw [eval_neg a, a.mul, a.mul, a.adjoint, hk]
  have hherm (z) : (ev H z).IsHermitian := by
    rw [hH]
    exact gram_herm _ (extend_J (δ := Fin k) hj hs (ej z)).1
  have hinv : H * (-(L * K * adj L)) = 1 := by
    apply ex.faithful
    funext z
    rw [a.mul, hH, eval_neg a, a.mul, a.mul, hk, a.adjoint, eval_one a]
    obtain ⟨_, hsq, hcomm⟩ := extend_J (δ := Fin k) hj hs (ej z)
    exact gram_inverse hsq hcomm (hzl z) (hlz z)
  refine ⟨n, H, (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hinv),
    ?_, compare p s ct cq (a.cont Z) (a.cont L) (a.cont H) hherm w hzl hlz hH,
    k, Z, L, hl, hze, rfl, hinv⟩
  apply ex.faithful
  funext z
  rw [a.adjoint]
  exact hherm z

end Lau.PfRepresentative
end
end

section
noncomputable section
namespace Lau.PfRepresentative
open OMA.S_mo_514693 Matrix

variable {d b : ℕ} {ι κ : Type}

def leftPart (y : Win b (ι ⊕ κ) → ℂ) (i : Win b ι) := y (i.1, Sum.inl i.2)
def rightPart (y : Win b (ι ⊕ κ) → ℂ) (i : Win b κ) := y (i.1, Sum.inr i.2)

def project (b : ℕ) (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    Matrix (Win b κ) (Win b (ι ⊕ κ)) ℂ :=
  (1 : Sq (Win b (ι ⊕ κ))).submatrix (fun i => (i.1, Sum.inr i.2)) id

def inject (b : ℕ) (ι κ : Type) [DecidableEq κ] :
    Matrix (Win b (ι ⊕ κ)) (Win b κ) ℂ :=
  (fromRows (0 : Matrix (Win b ι) (Win b κ) ℂ) (1 : Sq (Win b κ))).submatrix
    (Equiv.prodSumDistrib _ _ _) id

theorem project_vec [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (y : Win b (ι ⊕ κ) → ℂ) : project b ι κ *ᵥ y = rightPart y := by
  exact congrArg rightPart (one_mulVec y)

theorem inject_vec [Fintype κ] [DecidableEq κ] (y : Win b κ → ℂ) :
    leftPart (inject b ι κ *ᵥ y) = 0 ∧ rightPart (inject b ι κ *ᵥ y) = y := by
  have h : inject b ι κ *ᵥ y = (Sum.elim (0 : Win b ι → ℂ) y) ∘ (Equiv.prodSumDistrib (Fin b) ι κ) := by
    change ((fromRows (0 : Matrix (Win b ι) (Win b κ) ℂ) (1 : Sq (Win b κ))) *ᵥ y) ∘
      (Equiv.prodSumDistrib (Fin b) ι κ) = _
    rw [fromRows_mulVec, zero_mulVec, one_mulVec]
  rw [h]
  exact ⟨rfl, rfl⟩

theorem shift_cont (a : Dictionary) (U : Matrix ι ι (Laurent (d+1))) (m : ℕ) :
    Continuous (Function.uncurry (fun z => shift m (slice (ev U) z))) := by
  have ha : Continuous (fun x : Torus d × Circle => append x.1 x.2) := by
    apply continuous_pi
    intro i
    cases i using Fin.lastCases with
    | last => simpa [append] using (continuous_snd (X := Torus d) (Y := Circle))
    | cast i =>
      simp only [append, Fin.snoc_castSucc]
      exact (continuous_apply i).comp continuous_fst
  have hw : Continuous (fun x : Torus d × Circle => (x.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  exact (hw.pow m).smul ((a.cont U).comp ha)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem window_data {E T : Sq (Win b (ι ⊕ κ))} {P : Sq (Win b ι)} {Q : Sq (Win b κ)}
    (hu : IsUnit T) (hq : Q * Q = Q)
    (him : ∀ y, (∃ x, E *ᵥ x = x ∧ T *ᵥ x = y) ↔
      P *ᵥ leftPart y = leftPart y ∧ Q *ᵥ rightPart y = rightPart y)
    (hs : ∀ x, x ≠ 0 → E *ᵥ x = x →
      (rightPart (T *ᵥ x) = 0 → 0 < form (winJ b ι κ) x) ∧
      (leftPart (T *ᵥ x) = 0 → form (winJ b ι κ) x < 0)) :
    WindowData E T (winJ b ι κ) Q (project b ι κ) (inject b ι κ) := by
  refine ⟨hu, hq, fun y => ?_, fun x hx => ?_, fun y => ?_, fun x hn hx => ?_,
    fun x hn hx y hy => ?_⟩
  · rw [project_vec, (inject_vec y).2]
  · rw [project_vec]
    exact ((him _).mp ⟨x, hx, rfl⟩).2
  · apply (him _).mpr
    rw [(inject_vec _).1, (inject_vec _).2, mulVec_zero, mulVec_mulVec, hq]
    exact ⟨rfl, rfl⟩
  · rw [project_vec]
    exact (hs x hn hx).1
  · apply (hs x hn hx).2
    rw [hy, (inject_vec y).1]

theorem sig_square {R : Type} [Ring R] :
    (signature ι κ : Matrix _ _ R) * signature ι κ = 1 := by
  simp [signature, diagSum, fromBlocks_multiply, fromBlocks_one]

theorem shift_iso (a : Dictionary) {U : Matrix (ι ⊕ κ) (ι ⊕ κ) (Laurent (d+1))}
    (hu : adj U * signature ι κ * U = signature ι κ) (m : ℕ) (z : Torus d) (w : Circle) :
    let G := shift m (slice (ev U) z) w
    Gᴴ * signature ι κ * G = signature ι κ := by
  have h := congrArg (fun A => ev A (append z w)) hu
  rw [a.mul, a.mul, a.adjoint, eval_sig a] at h
  have hc : star ((w : ℂ) ^ m) * (w : ℂ) ^ m = 1 := by
    rw [← Circle.coe_pow, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_mul_cancel₀
      (Circle.coe_ne_zero _)]
  dsimp only [shift, slice]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hc, one_smul, h]

theorem main : Dictionary → Extraction → Bands → Paths → Signs → FreeImage →
    LaurentCuts → NegativeWindow → Representative := by
  intro a ex bands p s f cuts nw d ι κ _ _ _ _ U B m hu hb hm band
  subst B
  have unit : IsUnit U := by
    have hi : signature ι κ * adj U * signature ι κ * U = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (adj U), hu, sig_square]
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse hi)
  let g := fun z => shift m (slice (ev U) z)
  obtain ⟨_, _, _, _, _, cq, vt, hw⟩ :=
    nw (b := 2*m) g (by omega) (shift_cont a U m) (fun z => bands.shifted (band z))
      (shift_iso a hu m)
  let e := Equiv.prodSumDistrib (Fin (2*m)) ι κ
  let J₀ := (signature (Win (2*m) ι) (Win (2*m) κ) : Matrix _ _ (Laurent d)).submatrix e e
  have je (z : Torus d) : ev J₀ z = winJ (2*m) ι κ :=
    congrArg (fun A => A.submatrix e e) (eval_sig a (α := Win (2*m) ι) (β := Win (2*m) κ) z)
  have hj : (winJ (2*m) ι κ)ᴴ = winJ (2*m) ι κ := by
    unfold winJ signature diagSum
    rw [conjTranspose_submatrix, fromBlocks_conjTranspose]
    simp
  have hs : winJ (2*m) ι κ * winJ (2*m) ι κ = 1 := by
    unfold winJ
    rw [submatrix_mul_equiv, sig_square, submatrix_one_equiv]
  refine realize a ex p s f (R := project (2*m) ι κ) (I := inject (2*m) ι κ)
    J₀ je hj hs (cuts.shifted unit band) (fun z => (hw z).1)
    (fun z => (hw z).2.2.2.1) vt.1 cq ?_
  intro z
  obtain ⟨_, _, hq, _, him, hsign⟩ := hw z
  exact window_data (vt.2 z).1 hq him hsign

end Lau.PfRepresentative
end
end

section
noncomputable section
namespace Lau.PfModels
open Matrix

variable {ι X : Type} [DecidableEq ι] [TopologicalSpace X]

theorem cont {t w : X → Circle} {P : X → Sq ι} (ht : Continuous t)
    (hw : Continuous w) (hp : Continuous P) :
    Continuous (fun x => model (t x) (w x) (P x)) := by
  have hd : Continuous (fun x => (((t x : ℂ).re : ℂ) • P x + (1 - P x))) := by
    fun_prop
  have hl : Continuous (fun x => entryK (t x) (w x) • P x) := by
    unfold entryK u v
    fun_prop
  exact hd.matrix_fromBlocks hl hl.matrix_conjTranspose hd.neg

theorem arc (t w : Circle) : entryK t w =
    if 0 ≤ (t : ℂ).im then ((t : ℂ).im : ℂ) else (w : ℂ) * (t : ℂ).im := by
  simp only [entryK, u, v, smul_eq_mul]
  split
  · rw [abs_of_nonneg (by assumption)]
    ring
  · rw [abs_of_neg (by exact lt_of_not_ge (by assumption)), Complex.ofReal_neg]
    ring

theorem lengthK (t w : Circle) :
    ((t : ℂ).re : ℂ) * (t : ℂ).re + entryK t w * star (entryK t w) = 1 := by
  have hl : Complex.normSq (entryK t w) = (t : ℂ).im * (t : ℂ).im := by
    rw [arc]
    split <;> simp [Complex.normSq_ofReal]
  rw [Complex.star_def, Complex.mul_conj, hl, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.normSq_apply, Circle.normSq_coe, Complex.ofReal_one]

theorem band (P : Sq ι) (t : Circle) : Supported (-1) 1 (fun w => model t w P) := by
  let D := ((t : ℂ).re : ℂ) • P + (1 - P)
  let L := ((t : ℂ).im : ℂ) • P
  have hI : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  have hw (w : Circle) : star (w : ℂ) = (w : ℂ)⁻¹ := (Circle.coe_inv_eq_conj w).symm
  by_cases h : 0 ≤ (t : ℂ).im
  · refine ⟨fun j => if j = 0 then fromBlocks D L Lᴴ (-D) else 0, fun w => ?_⟩
    simp [model, arc, h, hI, D, L]
  · refine ⟨fun j => if j = 0 then fromBlocks D 0 0 (-D)
      else if j = 1 then fromBlocks 0 L 0 0 else fromBlocks 0 0 Lᴴ 0, fun w => ?_⟩
    simp [model, arc, h, hI, D, L, fromBlocks_smul, fromBlocks_add, mul_smul,
      conjTranspose_smul, hw]

variable [Fintype ι]

theorem invol (t w : Circle) (P : Sq ι) (hp : Pᴴ = P) (hs : P * P = P) :
    (model t w P).IsHermitian ∧ model t w P * model t w P = 1 := by
  let a : ℂ := (t : ℂ).re
  let l := entryK t w
  let D := a • P + (1 - P)
  have hd : Dᴴ = D := by simp [D, a, conjTranspose_smul, hp]
  have dp : D * P = a • P := by simp [D, add_mul, sub_mul, hs]
  have pd : P * D = a • P := by simp [D, mul_add, mul_sub, hs]
  have dd : D * D + (l * star l) • P = 1 := by
    rw [show D * D = a • (D * P) + (D - D * P) by
          conv => lhs; rhs; unfold D
          rw [mul_add, Matrix.mul_smul, mul_sub, mul_one],
        dp, smul_smul]
    unfold D
    rw [add_sub_cancel_left, add_right_comm, ← add_smul, lengthK, one_smul]
    abel
  change (fromBlocks D (l • P) (l • P)ᴴ (-D)).IsHermitian ∧ _
  constructor
  · unfold Matrix.IsHermitian
    simp [fromBlocks_conjTranspose, hd]
  · change fromBlocks D (l • P) (l • P)ᴴ (-D) * fromBlocks D (l • P) (l • P)ᴴ (-D) = _
    rw [fromBlocks_multiply]
    simp only [conjTranspose_smul, hp, neg_mul, mul_neg, neg_neg, Matrix.smul_mul,
      Matrix.mul_smul, hs, dp, pd, smul_smul, mul_comm (star l) l, dd,
      add_neg_cancel, add_comm _ (D * D), fromBlocks_one]

theorem bundle {d : ℕ} (f : Fam (d+1) ι) (hc : Continuous f) (hb : Banded 1 f)
    (hi : ∀ x, (f x).IsHermitian ∧ f x * f x = 1) :
    let p := fun x => (2 : ℂ)⁻¹ • (1 + f x)
    Valid .even f ∧ Banded 1 f ∧ (∀ z, f z * f z = 1) ∧ Continuous p ∧
    (∀ z, (p z).IsHermitian ∧ p z * p z = p z) ∧ (fun z => (2 : ℂ) • p z - 1) = f := by
  refine ⟨⟨hc, fun z => ⟨⟨⟨f z, f z, (hi z).2, (hi z).2⟩, rfl⟩, fun _ => (hi z).1⟩⟩,
    hb, fun z => (hi z).2, (by unfold Fam at f; fun_prop), fun z => ?_, ?_⟩
  · constructor
    · simp [IsHermitian, conjTranspose_smul, (hi z).1.eq]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, (hi z).2]
      module
  · funext z
    simp [smul_smul]

theorem twoB : Valid .even K2 ∧ Banded 1 K2 ∧ (∀ z, K2 z * K2 z = 1) ∧
    Continuous P2 ∧ (∀ z, (P2 z).IsHermitian ∧ P2 z * P2 z = P2 z) ∧
    (fun z => (2 : ℂ) • P2 z - 1) = K2 := by
  apply bundle (d := 1) K2
  · exact cont (t := fun z : Torus 2 => (z 0)⁻¹) (w := fun z => z 1)
      (P := fun _ => 1) (by fun_prop) (by fun_prop) continuous_const
  · intro z
    exact band 1 (z 0)⁻¹
  · exact fun z => invol _ _ 1 (by simp) (by simp)

theorem main : Models := by
  refine ⟨⟨cont continuous_fst continuous_snd continuous_const,
    fun t w => invol t w 1 (by simp) (by simp)⟩, twoB, ?_⟩
  let r := fun z : Torus 4 => fun i => z (Fin.castLE (by decide : 2 ≤ 4) i)
  apply bundle (d := 3) K4
  · exact cont (t := fun z : Torus 4 => (z 2)⁻¹) (w := fun z => z 3)
      (P := P2 ∘ r) (by fun_prop) (by fun_prop) (twoB.2.2.2.1.comp (by unfold r; fun_prop))
  · intro z
    have e (w : Circle) : r (append z w) = fun i => z (Fin.castLE (by decide : 2 ≤ 3) i) := by
      funext i
      change append z w (Fin.castSucc (Fin.castLE (by decide : 2 ≤ 3) i)) = _
      unfold append; rw [Fin.snoc_castSucc]
    unfold slice K4
    change Supported _ _ (fun w => model (z 2)⁻¹ w (P2 (r (append z w))))
    simp_rw [e]
    exact band _ _
  · intro z
    obtain ⟨hp, hs⟩ := twoB.2.2.2.2.1 (r z)
    exact invol _ _ _ hp hs

end Lau.PfModels
end
end

section
noncomputable section
namespace Lau.PfScalarPath
open Matrix
variable {b : ℕ}

def pick (hb : 1 ≤ b) : Win b Pair := (⟨0,hb⟩, Sum.inl 0)
def last (hb : 1 ≤ b) : Win b Pair := (⟨b-1,by omega⟩, Sum.inr 0)
def E (hb : 1 ≤ b) : Sq (Win b Pair) := single (pick hb) (pick hb) 1
def low (t : Circle) := min (t : ℂ).im 0
def rho (t : Circle) := low t ^ 2

def modes (t : Circle) (j : ℤ) : Sq Pair :=
  let a : ℂ := (t : ℂ).re
  let s : ℂ := low t
  let r : ℂ := (t : ℂ).im - s
  if j = -1 then single (Sum.inr 0) (Sum.inl 0) s
  else if j = 0 then fromBlocks (a • (1 : Sq (Fin 1))) (r • (1 : Sq (Fin 1)))
    (r • (1 : Sq (Fin 1))) (-(a • (1 : Sq (Fin 1))))
  else if j = 1 then single (Sum.inl 0) (Sum.inr 0) s else 0

theorem expansion (t w : Circle) :
    K t w = ∑ j ∈ Finset.Icc (-1 : ℤ) 1, (w : ℂ) ^ j • modes t j := by
  have hI : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  have hw : star (w : ℂ) = (w : ℂ)⁻¹ := (Circle.coe_inv_eq_conj w).symm
  have hl : entryK t w = (t : ℂ).im - (low t : ℂ) + (w : ℂ) * low t := by
    simp only [entryK, u, v, smul_eq_mul, low]
    rcases le_total (t : ℂ).im 0 with h|h
    · rw [abs_of_nonpos h, min_eq_left h, Complex.ofReal_neg]; ring
    · rw [abs_of_nonneg h, min_eq_right h, Complex.ofReal_zero]; ring
  ext (i|i) (j|j) <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
    simp [K, model, hl, hI, modes, single, hw, add_comm]

theorem get (F : Fourier) (t : Circle) (k : ℤ) : coeff (K t) k = modes t k := by
  rw [show K t = _ from funext (expansion t), F.extract]
  split
  · rfl
  · unfold modes
    dsimp
    split_ifs <;> first | rfl | omega

theorem crossing (F : Fourier) (t : Circle) (hb : 1 ≤ b) :
    mp b (K t) = single (last hb) (pick hb) (low t : ℂ) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  change coeff (K t) (negMode i - posMode j) r s = _
  rw [get F]
  have hn : negMode i - posMode j < 0 := by unfold negMode posMode; omega
  by_cases h : negMode i - posMode j = -1
  · have hi : i = ⟨b-1,by omega⟩ := Fin.ext (by unfold negMode posMode at h; dsimp; omega)
    have hj : j = ⟨0,hb⟩ := Fin.ext (by unfold negMode posMode at h; dsimp; omega)
    rw [h]; simp [modes, last, pick, single, hi, hj]
  · rw [single_apply_of_ne]
    · simp [modes, h, hn.ne, show negMode i - posMode j ≠ 1 by omega]
    · rintro ⟨hl,hp⟩
      have hi := congrArg (fun x : Win b Pair => x.1.val) hl
      have hj := congrArg (fun x : Win b Pair => x.1.val) hp
      simp only [last, pick] at hi hj
      unfold negMode posMode at h
      omega

theorem invK (M : Models) (t : Circle) : inverse (K t) = K t :=
  funext fun w => inv_eq_left_inv (M.scalar.2 t w).2

theorem terms (F : Fourier) (M : Models) (t : Circle) (hb : 1 ≤ b) :
    evenA b (K t) = (rho t : ℂ) • E hb ∧
    evenD b (K t) = (((t : ℂ).re : ℂ) * rho t) • E hb := by
  have hr : mm b (K t) (last hb) (last hb) = -((t : ℂ).re : ℂ) := by
    simp [mm, window, last, get F, modes]
  unfold evenA evenD
  rw [invK M, crossing F t hb, conjTranspose_single, single_mul_single_same,
    neg_mul, neg_mul, single_mul_mul_single, hr]
  simp [E, smul_single, rho, sq, mul_comm, mul_left_comm, single_neg]

theorem kcont (M : Models) (t : Circle) : Continuous (K t) :=
  M.scalar.1.comp (continuous_const.prodMk continuous_id)

theorem sharp (F : Fourier) (M : Models) (t : Circle) :
    (pp b (K t))ᴴ = pp b (K t) := by
  have hc (k : ℤ) : coeff (K t) k = (coeff (K t) (-k))ᴴ := by
    rw [← F.adjoint (kcont M t)]
    simp_rw [fun w => (M.scalar.2 t w).1.eq]
  ext i j
  unfold pp window
  rw [hc (posMode i.1 - posMode j.1), neg_sub]
  rfl

theorem row (F : Fourier) (t : Circle) (hb : 1 ≤ b) (hs : (t : ℂ).im < 0)
    (x : Win b Pair → ℂ) :
    ((pp b (K t)).mulVec x) (pick hb) = ((t : ℂ).re : ℂ) * x (pick hb) := by
  have he : pp b (K t) (pick hb) = single (pick hb) (pick hb) ((t : ℂ).re : ℂ) (pick hb) := by
    funext ⟨j,s⟩
    by_cases hj : j.val = 0
    · have h : j = ⟨0,hb⟩ := Fin.ext hj
      cases s with
      | inl i | inr i =>
        rw [Subsingleton.elim i 0]
        simp [pp, window, pick, h, posMode, get F, modes, low, min_eq_left hs.le, single]
    · have hz : -(j.val : ℤ) ≠ 0 := by omega
      have h1 : -(j.val : ℤ) ≠ 1 := by omega
      have hn : (⟨0,hb⟩ : Fin b) ≠ j := fun e => hj (congrArg Fin.val e.symm)
      simp [pp, window, pick, posMode, get F, modes, hz, h1, single, hn]
      split <;> simp
  change pp b (K t) (pick hb) ⬝ᵥ x = _
  rw [he]
  change (single (pick hb) (pick hb) ((t : ℂ).re : ℂ)).mulVec x (pick hb) = _
  simp [single_mulVec]

theorem ppcont (F : Fourier) (M : Models) (b : ℕ) : Continuous (fun t => pp b (K t)) := by
  apply continuous_matrix
  intro i j
  exact (F.cont K M.scalar.1 (posMode i.1 - posMode j.1)).matrix_elem i.2 j.2

end Lau.PfScalarPath
end
end

section
noncomputable section
namespace Lau.PfScalarPath
open Matrix Complex
open scoped ComplexOrder
variable {b : ℕ}

theorem kernel {ι : Type} [Fintype ι] (H : Sq ι) (h : Hᴴ = H)
    (x : ι → ℂ) (hx : -x - I • (H *ᵥ x) = 0) : x = 0 := by
  have realQ (A : Sq ι) (ha : Aᴴ = A) :
      star (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ x := by
    have e := star_dotProduct x (A *ᵥ x)
    rw [star_mulVec, ha, ← dotProduct_mulVec] at e
    exact e.symm
  have hx' := congrArg (fun y => star x ⬝ᵥ y) hx
  simp only [dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hx'
  have hy := congrArg star hx'
  have hxx := star_dotProduct x x
  rw [star_sub, star_neg, ← hxx, star_mul, realQ H h, star_zero, star_def, conj_I] at hy
  apply dotProduct_star_self_eq_zero.mp
  linear_combination -hx' / 2 - hy / 2

def H (hb : 1 ≤ b) (r : unitInterval) (t : Circle) :=
  ((1 - (r : ℝ) : ℝ) : ℂ) • pp b (K t) +
    (((t : ℂ).re * ((1 - (r : ℝ)) * rho t + (r : ℝ)) : ℝ) : ℂ) • E hb

def start (hb : 1 ≤ b) (r : unitInterval) (t : Circle) :=
  ((2 : ℂ) * rho t) • E hb - 1 - I • H hb r t

theorem Hstar (F : Fourier) (M : Models) (hb : 1 ≤ b) (r : unitInterval) (t : Circle) :
    (H hb r t)ᴴ = H hb r t := by
  simp only [H, conjTranspose_add, conjTranspose_smul, sharp F M, E,
    conjTranspose_single, star_one, star_def, conj_ofReal]

theorem zeroRe (t : Circle) (ha : (t : ℂ).re = 0) :
    (t : ℂ).im = -1 ∨ (t : ℂ).im = 1 := by
  have h := Circle.normSq_coe t
  rw [normSq_apply, ha] at h
  have : ((t : ℂ).im + 1) * ((t : ℂ).im - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h'|h' <;> [left; right] <;> linarith

theorem nz (a d : ℝ) (h : a = 0 → d ≠ 0) :
    (d : ℂ) - I * a ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp at hr hi
  exact h hi hr

theorem onPick (F : Fourier) (hb : 1 ≤ b) (r : unitInterval) (t : Circle)
    (hs : (t : ℂ).im < 0) (x : Win b Pair → ℂ) (hx : start hb r t *ᵥ x = 0) :
    x (pick hb) = 0 := by
  let c : ℝ := 1 + (1 - (r : ℝ)) * rho t
  have hc : 0 < c := by
    have hu := sub_nonneg.mpr r.2.2
    unfold c rho
    positivity
  have hn : ((2 * rho t - 1 : ℝ) : ℂ) - I * (((t : ℂ).re * c : ℝ) : ℂ) ≠ 0 := by
    apply nz
    intro h
    rcases zeroRe t ((mul_eq_zero.mp h).resolve_right hc.ne') with e|e
    · norm_num [rho, low, e]
    · linarith
  apply (mul_eq_zero.mp (show (((2 * rho t - 1 : ℝ) : ℂ) -
      I * (((t : ℂ).re * c : ℝ) : ℂ)) * x (pick hb) = 0 from ?_)).resolve_left hn
  have he := congrFun hx (pick hb)
  simp only [start, H, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row F t hb hs, E,
    single_mulVec, Function.update_self, one_mul] at he
  unfold c
  push_cast at *
  linear_combination he

theorem unitStart (F : Fourier) (M : Models) (hb : 1 ≤ b) (r : unitInterval) (t : Circle) :
    IsUnit (start hb r t) := by
  apply mulVec_injective_iff_isUnit.mp
  intro y z he
  apply sub_eq_zero.mp
  let x := y - z
  have hx : start hb r t *ᵥ x = 0 := by unfold x; rw [mulVec_sub, he, sub_self]
  have h0 : (((2 : ℂ) * rho t) • E hb) *ᵥ x = 0 := by
    rcases lt_or_ge (t : ℂ).im 0 with hs|hs
    · simp [E, single_mulVec, onPick F hb r t hs x hx]
    · simp [rho, low, min_eq_right hs]
  apply kernel _ (Hstar F M hb r t)
  rwa [start, sub_mulVec, sub_mulVec, h0, zero_sub, one_mulVec, smul_mulVec] at hx

def diagPair (hb : 1 ≤ b) (z w : ℂ) : Sq (Win b Pair) :=
  diagonal fun i => if i = pick hb then z else w

theorem diagEq (hb : 1 ≤ b) (z w : ℂ) :
    diagPair hb z w = (z-w) • E hb + w • (1 : Sq (Win b Pair)) := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases e : i = pick hb <;> simp [diagPair, E, single, e, eq_comm]
  · simp [diagPair, h, one_apply, E, single]
    exact fun e f => (h (e.symm.trans f)).elim

theorem first (F : Fourier) (M : Models) (hb : 1 ≤ b) :
    ∃ p, Connects .odd (fun t => evenC b (K t))
      (fun t => diagPair hb (((2 * rho t - 1 : ℝ) : ℂ) - I * (t : ℂ).re) (-1)) p := by
  let p := fun x : unitInterval × Circle => (↑((1 + (x.1 : ℝ))/2 : ℝ) : ℂ) • start hb x.1 x.2
  refine ⟨p, ⟨?_, fun x => ⟨?_, by simp⟩⟩, fun t => ?_, fun t => ?_⟩
  · have hp : Continuous (fun x : unitInterval × Circle => pp b (K x.2)) := (ppcont F M b).comp continuous_snd
    unfold p start H rho low
    fun_prop
  · have ha : 0 < (1 + (x.1 : ℝ))/2 := by have := x.1.2.1; positivity
    apply mulVec_injective_iff_isUnit.mp
    intro y z he
    unfold p at he; rw [smul_mulVec, smul_mulVec] at he
    exact mulVec_injective_iff_isUnit.mpr (unitStart F M hb x.1 x.2)
      (smul_right_injective _ (ofReal_ne_zero.mpr ha.ne') he)
  · obtain ⟨ha, hd⟩ := terms F M t hb
    simp only [p, start, H, evenC, evenS, invK M, ha, hd, Set.Icc.coe_zero,
      conjTranspose_smul, E, conjTranspose_single, star_one, star_def, conj_ofReal]
    push_cast
    module
  · simp only [p, start, H, Set.Icc.coe_one, diagEq]
    push_cast
    module

end Lau.PfScalarPath
end
end

section
noncomputable section
namespace Lau.PfScalarPath
open Matrix Complex
variable {b : ℕ}

def clip (r : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one r

theorem join {ι : Type} [Fintype ι] [DecidableEq ι] {f g h : Circle → Sq ι}
    (a : ∃ p, Connects .odd f g p) (c : ∃ q, Connects .odd g h q) :
    ∃ p, Connects .odd f h p := by
  obtain ⟨p, ⟨hp,up⟩, p0,p1⟩ := a
  obtain ⟨q, ⟨hq,uq⟩, q0,q1⟩ := c
  have h0 : clip 0 = 0 := by simp [clip]
  have h1 : clip 1 = 1 := by simp [clip]
  have hc : Continuous clip := continuous_projIcc (h := zero_le_one)
  refine ⟨fun x => if 2 * (x.1 : ℝ) ≤ 1 then p (clip (2 * x.1.val),x.2)
      else q (clip (2 * x.1.val-1),x.2), ⟨?_, ?_⟩, ?_, ?_⟩
  · refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
    · exact hp.comp (show Continuous (fun x : unitInterval × Circle => (clip (2 * x.1.val),x.2)) by fun_prop)
    · exact hq.comp (show Continuous (fun x : unitInterval × Circle => (clip (2 * x.1.val-1),x.2)) by fun_prop)
    intro x hx
    simp [hx,h1,h0,p1,q0]
  · intro x
    dsimp only; split
    · exact up _
    · exact uq _
  · simp [h0,p0]
  · norm_num [h1,q1]

theorem diagPath (hb : 1 ≤ b) (z w : unitInterval × Circle → ℂ)
    (cz : Continuous z) (cw : Continuous w) (uz : ∀ x, z x ≠ 0) (uw : ∀ x, w x ≠ 0) :
    ∃ p, Connects .odd (fun t => diagPair hb (z (0,t)) (w (0,t)))
      (fun t => diagPair hb (z (1,t)) (w (1,t))) p := by
  refine ⟨fun x => diagPair hb (z x) (w x), ⟨?_, fun x => ⟨?_, by simp⟩⟩,
    fun _ => rfl, fun _ => rfl⟩
  · simp_rw [diagEq]
    fun_prop
  · apply isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro i
    apply isUnit_iff_ne_zero.mpr
    split <;> [exact uz x; exact uw x]

def mid (t : Circle) : ℂ := -I * star (t : ℂ)

theorem midEq (t : Circle) : mid t = -((t : ℂ).im : ℂ) - I * (t : ℂ).re := by
  apply Complex.ext <;> simp [mid]

theorem second (hb : 1 ≤ b) :
    ∃ p, Connects .odd
      (fun t => diagPair hb (((2 * rho t - 1 : ℝ) : ℂ) - I * (t : ℂ).re) (-1))
      (fun t => diagPair hb (mid t) (-1)) p := by
  let z := fun x : unitInterval × Circle =>
    (↑((1 - x.1.val) * (2 * rho x.2 - 1) - x.1.val * (x.2 : ℂ).im) : ℂ) - I * (x.2 : ℂ).re
  have hn (x) : z x ≠ 0 := by
    apply nz
    intro ha
    rcases zeroRe x.2 ha with e|e <;> norm_num [rho, low, e]
  simpa [z,midEq] using diagPath hb z (fun _ => -1) (by unfold z rho low; fun_prop)
    continuous_const hn (by simp)

def phase (r : ℝ) : ℂ := (r : ℂ) - I * (1-r)
theorem phaseNZ (r : ℝ) : phase r ≠ 0 := by
  simpa [phase] using nz (1-r) r (by intro h; linarith)

theorem rotate (hb : 1 ≤ b) :
    ∃ p, Connects .odd (fun t => diagPair hb (mid t) (-1)) (selected b) p := by
  have hs : selected b = fun t : Circle => diagPair hb (star (t : ℂ)) 1 := by
    funext t
    unfold selected diagPair
    congr 1
    funext i
    simp [pick, Prod.ext_iff, Fin.ext_iff]
  rw [hs]
  have ht (x : unitInterval × Circle) : phase x.1 * star (x.2 : ℂ) ≠ 0 :=
    mul_ne_zero (phaseNZ _) (star_ne_zero.mpr (Circle.coe_ne_zero _))
  simpa [phase, mid, I_sq] using
    diagPath hb (fun x => phase x.1 * star (x.2 : ℂ)) (fun x => phase x.1 ^ 2)
      (by unfold phase; fun_prop) (by unfold phase; fun_prop) ht
      (fun x => pow_ne_zero _ (phaseNZ _))

theorem main : Fourier → EvenCore → Models → ScalarPath := by
  intro F _ M b hb
  exact join (first F M hb) (join (second hb) (rotate hb))

end Lau.PfScalarPath
end
end

section
noncomputable section
namespace Lau.PfDeformation
open Matrix Complex
open scoped ComplexOrder

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def Lower (A : Sq ι) (c : ℝ) := (A - (c : ℂ) • (1 : Sq ι)).PosSemidef

omit [DecidableEq ι] [Fintype ι] in
theorem psScale {A : Sq ι} (h : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef :=
  by simpa using h.smul hc

theorem lowerBlock {A : Sq ι} {c : ℝ} (h : Lower A c) :
    Lower (diagSum A A) c := by
  let R := A - (c : ℂ) • (1 : Sq ι)
  have hr : R.PosSemidef := h
  have e : diagSum A A - (c : ℂ) • (1 : Sq (ι ⊕ ι)) = diagSum R R := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one]
    simp only [diagSum, R, fromBlocks_smul, fromBlocks_add, smul_zero, add_zero, sub_add_cancel]
  unfold Lower
  rw [e, posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [IsHermitian, diagSum, fromBlocks_conjTranspose, hr.isHermitian.eq], fun x => ?_⟩
  rw [diagSum, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  exact add_nonneg (hr.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (hr.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

theorem weights (w : Circle) : normSq (u (w : ℂ)) + normSq (v (w : ℂ)) = 1 := by
  norm_num [u,v, smul_eq_mul, normSq_add, normSq_sub, normSq_mul, normSq_inv,
    normSq_ofNat]
  ring

theorem lowerGram (S : Squares) (w : Circle) (a d c : ℝ) {H : Sq ι}
    (hh : H.IsHermitian) (hl : Lower (H * H) c) :
    Lower ((blend a d w H)ᴴ * blend a d w H)
      (a^2 * normSq (u (w : ℂ)) + d^2 * normSq (v (w : ℂ)) * c) := by
  unfold Lower
  rw [(S.gram H a d w hh).2]
  have hp := psScale (A := H * H - (c : ℂ) • 1) hl
    (mul_nonneg (sq_nonneg d) (normSq_nonneg (v (w : ℂ))))
  convert hp using 1
  simp only [normSq_mul, normSq_ofReal]
  push_cast
  module

theorem weaker {A : Sq ι} {c d : ℝ} (h : Lower A c) (he : d ≤ c) : Lower A d := by
  have hp := psScale (A := (1 : Sq ι)) PosSemidef.one (sub_nonneg.mpr he)
  unfold Lower at *
  convert h.add hp using 1
  push_cast
  module

theorem gramUnit (S : Squares) (w : Circle) {a d c : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hc : 0 < c) {H : Sq ι} (hh : H.IsHermitian) (hl : Lower (H * H) c) :
    IsUnit (blend a d w H) := by
  let U := normSq (u (w : ℂ))
  let V := normSq (v (w : ℂ))
  have hu : 0 ≤ U := normSq_nonneg _
  have hv : 0 ≤ V := normSq_nonneg _
  have he : U + V = 1 := weights w
  have ht : 0 < a^2 * U + d^2 * V * c := by
    rcases hu.eq_or_lt with h|h
    · have : 0 < V := by linarith
      positivity
    · positivity
  have hp := lowerGram S w a d c hh hl
  have h1 : ((↑(a^2 * U + d^2 * V * c) : ℂ) • (1 : Sq ι)).PosDef :=
    by
      generalize a^2 * U + d^2 * V * c = k at ht ⊢
      simpa using (PosDef.one (n := ι) (R := ℂ)).smul ht
  unfold Lower at hp
  have hh' := PosDef.posSemidef_add hp h1
  rw [sub_add_cancel] at hh'
  exact isUnit_of_mul_isUnit_right hh'.isUnit

def normalH (F : Sq ι) (w : Circle) :=
  blockH (realPart F) (imagPart F) (imagPart F * imagPart F) w

theorem recompute (S : Squares) (z w : Circle) {a : ℝ} (ha : 3/4 ≤ a^2)
    {H : Sq ι} (hh : H.IsHermitian) (hl : Lower (H * H) (3/4)) :
    let T := normalH (blend a 1 z H) w
    T.IsHermitian ∧ Lower (T * T) (1/2) := by
  let F := blend a 1 z H
  have hf : Lower (Fᴴ * F) (3/4) := by
    apply weaker (lowerGram S z a 1 (3/4) hh hl)
    nlinarith [weights z, mul_nonneg (sub_nonneg.mpr ha) (normSq_nonneg (u (z : ℂ)))]
  obtain ⟨ht, he, _⟩ := S.normal F w (S.gram H a 1 z hh).1
  refine ⟨ht, ?_⟩
  change Lower (normalH F w * normalH F w) _
  unfold normalH
  rw [he]
  apply lowerBlock
  let Q := u (w : ℂ) • (1 : Sq ι) +
    (2 * v (w : ℂ)) • (imagPart F * imagPart F - (2 : ℂ)⁻¹ • (1 : Sq ι))
  have hq := psScale (posSemidef_conjTranspose_mul_self Q) (by norm_num : (0:ℝ) ≤ 1/4)
  unfold Lower at *
  convert hf.add hq using 1
  unfold Q
  push_cast
  module

end Lau.PfDeformation
end
end

section
noncomputable section
namespace Lau.PfDeformation
open Matrix

def Run (f g : Fam 5 Four) :=
  ∃ p, Connects .odd f g p ∧ ∀ t z, Supported 0 1 (slice (fun x => p (t,x)) z)

def clip (r : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one r

theorem join {f g h : Fam 5 Four} (a : Run f g) (c : Run g h) : Run f h := by
  obtain ⟨p, ⟨⟨hp,up⟩, p0,p1⟩, bp⟩ := a
  obtain ⟨q, ⟨⟨hq,uq⟩, q0,q1⟩, bq⟩ := c
  have h0 : clip 0 = 0 := by simp [clip]
  have h1 : clip 1 = 1 := by simp [clip]
  have hc : Continuous clip := continuous_projIcc (h := zero_le_one)
  refine ⟨fun x => if 2 * (x.1 : ℝ) ≤ 1 then p (clip (2 * x.1.val),x.2)
      else q (clip (2 * x.1.val-1),x.2), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
    · exact hp.comp (show Continuous (fun x : unitInterval × Torus 5 => (clip (2 * x.1.val),x.2)) by fun_prop)
    · exact hq.comp (show Continuous (fun x : unitInterval × Torus 5 => (clip (2 * x.1.val-1),x.2)) by fun_prop)
    intro x hx
    simp [hx,h1,h0,p1,q0]
  · intro x
    dsimp only; split
    · exact up _
    · exact uq _
  · simp [h0,p0]
  · norm_num [h1,q1]
  · intro t z
    by_cases h : 2 * (t : ℝ) ≤ 1
    · simp only [if_pos h]; exact bp _ _
    · simp only [if_neg h]; exact bq _ _

def base (z : Torus 5) : Torus 4 := fun i => z i.castSucc
def family (a b : ℝ) (H : Fam 4 Four) (z : Torus 5) :=
  blend a b (z 4) (H (base z))

theorem band (a b : ℝ) (H : Fam 4 Four) (z : Torus 4) :
    Supported 0 1 (slice (family a b H) z) := by
  refine ⟨fun j => ((a : ℂ)/2) • 1 + (if j = 0 then -(b : ℂ)/2 else (b : ℂ)/2) • H z,
    fun w => ?_⟩
  have h : base (append z w) = z := by funext i; simp [base, append]
  have e : append z w 4 = w := Fin.snoc_last _ _
  have hI : Finset.Icc (0 : ℤ) 1 = {0,1} := by decide
  simp only [slice, family, h, e, blend, u, v, smul_eq_mul, hI]
  norm_num
  module

theorem makeRun (S : Squares) (a b : unitInterval → ℝ) (H : unitInterval → Fam 4 Four)
    (ca : Continuous a) (cb : Continuous b) (ch : Continuous (Function.uncurry H))
    (ha : ∀ r, 0 < a r) (hb : ∀ r, 0 < b r)
    (hh : ∀ r z, (H r z).IsHermitian ∧ Lower (H r z * H r z) (1/2)) :
    Run (family (a 0) (b 0) (H 0)) (family (a 1) (b 1) (H 1)) := by
  refine ⟨fun x => family (a x.1) (b x.1) (H x.1) x.2, ⟨⟨?_, ?_⟩,fun _ => rfl,fun _ => rfl⟩,
    fun r => band (a r) (b r) (H r)⟩
  · have hp : Continuous (fun x : unitInterval × Torus 5 => H x.1 (base x.2)) :=
      ch.comp (show Continuous (fun x : unitInterval × Torus 5 => (x.1, base x.2)) by unfold base; fun_prop)
    unfold family blend u v
    have hu : Continuous (fun x : unitInterval × Torus 5 => (a x.1 : ℂ) * u (x.2 4 : ℂ)) := by unfold u; fun_prop
    have hv : Continuous (fun x : unitInterval × Torus 5 => (b x.1 : ℂ) * v (x.2 4 : ℂ)) := by unfold v; fun_prop
    exact (hu.smul (continuous_const (y := (1 : Sq Four)))).add (hv.smul hp)
  · intro x
    obtain ⟨he, hl⟩ := hh x.1 (base x.2)
    exact ⟨gramUnit S (x.2 4) (ha x.1) (hb x.1) (by norm_num : (0:ℝ) < 1/2) he hl, by simp⟩

theorem stabilize (Bnd : Bands) {f g : Fam 5 Four} (hr : Run f g) {m : ℕ} (hm : 1 ≤ m) :
    StableAt .odd m f g := by
  obtain ⟨p, ⟨⟨hp,up⟩, p0,p1⟩, bp⟩ := hr
  let J : Sq (Fin 1) := 1
  have hj : Good .odd J := ⟨isUnit_one, by simp⟩
  refine ⟨1, 1, J, J, Equiv.refl _, fun x => diagSum (p x) J, hj, hj,
    ⟨⟨hp.matrix_fromBlocks continuous_const continuous_const continuous_const, ?_⟩,
    fun z => ?_, fun z => ?_⟩, fun t => ?_⟩
  · intro x
    obtain ⟨u,hu⟩ := (up x).1
    refine ⟨⟨⟨diagSum (p x) J, diagSum (↑u⁻¹) J, ?_, ?_⟩, rfl⟩, by simp⟩ <;>
      simp [diagSum, J, ← hu, fromBlocks_multiply]
  · dsimp only; rw [p0]; rfl
  · dsimp only; rw [p1]; rfl
  · apply Bnd.sum (f := fun z => p (t,z)) (g := fun _ => J) _ (Bnd.constant _ _)
    apply Bnd.mono hm
    intro z
    obtain ⟨c,hc⟩ := bp t z
    refine ⟨fun j => if j = -1 then 0 else c j, fun w => ?_⟩
    rw [hc, show Finset.Icc (0:ℤ) 1 = {0,1} by decide]
    norm_num [show Finset.Icc (-1:ℤ) 1 = {-1,0,1} by decide]

end Lau.PfDeformation
end
end

section
noncomputable section
namespace Lau.PfDeformation
open Matrix OMA.S_mo_514693

variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem monoEval (z : Torus 5) (i : Fin 5) (k : ℤ) :
    evalLaurent (point z) (mon i k) = (z i : ℂ) ^ k := by
  simp [evalLaurent, mon, point, Finsupp.sum_single_index, Pi.single_apply]

theorem lcEval (z : Torus 5) (c : ℂ) :
    evalLaurent (point z) (lc c) = c := by
  simp [evalLaurent, lc, point, Finsupp.sum_single_index]

omit [DecidableEq ι] in
theorem evH (D : Dictionary) (z : Torus 5) (F : Matrix ι ι (Laurent 5)) (i : Fin 5) :
    ev (laurH F (mon i 1)) z = normalH (ev F z) (z i) := by
  obtain ⟨φ,hφ⟩ := D.hom z
  have hw : φ (mon i 1) = (z i : ℂ) := by simp [hφ, monoEval]
  have ha (A B : Matrix ι ι (Laurent 5)) : ev (A + B) z = ev A z + ev B z := by
    ext; simp [ev, ← hφ]
  have hn (A : Matrix ι ι (Laurent 5)) : ev (-A) z = -ev A z := by
    ext; simp [ev, ← hφ]
  have hs (A : Matrix ι ι (Laurent 5)) (c : ℂ) : ev (c • A) z = c • ev A z := by
    ext; simp [ev, ← hφ]
  have hm (A : Matrix ι ι (Laurent 5)) (c : Laurent 5) : ev (c • A) z = φ c • ev A z := by
    ext; simp [ev, ← hφ]
  simp only [laurH, laurS, D.blocks, D.adjoint, hn, hs, ha, sub_eq_add_neg, hm, D.mul,
    normalH, blockH, realPart, imagPart, u, v, map_smul, map_add, map_neg, map_one, hw]

omit [Fintype ι] in
theorem evBlend (D : Dictionary) (z : Torus 5) (H : Matrix ι ι (Laurent 5))
    (a b : Laurent 5) (r s : ℝ) (w : Circle)
    (ha : evalLaurent (point z) a = (r : ℂ) * u (w : ℂ))
    (hb : evalLaurent (point z) b = (s : ℂ) * v (w : ℂ)) :
    ev (a • (1 : Matrix ι ι (Laurent 5)) + b • H) z = blend r s w (ev H z) := by
  obtain ⟨φ,hφ⟩ := D.hom z
  rw [← hφ] at ha hb
  ext i j
  simp [ev, blend, ← hφ, ha, hb, one_apply, apply_ite φ]

theorem evalB (D : Dictionary) (z : Torus 5) :
    ev B z = blend (Real.sqrt 2) 2 (z 4)
      (normalH (blend (Real.sqrt 3 / 2) 1 (z 2)⁻¹ (normalH (ev F1 z) (z 1))) (z 3)) := by
  obtain ⟨φ,hφ⟩ := D.hom z
  have hw (i : Fin 5) (n : ℤ) : φ (mon i n) = (z i : ℂ)^n := by rw [hφ, monoEval]
  have hc (a : ℂ) : φ (lc a) = a := by rw [hφ, lcEval]
  have h3 : ev F3 z = blend (Real.sqrt 3 / 2) 1 (z 2)⁻¹ (ev H2 z) := by
    apply evBlend D
    · simp [← hφ, u, hw, hc]; ring
    · simp [← hφ, v, hw]
  have h5 : ev B z = blend (Real.sqrt 2) 2 (z 4) (ev H4 z) := by
    apply evBlend D
    · simp [← hφ, u, hw, hc]; ring
    · simp [← hφ, v, hw, two_mul] <;> ring
  rw [h5, H4, evH D, h3, H2, evH D]

end Lau.PfDeformation
end
end

section
noncomputable section
namespace Lau.PfDeformation
open Matrix Complex
open scoped ComplexOrder

variable {ι : Type} [DecidableEq ι]

def grow (r : unitInterval) (s : ℝ) := s^2 + (r : ℝ) * (|s| - s^2)
def part (P : Sq ι) (t : Circle) := (t : ℂ) • P + (1-P)
def stage (P : Sq ι) (t w : Circle) (r : unitInterval) :=
  blockH (((t : ℂ).re : ℂ) • P + (1-P)) (((t : ℂ).im : ℂ) • P)
    ((grow r (t : ℂ).im : ℂ) • P) w

theorem finish (P : Sq ι) (t w : Circle) : stage P t w 1 = model t w P := by
  simp [stage, blockH, model, entryK, grow, sub_smul, mul_smul]

theorem parts (P : Sq ι) (hp : Pᴴ = P) (t : Circle) :
    realPart (part P t) = ((t : ℂ).re : ℂ) • P + (1-P) ∧
    imagPart (part P t) = ((t : ℂ).im : ℂ) • P := by
  have hr : ((t : ℂ).re : ℂ) = ((t : ℂ) + star (t : ℂ))/2 := by
    apply Complex.ext <;> simp [div_ofNat_re, div_ofNat_im]
  have hi : ((t : ℂ).im : ℂ) = (2 * I)⁻¹ * ((t : ℂ) - star (t : ℂ)) := by
    rw [← div_eq_inv_mul, eq_div_iff (by simp)]
    apply Complex.ext <;> simp <;> ring
  simp only [realPart, imagPart, part, conjTranspose_add, conjTranspose_smul, hp,
    conjTranspose_sub, conjTranspose_one, hr, hi]
  constructor <;> module

theorem scalarBound (t w : Circle) (r : unitInterval) :
    3/4 ≤ (t : ℂ).re ^ 2 + normSq (u (w : ℂ)) * (t : ℂ).im ^ 2 +
      normSq (v (w : ℂ)) * grow r (t : ℂ).im ^ 2 := by
  let s := (t : ℂ).im
  have he : (t : ℂ).re ^ 2 + s^2 = 1 := by
    simpa only [normSq_apply, sq] using Circle.normSq_coe t
  have ha : s^2 ≤ |s| := by
    have h : |s| ≤ 1 := by nlinarith [sq_abs s, sq_nonneg (t : ℂ).re]
    nlinarith [abs_nonneg s, sq_abs s]
  have hg : s^2 ≤ grow r s := le_add_of_nonneg_right (mul_nonneg r.2.1 (sub_nonneg.mpr ha))
  have h2 : (s^2)^2 ≤ grow r s ^ 2 := by nlinarith [sq_nonneg s]
  have h3 : 3/4 ≤ (t : ℂ).re^2 + grow r s ^ 2 := by nlinarith [sq_nonneg (s^2-1/2)]
  let U := normSq (u (w : ℂ))
  let V := normSq (v (w : ℂ))
  have h : U + V = 1 := weights w
  change 3/4 ≤ (t : ℂ).re ^ 2 + U * s^2 + V * grow r s ^ 2
  calc
    _ ≤ U * ((t : ℂ).re ^ 2 + s^2) + V * ((t : ℂ).re ^ 2 + grow r s ^ 2) := by
      have hu : 0 ≤ U := normSq_nonneg _
      have hv : 0 ≤ V := normSq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left h3 hv]
    _ = _ := by linear_combination (t : ℂ).re ^ 2 * h

variable [Fintype ι]

theorem beginStage (P : Sq ι) (hp : Pᴴ = P) (hs : P * P = P) (t w : Circle) :
    stage P t w 0 = normalH (part P t) w := by
  rw [normalH, (parts P hp t).1, (parts P hp t).2]
  simp only [stage, grow, Set.Icc.coe_zero, zero_mul, add_zero, sq, ofReal_mul,
    Matrix.smul_mul, Matrix.mul_smul, hs, smul_smul]

omit [DecidableEq ι] in
theorem projPos (P : Sq ι) (hp : Pᴴ = P) (hs : P * P = P) : P.PosSemidef := by
  simpa only [hp, hs] using posSemidef_conjTranspose_mul_self P

theorem stageBound (S : Squares) (P : Sq ι) (hp : Pᴴ = P) (hs : P * P = P)
    (t w : Circle) (r : unitInterval) :
    (stage P t w r).IsHermitian ∧ Lower (stage P t w r * stage P t w r) (3/4) := by
  let a := (t : ℂ).re
  let s := (t : ℂ).im
  let g := grow r s
  let D := (a : ℂ) • P + (1 - P)
  have hd : D.IsHermitian := by simp [D, IsHermitian, hp, conjTranspose_smul]
  have hx (x : ℝ) : ((x : ℂ) • P).IsHermitian := by simp [IsHermitian, hp, conjTranspose_smul]
  have hc (x : ℝ) : Commute D ((x : ℂ) • P) := by
    unfold Commute SemiconjBy
    simp [D, add_mul, sub_mul, mul_add, mul_sub, hs, smul_smul, mul_comm]
  have hst : Commute ((s : ℂ) • P) ((g : ℂ) • P) := by
    unfold Commute SemiconjBy
    simp [smul_smul, mul_comm]
  obtain ⟨hh, he⟩ := S.general D _ _ w hd (hx s) (hx g) (hc s) (hc g) hst
  refine ⟨hh, ?_⟩
  unfold stage
  rw [he]
  apply lowerBlock
  have hq := projPos (1-P) (by simp [hp]) (by simp [sub_mul, mul_sub, hs])
  have h1 := psScale (projPos P hp hs) (sub_nonneg.mpr (scalarBound t w r))
  have h2 := psScale hq (by norm_num : (0:ℝ) ≤ 1/4)
  unfold Lower
  convert h1.add h2 using 1
  unfold D a g s
  simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, hs]
  push_cast
  module

end Lau.PfDeformation
end
end

section
noncomputable section
namespace Lau.PfDeformation
open Matrix

def changeToOne (a : ℝ) (s : unitInterval) := a + (s : ℝ) * (1-a)
theorem at0 (a : ℝ) : changeToOne a 0 = a := by simp [changeToOne]
theorem at1 (a : ℝ) : changeToOne a 1 = 1 := by simp [changeToOne]
theorem positive {a : ℝ} (ha : 0 < a) (s : unitInterval) : 0 < changeToOne a s := by
  unfold changeToOne
  rcases s.2.1.eq_or_lt with h|h
  · rw [← h]; simpa
  · nlinarith [s.2.2]

def early (r s : unitInterval) (z : Torus 4) :=
  normalH (blend (changeToOne (Real.sqrt 3 / 2) s) 1 (z 2)⁻¹
    (stage (1 : Sq (Fin 1)) (z 0)⁻¹ (z 1) r)) (z 3)

def sub (z : Torus 4) : Torus 2 := fun i => z (Fin.castLE (by decide : 2 ≤ 4) i)
def late (r : unitInterval) (z : Torus 4) := stage (P2 (sub z)) (z 2)⁻¹ (z 3) r

theorem earlyBound (S : Squares) (r s : unitInterval) (z : Torus 4) :
    (early r s z).IsHermitian ∧ Lower (early r s z * early r s z) (1/2) := by
  have ha : 3/4 ≤ changeToOne (Real.sqrt 3 / 2) s ^ 2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have hl : Real.sqrt 3 / 2 ≤ 1 := by nlinarith
    have hu : Real.sqrt 3 / 2 ≤ changeToOne (Real.sqrt 3 / 2) s :=
      le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.mpr hl))
    nlinarith [Real.sqrt_nonneg 3]
  obtain ⟨hh,hl⟩ := stageBound S (1 : Sq (Fin 1)) (by simp) (by simp) (z 0)⁻¹ (z 1) r
  exact recompute S (z 2)⁻¹ (z 3) ha hh hl

theorem lateBound (S : Squares) (M : Models) (r : unitInterval) (z : Torus 4) :
    (late r z).IsHermitian ∧ Lower (late r z * late r z) (1/2) := by
  obtain ⟨hp, hs⟩ := M.two.2.2.2.2.1 (sub z)
  obtain ⟨hh,hl⟩ := stageBound S _ hp.eq hs (z 2)⁻¹ (z 3) r
  exact ⟨hh, weaker hl (by norm_num)⟩

theorem cNormal {X ι : Type} [TopologicalSpace X] [Fintype ι] {F : X → Sq ι} {w : X → Circle}
    (hf : Continuous F) (hw : Continuous w) : Continuous (fun x => normalH (F x) (w x)) := by
  have hd : Continuous (fun x => realPart (F x)) := by unfold realPart; fun_prop
  have hs : Continuous (fun x => imagPart (F x)) := by unfold imagPart; fun_prop
  have hl : Continuous (fun x => u (w x : ℂ) • imagPart (F x) -
      v (w x : ℂ) • (imagPart (F x) * imagPart (F x))) := by unfold u v; fun_prop
  exact hd.matrix_fromBlocks hl hl.matrix_conjTranspose hd.neg

theorem cStage {X ι : Type} [DecidableEq ι] [TopologicalSpace X] {P : X → Sq ι}
    {t w : X → Circle} {r : X → unitInterval}
    (hp : Continuous P) (ht : Continuous t) (hw : Continuous w) (hr : Continuous r) :
    Continuous (fun x => stage (P x) (t x) (w x) (r x)) := by
  unfold stage blockH grow u v
  apply Continuous.matrix_fromBlocks <;> fun_prop

theorem earlyRun (S : Squares) (r s : unitInterval → unitInterval)
    (cr : Continuous r) (cs : Continuous s) :
    Run (family (Real.sqrt 2) 2 (early (r 0) (s 0)))
      (family (Real.sqrt 2) 2 (early (r 1) (s 1))) := by
  refine makeRun S (fun _ => Real.sqrt 2) (fun _ => 2) (fun x => early (r x) (s x))
    continuous_const continuous_const ?_ (by intro; positivity) (by intro; norm_num)
    (fun x => earlyBound S _ _)
  unfold Function.uncurry early
  apply cNormal _ (by fun_prop)
  have hc : Continuous (fun x : unitInterval × Torus 4 =>
      stage (1 : Sq (Fin 1)) (x.2 0)⁻¹ (x.2 1) (r x.1)) :=
    cStage continuous_const (by fun_prop) (by fun_prop) (by fun_prop)
  unfold blend changeToOne u v
  fun_prop

theorem startEq (D : Dictionary) : family (Real.sqrt 2) 2 (early 0 0) = ev B := by
  funext z
  have h : ev F1 z = part 1 (z 0)⁻¹ := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [ev, F1, monoEval, part]
  rw [evalB D, h, family, early, at0, beginStage _ (by simp) (by simp)]
  rfl

theorem splitEq {ι : Type} [DecidableEq ι] (P : Sq ι) (w : Circle) :
    blend 1 1 w ((2 : ℂ) • P - 1) = part P w := by
  simp only [blend, part, u, v, Complex.ofReal_one, smul_eq_mul]
  module

theorem middleEq (M : Models) : early 1 1 = late 0 := by
  funext z
  obtain ⟨hp,hs⟩ := M.two.2.2.2.2.1 (sub z)
  have he : (2 : ℂ) • P2 (sub z) - 1 = K2 (sub z) := congrFun M.two.2.2.2.2.2 _
  rw [early, late, at1, finish, beginStage _ hp.eq hs, ← splitEq, he]
  rfl

theorem endEq (M : Models) : family 1 1 (late 1) = roll P4 := by
  funext z
  have he : (2 : ℂ) • P4 (base z) - 1 = K4 (base z) := congrFun M.four.2.2.2.2.2 _
  change blend 1 1 (z 4) (late 1 (base z)) = part (P4 (base z)) (z 4)
  rw [← splitEq, he, late, finish]
  rfl

theorem path (D : Dictionary) (S : Squares) (M : Models) : Run (ev B) (roll P4) := by
  have a := earlyRun S id (fun _ => 0) continuous_id continuous_const
  have b := earlyRun S (fun _ => 1) id continuous_const continuous_id
  have c := makeRun S (fun _ => Real.sqrt 2) (fun _ => 2) late
    continuous_const continuous_const (by
      have hp : Continuous (fun x : unitInterval × Torus 4 => P2 (sub x.2)) :=
        M.two.2.2.2.1.comp (show Continuous (fun x : unitInterval × Torus 4 => sub x.2) by
          unfold sub; fun_prop)
      unfold Function.uncurry late
      exact cStage hp (by fun_prop) (by fun_prop) continuous_fst)
    (by intro; positivity) (by intro; norm_num) (lateBound S M)
  have d := makeRun S (changeToOne (Real.sqrt 2)) (changeToOne 2) (fun _ => late 1)
    (by unfold changeToOne; fun_prop) (by unfold changeToOne; fun_prop)
    (by
      have he : late 1 = K4 := by funext z; rw [late, finish]; rfl
      rw [he]
      exact M.four.1.1.comp continuous_snd)
    (positive (by positivity)) (positive (by norm_num)) (fun _ => lateBound S M 1)
  simp only [at0, at1, endEq M] at d
  rw [← startEq D]
  apply join a
  apply join b
  rw [id_eq, middleEq M]
  exact join c d

theorem main : Dictionary → Squares → Models → Bands → Paths → Deformation := by
  intro D S M Bnd _
  exact ⟨path D S M, fun h => stabilize Bnd (path D S M) h⟩

end Lau.PfDeformation
end
end

section
noncomputable section
namespace Lau.PfModelCuts
open Matrix

variable {ι κ σ : Type} [DecidableEq ι] (e : κ ≃ σ × ι) (P : Sq ι)

def liftM (A B : Sq σ) : Sq κ :=
  fun i j => A (e i).1 (e j).1 * P (e i).2 (e j).2 +
    B (e i).1 (e j).1 * (1-P) (e i).2 (e j).2

theorem addM (A B C D : Sq σ) :
    liftM e P A B + liftM e P C D = liftM e P (A+C) (B+D) := by
  ext; simp only [liftM, Matrix.add_apply]; ring

theorem subM (A B C D : Sq σ) :
    liftM e P A B - liftM e P C D = liftM e P (A-C) (B-D) := by
  ext; simp only [liftM, Matrix.sub_apply]; ring

theorem negM (A B : Sq σ) : -liftM e P A B = liftM e P (-A) (-B) := by
  ext; simp only [liftM, Matrix.neg_apply]; ring

theorem scaleM (a : ℂ) (A B : Sq σ) : a • liftM e P A B = liftM e P (a • A) (a • B) := by
  ext; simp only [liftM, Matrix.smul_apply, smul_eq_mul]; ring

theorem adjM (hp : Pᴴ = P) (A B : Sq σ) :
    (liftM e P A B)ᴴ = liftM e P Aᴴ Bᴴ := by
  have h (i j) : star (P j i) = P i j := congrArg (fun Q : Sq ι => Q i j) hp
  have h' (i j) : star ((1-P) j i) = (1-P) i j :=
    congrArg (fun Q : Sq ι => Q i j) (show (1-P)ᴴ = 1-P by simp [hp])
  ext i j
  simp only [liftM, conjTranspose_apply, star_add, star_mul, h, h']
  ring

variable [DecidableEq κ] [DecidableEq σ]

theorem oneM : liftM e P 1 1 = 1 := by
  ext i j
  simp only [liftM, one_apply, Matrix.sub_apply]
  by_cases h : (e i).1 = (e j).1
  · have he : (e i).2 = (e j).2 ↔ i = j := by
      rw [← e.injective.eq_iff, Prod.ext_iff, and_iff_right h]
    simp [h, he]
  · have hn : i ≠ j := fun hi => h (by rw [hi])
    simp [h,hn]

variable [Fintype ι] [Fintype σ] [Fintype κ]

omit [DecidableEq κ] [DecidableEq σ] in
theorem mulM (hs : P * P = P) (A B C D : Sq σ) :
    liftM e P A B * liftM e P C D = liftM e P (A*C) (B*D) := by
  let Q := 1-P
  have hq : Q * Q = Q := by simp [Q, sub_mul, mul_sub, hs]
  have hpq : P * Q = 0 := by simp [Q, mul_sub, hs]
  have hqp : Q * P = 0 := by simp [Q, sub_mul, hs]
  ext i j
  rw [mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [liftM, e.apply_symm_apply, mul_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  let x := (e i).2
  let y := (e j).2
  let a := A (e i).1 k
  let b := B (e i).1 k
  let c := C k (e j).1
  let d := D k (e j).1
  calc
    _ = a*c * (P*P) x y + b*d * (Q*Q) x y + a*d * (P*Q) x y + b*c * (Q*P) x y := by
      simp only [mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      unfold a b c d Q x y
      ring
    _ = _ := by rw [hs,hq,hpq,hqp]; simp [a,b,c,d,x,y,Q]

theorem unitM (hs : P * P = P) {A B : Sq σ} (ha : IsUnit A) (hb : IsUnit B) :
    IsUnit (liftM e P A B) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  refine ⟨⟨liftM e P (↑u) (↑v), liftM e P (↑u⁻¹) (↑v⁻¹), ?_, ?_⟩, rfl⟩ <;>
    (rw [mulM e P hs]; simp [oneM])

end Lau.PfModelCuts
end
end

section
noncomputable section
namespace Lau.PfModelCuts
open Matrix

variable {ι κ σ : Type} [DecidableEq ι]

def pairEquiv (ι : Type) : (ι ⊕ ι) ≃ Pair × ι where
  toFun := Sum.elim (fun i => (Sum.inl 0,i)) (fun i => (Sum.inr 0,i))
  invFun x := Sum.elim (fun _ => Sum.inl x.2) (fun _ => Sum.inr x.2) x.1
  left_inv i := by cases i <;> rfl
  right_inv := by
    rintro ⟨(i|i),j⟩ <;> rw [Subsingleton.elim i 0] <;> rfl

def winEquiv (b : ℕ) (ι : Type) : Win b (ι ⊕ ι) ≃ Win b Pair × ι :=
  (Equiv.prodCongr (Equiv.refl (Fin b)) (pairEquiv ι)).trans (Equiv.prodAssoc _ _ _).symm

theorem modelEq (P : Sq ι) (hp : Pᴴ = P) (t w : Circle) :
    model t w P = liftM (pairEquiv ι) P (K t w) (K 1 w) := by
  have hz : entryK 1 w = 0 := by simp [entryK]
  ext (i|i) (j|j) <;>
    simp [model, K, liftM, pairEquiv, conjTranspose_smul, hp, hz] <;> ring

theorem bandK (M : Models) (t : Circle) : Supported (-1) 1 (K t) := by
  have h := M.two.2.1 (fun _ => t⁻¹)
  have e : slice K2 (fun _ => t⁻¹) = K t := by
    funext w
    change K (t⁻¹)⁻¹ w = _
    rw [inv_inv]
  rw [e] at h
  exact h

theorem coeffM (F : Fourier) (M : Models) (P : Sq ι) (hp : Pᴴ = P) (t : Circle) (k : ℤ) :
    coeff (fun w => model t w P) k =
      liftM (pairEquiv ι) P (coeff (K t) k) (coeff (K 1) k) := by
  obtain ⟨a,ha⟩ := bandK M t
  obtain ⟨c,hc⟩ := bandK M 1
  let d := fun i => liftM (pairEquiv ι) P (a i) (c i)
  have hd (w : Circle) : model t w P =
      ∑ i ∈ Finset.Icc (-1 : ℤ) 1, (w : ℂ)^i • d i := by
    rw [modelEq P hp, ha, hc, show Finset.Icc (-1 : ℤ) 1 = {-1,0,1} by decide]
    simp only [Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0,1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0:ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
      d, scaleM, addM]
  rw [funext hd, funext ha, funext hc, F.extract, F.extract, F.extract]
  split
  · rfl
  · ext; simp [liftM]

theorem windowM (F : Fourier) (M : Models) (P : Sq ι) (hp : Pᴴ = P) (t : Circle)
    {b : ℕ} (r s : Fin b → ℤ) :
    window r s (fun w => model t w P) =
      liftM (winEquiv b ι) P (window r s (K t)) (window r s (K 1)) := by
  ext i j
  unfold window
  rw [coeffM F M P hp]
  rfl

variable [Fintype ι]

theorem invK (M : Models) (t : Circle) : inverse (K t) = K t :=
  funext fun w => inv_eq_left_inv (M.scalar.2 t w).2

theorem invModel (M : Models) (P : Sq ι) (hp : Pᴴ = P) (hs : P * P = P) (t : Circle) :
    inverse (fun w => model t w P) = fun w => model t w P := by
  funext w
  apply inv_eq_left_inv
  dsimp only
  rw [modelEq P hp, mulM _ P hs, (M.scalar.2 t w).2, (M.scalar.2 1 w).2, oneM]

theorem cutEq (F : Fourier) (M : Models) (P : Sq ι) (hp : Pᴴ = P) (hs : P * P = P)
    (t : Circle) (b : ℕ) :
    evenC b (fun w => model t w P) =
      liftM (winEquiv b ι) P (evenC b (K t)) (evenC b (K 1)) := by
  simp only [evenC, evenA, evenD, evenS, invModel M P hp hs, invK M, mp, mm, pp,
    windowM F M P hp, adjM _ P hp, mulM _ P hs, negM, scaleM, addM]
  rw [← oneM (winEquiv b ι) P, subM, subM, scaleM]

end Lau.PfModelCuts
end
end

section
noncomputable section
namespace Lau.PfModelCuts
open Matrix
variable {ι κ σ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq σ]
  (e : κ ≃ σ × ι) (p : σ)

def chooseRow (p : σ) (ι : Type) : ι ≃ {x : σ × ι // x.1 = p} where
  toFun i := ⟨(p,i), rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext x.2.symm rfl)

omit [DecidableEq ι] [DecidableEq κ] in
theorem order [Fintype σ] [Fintype ι] :
    ∃ (n : ℕ) (d : (ι ⊕ Fin n) ≃ κ),
      (∀ i, e (d (.inl i)) = (p,i)) ∧ (∀ j, (e (d (.inr j))).1 ≠ p) := by
  let R := {x : σ × ι // ¬ x.1 = p}
  let f := Equiv.sumCongr (chooseRow p ι) (Fintype.equivFin R).symm
  refine ⟨_, (f.trans (Equiv.sumCompl (fun x : σ × ι => x.1 = p))).trans e.symm, ?_, ?_⟩
  · intro i
    rw [Equiv.trans_apply, e.apply_symm_apply]
    rfl
  · intro j
    rw [Equiv.trans_apply, e.apply_symm_apply]
    exact ((Fintype.equivFin R).symm j).2

theorem other (P : Sq ι) (z : ℂ) (i j : κ) (h : (e i).1 ≠ p ∨ (e j).1 ≠ p) :
    liftM e P (diagonal fun k => if k = p then z else 1) 1 i j = (1 : Sq κ) i j := by
  have ha : (diagonal (fun k => if k = p then z else (1:ℂ))) (e i).1 (e j).1 =
      (1 : Sq σ) (e i).1 (e j).1 := by
    simp only [diagonal_apply, one_apply]
    split
    · next he =>
        have : (e i).1 ≠ p := h.elim id fun hn => he.symm ▸ hn
        simp [this]
    · rfl
  have hb := congrArg (fun A : Sq κ => A i j) (oneM e P)
  simpa only [liftM, ha] using hb

theorem reorder {n : ℕ} (d : (ι ⊕ Fin n) ≃ κ)
    (hl : ∀ i, e (d (.inl i)) = (p,i)) (hr : ∀ j, (e (d (.inr j))).1 ≠ p)
    (P : Sq ι) (z : ℂ) :
    liftM e P (diagonal fun k => if k = p then z else 1) 1 =
      (diagSum (z • P + (1-P)) (1 : Sq (Fin n))).submatrix d.symm d.symm := by
  ext i j
  obtain ⟨i,rfl⟩ := d.surjective i
  obtain ⟨j,rfl⟩ := d.surjective j
  rw [submatrix_apply, d.symm_apply_apply, d.symm_apply_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j => unfold liftM; rw [hl i, hl j]; simp [diagSum]
    | inr j =>
      rw [other e p P z _ _ (.inr (hr j))]
      simp [diagSum, one_apply]
  | inr i =>
    rw [other e p P z _ _ (.inl (hr i))]
    cases j <;> simp [diagSum, one_apply]

end Lau.PfModelCuts
end
end

section
noncomputable section
namespace Lau.PfModelCuts
open Matrix

variable {ι X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] {b : ℕ}

def pick (hb : 1 ≤ b) : Win b Pair := (⟨0,hb⟩, Sum.inl 0)

theorem picked (hb : 1 ≤ b) (t : Circle) :
    selected b t = diagonal (fun i => if i = pick hb then star (t : ℂ) else 1) := by
  unfold selected
  congr 1
  funext i
  simp [pick, Prod.ext_iff, Fin.ext_iff]

theorem selOne : selected b 1 = 1 := by
  ext i j
  simp [selected, diagonal_apply, one_apply]

omit [Fintype ι] in
theorem contLift {κ σ : Type} (e : κ ≃ σ × ι)
    {P : X → Sq ι} {A B : X → Sq σ} (hp : Continuous P) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => liftM e (P x) (A x) (B x)) := by
  apply continuous_matrix
  intro i j
  unfold liftM
  simp only [Matrix.sub_apply]
  exact ((ha.matrix_elem _ _).mul (hp.matrix_elem _ _)).add
    ((hb.matrix_elem _ _).mul (continuous_const.sub (hp.matrix_elem _ _)))

theorem lift (F : Fourier) (M : Models) (S : ScalarPath)
    (t : X → Circle) (P : X → Sq ι) (hb : 1 ≤ b) (ht : Continuous t) (hp : Continuous P)
    (hs : ∀ x, (P x).IsHermitian ∧ P x * P x = P x) :
    ∃ (n : ℕ) (d : (ι ⊕ Fin n) ≃ Win b (ι ⊕ ι)) (p : unitInterval × X → Sq (Win b (ι ⊕ ι))),
      Connects .odd (fun x => evenC b (fun w => model (t x) w (P x)))
        (renameF d (plusF (fun x => star (t x : ℂ) • P x + (1 - P x))
          (fun _ => (1 : Sq (Fin n))))) p := by
  obtain ⟨q, ⟨hq,uq⟩, q0,q1⟩ := S hb
  let e := winEquiv b ι
  obtain ⟨n,d,hl,hr⟩ := order e (pick hb)
  let p := fun x : unitInterval × X => liftM e (P x.2) (q (x.1,t x.2)) (q (x.1,1))
  refine ⟨n,d,p,⟨?_,fun x => ⟨?_,by simp⟩⟩, fun x => ?_, fun x => ?_⟩
  · exact contLift e (hp.comp continuous_snd)
      (hq.comp (continuous_fst.prodMk (ht.comp continuous_snd)))
      (hq.comp (continuous_fst.prodMk continuous_const))
  · exact unitM e _ (hs x.2).2 (uq (x.1,t x.2)).1 (uq (x.1,1)).1
  · simp only [p, q0]
    exact (cutEq F M _ (hs x).1.eq (hs x).2 (t x) b).symm
  · simp only [p, q1, selOne, picked hb (t x), renameF, plusF]
    exact reorder e (pick hb) d hl hr (P x) (star (t x : ℂ))

theorem forget (A : Paths) {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : X → Sq κ} {g : X → Sq ι} {n : ℕ} {d : (ι ⊕ Fin n) ≃ κ} {p}
    (h : Connects .odd f (renameF d (plusF g (fun _ => (1 : Sq (Fin n))))) p) :
    Stable .odd f g := by
  have ha := A.ofPath h
  have hr := A.perm d.symm (A.endpoints ha).2
  have he : renameF d.symm (renameF d (plusF g (fun _ => (1 : Sq (Fin n))))) =
      plusF g (fun _ => (1 : Sq (Fin n))) := by
    funext x
    ext i j
    simp [renameF]
  rw [he] at hr
  exact A.trans (A.trans ha hr) (A.discard (A.parts (A.endpoints hr).2).1 ⟨isUnit_one, by simp⟩)

theorem cancel (z : Circle) : star (↑(z⁻¹) : ℂ) = (z : ℂ) := by
  rw [Circle.coe_inv_eq_conj, Complex.star_def, starRingEnd_self_apply]

theorem four (A : Paths) (F : Fourier) (M : Models) (S : ScalarPath)
    (hb : 1 ≤ b) : Stable .odd (evenCut b K4) (roll P2) := by
  let P := fun z : Torus 3 => P2 (fun i => z i.castSucc)
  have hp : Continuous P := M.two.2.2.2.1.comp
    (show Continuous (fun z : Torus 3 => fun i : Fin 2 => z i.castSucc) by fun_prop)
  obtain ⟨n,d,p,h⟩ := lift F M S (fun z : Torus 3 => (z 2)⁻¹) P hb
    (by fun_prop) hp (fun _ => M.two.2.2.2.2.1 _)
  have he (z : Torus 3) (w : Circle) : slice K4 z w = model (z 2)⁻¹ w (P z) := by
    have hr : (fun i => append z w (Fin.castLE (by decide : 2 ≤ 4) i)) =
        fun i : Fin 2 => z i.castSucc := by
      funext i
      change append z w i.castSucc.castSucc = _
      unfold append; rw [Fin.snoc_castSucc]
    unfold slice K4
    rw [hr]
    rfl
  simp only [cancel] at h
  unfold evenCut
  simp_rw [show ∀ z, slice K4 z = fun w => model (z 2)⁻¹ w (P z) from fun z => funext (he z)]
  exact forget A h

theorem two (A : Paths) (F : Fourier) (M : Models) (S : ScalarPath)
    (hb : 1 ≤ b) : Stable .odd (evenCut b K2) zOne := by
  obtain ⟨n,d,p,h⟩ := lift F M S (fun z : Torus 1 => (z 0)⁻¹)
    (fun _ => (1 : Sq (Fin 1))) hb (by fun_prop) continuous_const (by simp [IsHermitian])
  have he : (fun z : Torus 1 => star (↑((z 0)⁻¹) : ℂ) • (1 : Sq (Fin 1)) + (1-1)) = zOne := by
    funext z
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [cancel]; simp [zOne]
  rw [he] at h
  exact forget A h

theorem main : Paths → Fourier → EvenCore → Models → ScalarPath → ModelCuts := by
  intro A F _ M S
  exact ⟨lift F M S, four A F M S, two A F M S⟩

end Lau.PfModelCuts
end
end

section
namespace Lau.Split
open Module LinearMap Function

variable {R F P U T : Type} [CommRing R]
  [AddCommGroup F] [Module R F] [AddCommGroup P] [Module R P]
  [AddCommGroup U] [Module R U] [AddCommGroup T] [Module R T]

theorem splitSeq [Projective R U] (i : F →ₗ[R] P) (p : P →ₗ[R] U)
    (hi : Injective i) (hp : Surjective p) (h : Exact i p) :
    Nonempty (P ≃ₗ[R] F × U) := by
  obtain ⟨s, hs⟩ := projective_lifting_property p LinearMap.id hp
  exact ⟨(h.splitSurjectiveEquiv hi ⟨s, hs⟩).val⟩

theorem compareSeq [Projective R P] [Projective R U]
    (S : Submodule R P) (i : U →ₗ[R] U) (q : U →ₗ[R] P ⧸ S)
    (hi : Injective i) (hq : Surjective q) (h : Exact i q) :
    Nonempty ((P × U) ≃ₗ[R] S × U) := by
  let K := ker (S.mkQ.comp (fst R P U) - q.comp (snd R P U))
  have hk (x : P × U) : x ∈ K ↔ S.mkQ x.1 = q x.2 := by
    change S.mkQ x.1 - q x.2 = 0 ↔ _
    exact sub_eq_zero
  let a : S →ₗ[R] K := (inl R P U ∘ₗ S.subtype).codRestrict K fun x =>
    (hk _).mpr (by simp)
  let b : U →ₗ[R] K := (inr R P U ∘ₗ i).codRestrict K fun x =>
    (hk _).mpr (by change S.mkQ 0 = q (i x); rw [map_zero]; exact ((h _).mpr ⟨x,rfl⟩).symm)
  let p := (fst R P U).comp K.subtype
  let u := (snd R P U).comp K.subtype
  have ha : Injective a := fun _ _ e => Subtype.ext (congrArg p e)
  have hb : Injective b := fun _ _ e => hi (congrArg u e)
  have hp : Surjective p := by
    intro x
    obtain ⟨y, hy⟩ := hq (S.mkQ x)
    exact ⟨⟨(x,y), (hk _).mpr hy.symm⟩, rfl⟩
  have hu : Surjective u := by
    intro y
    obtain ⟨x, hx⟩ := S.mkQ_surjective (q y)
    exact ⟨⟨(x,y), (hk _).mpr hx⟩, rfl⟩
  have ea : Exact a u := by
    rintro ⟨⟨x,y⟩, he⟩
    change y = 0 ↔ _
    constructor
    · rintro rfl
      have hx : S.mkQ x = q 0 := (hk _).mp he
      rw [map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      exact ⟨⟨x,hx⟩, rfl⟩
    · rintro ⟨z, hz⟩
      exact (congrArg u hz).symm
  have eb : Exact b p := by
    rintro ⟨⟨x,y⟩, he⟩
    change x = 0 ↔ _
    constructor
    · rintro rfl
      have hy : S.mkQ 0 = q y := (hk _).mp he
      rw [map_zero] at hy
      obtain ⟨z, rfl⟩ := (h y).mp hy.symm
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact (congrArg p hz).symm
  obtain ⟨e⟩ := splitSeq a u ha hu ea
  obtain ⟨f⟩ := splitSeq b p hb hp eb
  exact ⟨(LinearEquiv.prodComm R P U).trans (f.symm.trans e)⟩

theorem stableSeq [Projective R P] [Projective R U] [Module.Finite R U]
    (S : Submodule R P) [Free R S] (i : U →ₗ[R] U) (q : U →ₗ[R] P ⧸ S)
    (hi : Injective i) (hq : Surjective q) (h : Exact i q) :
    IsStablyFree R P := by
  obtain ⟨e⟩ := compareSeq S i q hi hq h
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R U
  obtain ⟨f⟩ := splitSeq (ker p).subtype p Subtype.val_injective hp (exact_subtype_ker_map p)
  let g := f.trans (LinearEquiv.prodComm R _ _)
  let changePair (X : Type) [AddCommGroup X] [Module R X] :=
    ((LinearEquiv.refl R X).prodCongr g).trans (LinearEquiv.prodAssoc R _ _ _).symm
  let l := (changePair S).trans ((e.symm.prodCongr (LinearEquiv.refl R (ker p))).trans
    (changePair P).symm)
  have : Free R (P × (Fin n → R)) := Free.of_equiv l
  exact IsStablyFree.of_free_prod R P (Fin n → R)

end Lau.Split
end

section
namespace Lau.Split
open Module LinearMap Function TensorProduct AddMonoidAlgebra
noncomputable section

abbrev Loop (A : Type) [CommRing A] := AddMonoidAlgebra A ℤ

variable {A T : Type} [CommRing A] [AddCommGroup T] [Module A T]
  [Module (Loop A) T] [IsScalarTower A (Loop A) T]

def mode (A : Type) [CommRing A] (k : ℤ) : Loop A := single k 1

theorem modes (k l : ℤ) : mode A k * mode A l = mode A (k+l) := by
  simp [mode, single_mul_single, -LaurentPolynomial.single_eq_C_mul_T]

def delta (A T : Type) [CommRing A] [AddCommGroup T] [Module A T]
    [Module (Loop A) T] [IsScalarTower A (Loop A) T] :
    Module.End (Loop A) (Loop A ⊗[A] T) :=
  mode A 1 • LinearMap.id -
    ((mode A 1 • (LinearMap.id : T →ₗ[Loop A] T)).restrictScalars A).baseChange (Loop A)

theorem deltaPure (r : Loop A) (x : T) :
    delta A T (r ⊗ₜ[A] x) =
      (mode A 1 * r) ⊗ₜ[A] x - r ⊗ₜ[A] (mode A 1 • x) := by
  simp only [delta, LinearMap.sub_apply, LinearMap.smul_apply, id_apply, baseChange_tmul,
    coe_restrictScalars, smul_tmul', smul_eq_mul]

theorem deltaInj : Injective (delta A T) := by
  let e : Loop A ⊗[A] T ≃ₗ[A] ℤ →₀ T :=
    ((coeffLinearEquiv A : Loop A ≃ₗ[A] ℤ →₀ A).rTensor T).trans
      (finsuppScalarLeft A T ℤ)
  have ep (r : Loop A) (x : T) (k : ℤ) : e (r ⊗ₜ[A] x) k = r.coeff k • x := by
    simp [e]
  have ed (y : Loop A ⊗[A] T) (k : ℤ) :
      e (delta A T y) (1+k) = e y k - mode A 1 • e y (1+k) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb, smul_add]; abel
    | tmul r x =>
      rw [deltaPure, map_sub, Finsupp.sub_apply, ep, ep, ep, ep,
        show (mode A 1 * r).coeff (1+k) = r.coeff k by simp [mode, -LaurentPolynomial.single_eq_C_mul_T]]
      rw [← algebraMap_smul (Loop A) (r.coeff (1+k)) x, ← algebraMap_smul (Loop A) (r.coeff (1+k)) (mode A 1 • x), smul_comm]
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  apply e.injective
  rw [map_zero]
  by_contra hn
  have hs := Finsupp.support_nonempty_iff.mpr hn
  let k := (e y).support.max' hs
  have hz : e y (1+k) = 0 := Finsupp.notMem_support_iff.mp fun h =>
    (show k < 1+k by omega).not_ge (Finset.le_max' _ _ h)
  have h := ed y k
  rw [hy, map_zero, Finsupp.zero_apply, hz, smul_zero, sub_zero] at h
  exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ hs) h.symm

theorem deltaExact : Exact (delta A T)
    ((LinearMap.id : T →ₗ[A] T).liftBaseChange (Loop A)) := by
  let ev := (LinearMap.id : T →ₗ[A] T).liftBaseChange (Loop A)
  let q := (LinearMap.range (delta A T)).mkQ
  have step (k : ℤ) (x : T) :
      q (mode A (1+k) ⊗ₜ[A] x) = q (mode A k ⊗ₜ[A] (mode A 1 • x)) := by
    rw [← sub_eq_zero, ← map_sub, ← modes, ← deltaPure]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨_, rfl⟩
  have red (k : ℤ) (x : T) :
      q (mode A k ⊗ₜ[A] x) = q ((1 : Loop A) ⊗ₜ[A] (mode A k • x)) := by
    induction k using Int.induction_on generalizing x with
    | zero => rw [show mode A 0 = 1 from rfl, one_smul]
    | succ n ih =>
      rw [add_comm, step, ih, ← mul_smul, modes, add_comm]
    | pred n ih =>
      have h := step (-(n : ℤ) - 1) (mode A (-1) • x)
      rw [show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by omega, ← mul_smul, modes,
        show mode A (1 + -1) = 1 from rfl, one_smul] at h
      rw [← h, ih, ← mul_smul, modes, sub_eq_add_neg]
  have pure (r : Loop A) (x : T) :
      q (r ⊗ₜ[A] x) = q ((1 : Loop A) ⊗ₜ[A] (r • x)) := by
    induction r using AddMonoidAlgebra.induction_on with
    | of k => exact red k x
    | add a b ha hb => rw [add_tmul, map_add, ha, hb, add_smul, tmul_add, map_add]
    | smul a r ih =>
      rw [smul_tmul, IsScalarTower.smul_assoc, tmul_smul, tmul_smul, q.map_smul_of_tower, q.map_smul_of_tower]
      exact congrArg (a • ·) ih
  have allred (y : Loop A ⊗[A] T) : q y = q ((1 : Loop A) ⊗ₜ[A] ev y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, map_add, tmul_add, map_add]
    | tmul r x => exact pure r x
  apply LinearMap.exact_of_comp_of_mem_range
  · apply AlgebraTensorModule.ext
    intro r x
    rw [LinearMap.comp_apply, deltaPure, map_sub, liftBaseChange_tmul, liftBaseChange_tmul,
      id_apply, id_apply, mul_comm, mul_smul, sub_self, LinearMap.zero_apply]
  · intro y hy
    change ev y = 0 at hy
    have h := allred y
    rw [hy, tmul_zero, map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h

end
end Lau.Split
end

section
namespace Lau.Split
open Module LinearMap AddMonoidAlgebra

variable {A : Type} [CommRing A]

theorem reduceMode (g : Loop A) (V : Submodule A (Loop A))
    (hg : ∀ x, g * x ∈ V) (k i : ℤ) (hi : i ∈ g.coeff.support)
    (hu : IsUnit (g.coeff i))
    (h : ∀ j ∈ g.coeff.support, j ≠ i → mode A (j + (k-i)) ∈ V) :
    mode A k ∈ V := by
  have he : (∑ j ∈ g.coeff.support, g.coeff j • mode A (j + (k-i))) ∈ V := by
    have eq : (∑ j ∈ g.coeff.support, g.coeff j • mode A j) = g := by
      simpa [Finsupp.sum, mode, -LaurentPolynomial.single_eq_C_mul_T] using sum_coeff_single g
    have t := hg (mode A (k-i))
    rw [← eq, Finset.sum_mul] at t
    simpa only [smul_mul_assoc, modes] using t
  rw [← Finset.add_sum_erase _ _ hi, show i + (k-i) = k by omega] at he
  apply (V.smul_mem_iff_of_isUnit hu).mp
  have rest : (∑ j ∈ g.coeff.support.erase i, g.coeff j • mode A (j + (k-i))) ∈ V :=
    V.sum_mem fun j hj => V.smul_mem _ (h _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  simpa using V.sub_mem he rest

theorem spanWindow (g : Loop A) (V : Submodule A (Loop A)) (l h : ℤ)
    (hl : l ∈ g.coeff.support) (hh : h ∈ g.coeff.support)
    (hb : ∀ j ∈ g.coeff.support, l ≤ j ∧ j ≤ h)
    (hu : ∀ j ∈ g.coeff.support, IsUnit (g.coeff j))
    (hg : ∀ x, g * x ∈ V) (hw : ∀ k, l ≤ k → k < h → mode A k ∈ V) :
    ∀ x, x ∈ V := by
  have allm (k : ℤ) : mode A k ∈ V := by
    suffices ∀ n : ℕ, ∀ z : ℤ, (l-z).toNat + (z+1-h).toNat = n → mode A z ∈ V from
      this _ k rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hz
      by_cases a : z < l
      · apply reduceMode g V hg z l hl (hu l hl)
        intro j hj hn
        have := hb j hj
        exact ih _ (by omega : (l-(j+(z-l))).toNat + (j+(z-l)+1-h).toNat < n) _ rfl
      by_cases b : z < h
      · exact hw z (le_of_not_gt a) b
      apply reduceMode g V hg z h hh (hu h hh)
      intro j hj hn
      have := hb j hj
      exact ih _ (by omega : (l-(j+(z-h))).toNat + (j+(z-h)+1-h).toNat < n) _ rfl
  intro x
  induction x using AddMonoidAlgebra.induction_on with
  | of k => exact allm k
  | add _ _ ha hb => exact V.add_mem ha hb
  | smul a _ ha => exact V.smul_mem a ha

theorem edgeCoeff (g x : Loop A) (i k : ℤ) (hi : i ∈ g.coeff.support)
    (hk : k ∈ x.coeff.support) (hu : IsUnit (g.coeff i))
    (h : ∀ j ∈ g.coeff.support, ∀ m ∈ x.coeff.support, j + m = i + k → j = i) :
    (g * x).coeff (i+k) ≠ 0 := by
  rw [coeff_mul, Finsupp.sum, Finset.sum_eq_single_of_mem i hi]
  · simp only [add_right_inj, Finsupp.sum, Finset.sum_ite_eq', if_pos hk]
    exact fun he => Finsupp.mem_support_iff.mp hk (hu.mul_right_eq_zero.mp he)
  · intro j hj hn
    exact Finset.sum_eq_zero fun m hm => if_neg fun e => hn (h j hj m hm e)

theorem outsideWindow (g x : Loop A) (l h : ℤ)
    (hl : l ∈ g.coeff.support) (hh : h ∈ g.coeff.support)
    (hb : ∀ j ∈ g.coeff.support, l ≤ j ∧ j ≤ h)
    (hu : ∀ j ∈ g.coeff.support, IsUnit (g.coeff j))
    (hx : g*x ∈ supported A A (Set.Ico l h)) : x = 0 := by
  by_contra hn
  have hs := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hn)
  let a := x.coeff.support.min' hs
  let b := x.coeff.support.max' hs
  have ha : a ∈ x.coeff.support := Finset.min'_mem _ hs
  have hb' : b ∈ x.coeff.support := Finset.max'_mem _ hs
  have lo := edgeCoeff g x l a hl ha (hu l hl) fun j hj m hm e => by
    have := hb j hj
    have : a ≤ m := Finset.min'_le _ _ hm
    omega
  have up := edgeCoeff g x h b hh hb' (hu h hh) fun j hj m hm e => by
    have := hb j hj
    have : m ≤ b := Finset.le_max' _ _ hm
    omega
  have ha' : l ≤ l+a := (Set.mem_Ico.mp (mem_supported.mp hx (Finsupp.mem_support_iff.mpr lo))).1
  have hb'' : h+b < h := (Set.mem_Ico.mp (mem_supported.mp hx (Finsupp.mem_support_iff.mpr up))).2
  have : a ≤ b := Finset.le_max' _ _ ha
  omega

theorem division (g : Loop A) (hg : g ≠ 0)
    (hu : ∀ j ∈ g.coeff.support, IsUnit (g.coeff j)) :
    ∃ (W : Submodule A (Loop A)), Module.Finite A W ∧ Free A W ∧
      ∃ e : (Loop A × W) ≃ₗ[A] Loop A, ∀ x, e (x,0) = g*x := by
  have hs := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hg)
  let l := g.coeff.support.min' hs
  let h := g.coeff.support.max' hs
  have hl : l ∈ g.coeff.support := Finset.min'_mem _ hs
  have hh : h ∈ g.coeff.support := Finset.max'_mem _ hs
  have hb (j) (hj : j ∈ g.coeff.support) : l ≤ j ∧ j ≤ h :=
    ⟨Finset.min'_le _ _ hj, Finset.le_max' _ _ hj⟩
  let W := supported A A (Set.Ico l h)
  let w : W ≃ₗ[A] (Set.Ico l h →₀ A) := supportedEquivFinsupp _
  refine ⟨W, Module.Finite.equiv w.symm, Free.of_equiv w.symm, ?_⟩
  let p := (LinearMap.mul A (Loop A) g).coprod W.subtype
  have hp (x : Loop A) (y : W) : p (x,y) = g*x + y.val := rfl
  have inj : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ hy
    rw [hp, add_eq_zero_iff_eq_neg] at hy
    have hx := outsideWindow g x l h hl hh hb hu (hy.symm ▸ W.neg_mem y.property)
    subst x
    simp at hy
    exact Prod.ext rfl hy
  have sur : Function.Surjective p := by
    apply spanWindow g (LinearMap.range p) l h hl hh hb hu
    · intro x
      exact ⟨(x,0), by simp [hp]⟩
    · intro k a b
      have hk : mode A k ∈ W := by
        apply mem_supported'.mpr
        intro j hj
        have : k ≠ j := fun e => hj (e ▸ Set.mem_Ico.mpr ⟨a,b⟩)
        simp [mode, this]
      exact ⟨(0,⟨_,hk⟩), by simp [hp]⟩
  exact ⟨LinearEquiv.ofBijective p ⟨inj,sur⟩, fun x => by change p (x,0) = _; simp [hp]⟩

end Lau.Split
end

section
namespace Lau.Split
open Module LinearMap Function TensorProduct

variable {A P : Type} [CommRing A] [AddCommGroup P] [Module (Loop A) P]
  [Module A P] [IsScalarTower A (Loop A) P]
  [Module.Finite (Loop A) P] [Projective (Loop A) P]

theorem divProjective (g : Loop A) (hg : g ≠ 0)
    (hu : ∀ j ∈ g.coeff.support, IsUnit (g.coeff j)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module A V) (_ : Module.Finite A V)
      (_ : Free A V) (q : P →ₗ[A] P) (a : P →ₗ[A] V) (b : V →ₗ[A] P),
      (∀ x, q (g • x) = x) ∧ (∀ x, a (g • x) = 0) ∧
      ∀ x, g • q x + b (a x) = x := by
  obtain ⟨W, hW, hW', e, he⟩ := division g hg hu
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' (Loop A) P
  obtain ⟨s,hs⟩ := projective_lifting_property p LinearMap.id hp
  have ps (x : P) : p (s x) = x := LinearMap.congr_fun hs x
  let u := (fst A (Loop A) W).comp e.symm.toLinearMap
  let v := (snd A (Loop A) W).comp e.symm.toLinearMap
  let w := e.toLinearMap.comp (inr A (Loop A) W)
  have split (x : Loop A) : g * u x + w (v x) = x := by
    rw [← he]
    change e ((e.symm x).1,0) + e (0,(e.symm x).2) = x
    rw [← map_add]
    simp
  have back (x : Loop A) : e.symm (g*x) = (x,0) := by rw [← he, e.symm_apply_apply]
  let U : (Fin n → Loop A) →ₗ[A] Fin n → Loop A := piMap fun _ => u
  let V : (Fin n → Loop A) →ₗ[A] Fin n → W := piMap fun _ => v
  let B : (Fin n → W) →ₗ[A] Fin n → Loop A := piMap fun _ => w
  refine ⟨Fin n → W, inferInstance, inferInstance, inferInstance, inferInstance,
    (p.restrictScalars A).comp (U.comp (s.restrictScalars A)),
    V.comp (s.restrictScalars A), (p.restrictScalars A).comp B, ?_, ?_, ?_⟩
  · intro x
    change p (U (s (g • x))) = x
    rw [map_smul, show U (g • s x) = s x from funext fun i => congrArg Prod.fst (back (s x i)), ps]
  · intro x
    change V (s (g • x)) = 0
    rw [map_smul]
    exact funext fun i => congrArg Prod.snd (back (s x i))
  · intro x
    change g • p (U (s x)) + p (B (V (s x))) = x
    rw [← map_smul, ← map_add, show g • U (s x) + B (V (s x)) = s x from
      funext fun i => split (s x i), ps]

theorem quotientProj (g : Loop A) (hg : g ≠ 0)
    (hu : ∀ j ∈ g.coeff.support, IsUnit (g.coeff j))
    (S : Submodule (Loop A) P) [Module.Finite (Loop A) S] [Free (Loop A) S]
    (hs : ∀ x : P, g • x ∈ S) :
    Module.Finite A (P ⧸ S) ∧ Projective A (P ⧸ S) := by
  obtain ⟨_,_,_,_,_,q,_,_,hq,_,_⟩ := divProjective (P := P) g hg hu
  obtain ⟨V,_,_,_,_,u,a,b,_,ha,hb⟩ := divProjective (P := S) g hg hu
  let m : P →ₗ[A] S := ((g • (LinearMap.id : P →ₗ[Loop A] P)).codRestrict S hs).restrictScalars A
  let i : (P ⧸ S) →ₗ[A] V := (S.restrictScalars A).liftQ (a.comp m) (by
    intro x hx
    exact ha ⟨x,hx⟩)
  let p := (S.mkQ.restrictScalars A).comp (q.comp ((S.subtype.restrictScalars A).comp b))
  have pi' (x : P ⧸ S) : p (i x) = x := by
    obtain ⟨x,rfl⟩ := S.mkQ_surjective x
    change S.mkQ (q (b (a (m x))).val) = S.mkQ x
    have e := congrArg S.subtype (hb (m x))
    change g • (u (m x)).val + (b (a (m x))).val = g • x at e
    have t := congrArg q e
    rw [map_add, hq, hq] at t
    have z := congrArg S.mkQ t
    rw [map_add, show S.mkQ (u (m x)).val = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr (u (m x)).property, zero_add] at z
    exact z
  exact ⟨Module.Finite.of_surjective p (fun x => ⟨i x, pi' x⟩),
    Projective.of_split i p (LinearMap.ext pi')⟩

omit [Module A P] [IsScalarTower A (Loop A) P] in
theorem stableLoop (g : Loop A) (hg : g ≠ 0)
    (hu : ∀ j ∈ g.coeff.support, IsUnit (g.coeff j))
    (S : Submodule (Loop A) P) [Module.Finite (Loop A) S] [Free (Loop A) S]
    (hs : ∀ x : P, g • x ∈ S) : IsStablyFree (Loop A) P := by
  let : Module A P := Module.compHom P (algebraMap A (Loop A))
  let : IsScalarTower A (Loop A) P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨h1,h2⟩ := quotientProj g hg hu S hs
  refine stableSeq S (delta A (P ⧸ S))
    ((LinearMap.id : (P ⧸ S) →ₗ[A] (P ⧸ S)).liftBaseChange (Loop A)) deltaInj ?_ deltaExact
  intro x
  exact ⟨1 ⊗ₜ[A] x, by rw [liftBaseChange_tmul, id_apply, one_smul]⟩

end Lau.Split
end

section
namespace Lau.Split
open OMA.S_mo_514693 AddMonoidAlgebra

variable {d : ℕ}

theorem avoid (X : Type) (s : Finset X) (a b : X → ℤ) :
    ∃ n : ℤ, ∀ x ∈ s, ∀ y ∈ s, a x + n*b x = a y + n*b y →
      a x = a y ∧ b x = b y := by
  let bad (x y : X) := {n : ℤ | b x ≠ b y ∧ a x + n*b x = a y + n*b y}
  have hf (x y : X) : (bad x y).Finite := by
    apply Set.Subsingleton.finite
    intro n hn m hm
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn.1)
    rw [mul_sub, mul_sub]
    have := hn.2
    have := hm.2
    omega
  have h : (⋃ x ∈ (s : Set X), ⋃ y ∈ (s : Set X), bad x y).Finite :=
    s.finite_toSet.biUnion fun x _ => s.finite_toSet.biUnion fun y _ => hf x y
  obtain ⟨n,hn⟩ := h.exists_notMem
  refine ⟨n, fun x hx y hy e => ?_⟩
  have he : b x = b y := by
    by_contra hne
    exact hn (Set.mem_biUnion hx (Set.mem_biUnion hy ⟨hne,e⟩))
  exact ⟨add_right_cancel (he ▸ e : a x + n*b y = a y + n*b y),he⟩

theorem shearWeights (s : Finset (Fin (d+1) → ℤ)) (I : Finset (Fin d)) :
    ∃ v : (Fin d → ℤ) →+ ℤ, ∀ x ∈ s, ∀ y ∈ s,
      x 0 + v (Fin.tail x) = y 0 + v (Fin.tail y) →
      x 0 = y 0 ∧ ∀ i ∈ I, x i.succ = y i.succ := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i I _ ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨n,hn⟩ := avoid _ s (fun x => x 0 + v (Fin.tail x)) (fun x => x i.succ)
    let u : (Fin d → ℤ) →+ ℤ :=
      { toFun := fun z => v z + n*z i
        map_zero' := by simp
        map_add' := by intro x y; simp [mul_add]; abel }
    refine ⟨u, fun x hx y hy e => ?_⟩
    change x 0 + (v (Fin.tail x) + n*x i.succ) = y 0 + (v (Fin.tail y) + n*y i.succ) at e
    rw [← add_assoc, ← add_assoc] at e
    obtain ⟨h,h'⟩ := hn x hx y hy e
    obtain ⟨h0,hI⟩ := hv x hx y hy h
    refine ⟨h0, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h'
    · exact hI j hj

theorem shear (s : Finset (Fin (d+1) → ℤ)) :
    ∃ e : (Fin (d+1) → ℤ) ≃+ ℤ × (Fin d → ℤ),
      ∀ x ∈ s, ∀ y ∈ s, (e x).1 = (e y).1 → x = y := by
  obtain ⟨v,hv⟩ := shearWeights s Finset.univ
  let u : (ℤ × (Fin d → ℤ)) ≃+ ℤ × (Fin d → ℤ) :=
    { toFun := fun z => (z.1 + v z.2, z.2)
      invFun := fun z => (z.1 - v z.2, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      map_add' := by intro x y; simp; abel }
  let c : (Fin (d+1) → ℤ) ≃+ ℤ × (Fin d → ℤ) :=
    { (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).symm with map_add' := fun _ _ => rfl }
  refine ⟨c.trans u, fun x hx y hy h => ?_⟩
  obtain ⟨h0,hI⟩ := hv x hx y hy h
  exact funext (Fin.cases h0 fun i => hI i (Finset.mem_univ _))

theorem shearRing (f : Laurent (d+1)) :
    ∃ e : Laurent (d+1) ≃+* AddMonoidAlgebra (Laurent d) ℤ,
      ∀ j ∈ (e f).coeff.support, IsUnit ((e f).coeff j) := by
  obtain ⟨c,hc⟩ := shear f.coeff.support
  let e : Laurent (d+1) ≃+* AddMonoidAlgebra (Laurent d) ℤ :=
    (mapDomainRingEquiv ℂ c).trans curryRingEquiv
  have he (x) (a : ℂ) :
      e (single x a) = single (c x).1 (single (c x).2 a) := by
    simp [e, -LaurentPolynomial.single_eq_C_mul_T]
    exact curryRingEquiv_single (c x).1 (c x).2 a
  have sum (j : ℤ) : (e f).coeff j = ∑ x ∈ f.coeff.support,
      if (c x).1 = j then single (c x).2 (f.coeff x) else 0 := by
    have h : e f = ∑ x ∈ f.coeff.support, e (single x (f.coeff x)) := by
      rw [← map_sum]
      exact congrArg e (sum_coeff_single f).symm
    rw [h]
    simp [he, Finsupp.single_apply, -LaurentPolynomial.single_eq_C_mul_T]
  refine ⟨e, fun j hj => ?_⟩
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ f.coeff.support, (c x).1 = j := by
    by_contra! h
    exact Finsupp.mem_support_iff.mp hj ((sum j).trans
      (Finset.sum_eq_zero fun y hy => if_neg (h y hy)))
  rw [sum, Finset.sum_eq_single_of_mem x hx, if_pos rfl]
  · refine isUnit_iff_exists_inv.mpr ⟨single (-(c x).2) (f.coeff x)⁻¹, ?_⟩
    rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ (Finsupp.mem_support_iff.mp hx)]
    rfl
  · intro y hy hn
    exact if_neg fun h => hn (hc y hy x hx h)

end Lau.Split
end

section
namespace Lau.Split
open Module OMA.S_mo_514693 Submodule

variable {R B P : Type} [CommRing R] [CommRing B] [AddCommGroup P] [Module R P]

theorem denominator [IsDomain R] [Module.Finite R P] :
    ∃ (S : Submodule R P) (_ : Module.Finite R S) (_ : Free R S) (f : R),
      f ≠ 0 ∧ ∀ x : P, f • x ∈ S := by
  classical
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := P)
  obtain ⟨I,hi,hm⟩ := exists_maximal_linearIndepOn R v
  let S := span R (Set.range (fun i : I => v i))
  let b : Basis I R S := Basis.span hi
  have h (i : Fin n) : ∃ a : R, a ≠ 0 ∧ a • v i ∈ S := by
    by_cases e : i ∈ I
    · exact ⟨1,one_ne_zero, by rw [one_smul]; exact subset_span ⟨⟨i,e⟩,rfl⟩⟩
    obtain ⟨a,ha,h⟩ := hm i e
    refine ⟨a,ha,?_⟩
    exact span_mono (by rintro _ ⟨j,hj,rfl⟩; exact ⟨⟨j,hj⟩,rfl⟩) h
  choose a ha hmem using h
  let f := ∏ i, a i
  refine ⟨S,Module.Finite.of_basis b,Free.of_basis b,f,Finset.prod_ne_zero_iff.mpr
    (fun i _ => ha i), ?_⟩
  let L := f • (LinearMap.id : P →ₗ[R] P)
  have le : span R (Set.range v) ≤ S.comap L := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f • v i ∈ S
    obtain ⟨c,hc⟩ : a i ∣ f := Finset.dvd_prod_of_mem a (Finset.mem_univ _)
    rw [hc, mul_comm, mul_smul]
    exact S.smul_mem _ (hmem i)
  rw [hv] at le
  exact fun x => le mem_top

local instance invPair {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) :
    RingHomInvPair (RingHomClass.toRingHom e) (RingHomClass.toRingHom e.symm) := RingHomInvPair.of_ringEquiv e

theorem stableTransfer {Q : Type} [AddCommGroup Q] [Module B Q]
    (e : R ≃+* B) (u : P ≃ₛₗ[RingHomClass.toRingHom e] Q)
    [IsStablyFree R P] : IsStablyFree B Q := by
  obtain ⟨N,_,_,_,_,h⟩ := IsStablyFree.exist_free_prod R P
  let : Module B N := Module.compHom N e.symm.toRingHom
  let v : N ≃ₛₗ[RingHomClass.toRingHom e] N :=
    { AddEquiv.refl N with
      map_smul' := by
        intro r n
        change r • n = e.symm (e r) • n
        rw [e.symm_apply_apply] }
  let w : (P × N) ≃ₛₗ[RingHomClass.toRingHom e] Q × N :=
    { u.toAddEquiv.prodCongr v.toAddEquiv with
      map_smul' := fun r x => Prod.ext (u.map_smulₛₗ r x.1) (v.map_smulₛₗ r x.2) }
  have : Free B N := Free.of_equiv v
  have : Module.Finite B N := Module.Finite.of_surjective v.toLinearMap v.surjective
  have : Free B (Q × N) := Free.of_equiv w
  exact IsStablyFree.of_free_prod B Q N

theorem stableChange {A : Type} [CommRing A] [Module.Finite R P] [Projective R P]
    (S : Submodule R P) [Module.Finite R S] [Free R S] (f : R) (hf : f ≠ 0)
    (hs : ∀ x : P, f • x ∈ S) (e : R ≃+* Loop A)
    (hu : ∀ j ∈ (e f).coeff.support, IsUnit ((e f).coeff j)) : IsStablyFree R P := by
  let : Module (Loop A) P := Module.compHom P e.symm.toRingHom
  let u : P ≃ₛₗ[RingHomClass.toRingHom e.symm] P :=
    { AddEquiv.refl P with map_smul' := fun _ _ => rfl }
  let D := S.map u.symm.toLinearMap
  have : Projective (Loop A) P := Projective.of_equiv u.symm
  have : Module.Finite (Loop A) P := Module.Finite.of_surjective u.symm.toLinearMap u.symm.surjective
  have : Free (Loop A) D := Free.of_equiv (u.symm.submoduleMap S)
  have : Module.Finite (Loop A) D := Module.Finite.of_surjective
    (u.symm.submoduleMap S).toLinearMap (u.symm.submoduleMap S).surjective
  have : IsStablyFree (Loop A) P := by
    apply stableLoop (e f) (map_ne_zero_iff e e.injective |>.mpr hf) hu D
    intro x
    refine ⟨f • x, hs x, ?_⟩
    change f • x = e.symm (e f) • x
    rw [e.symm_apply_apply]
  exact stableTransfer e.symm u

theorem stable (d : ℕ) (M : Type) [AddCommGroup M] [Module (Laurent d) M]
    [Module.Finite (Laurent d) M] [Projective (Laurent d) M] :
    IsStablyFree (Laurent d) M := by
  cases d with
  | zero =>
    let e : Laurent 0 ≃+* ℂ := AddMonoidAlgebra.uniqueRingEquiv _
    let : Module ℂ M := Module.compHom M e.symm.toRingHom
    let u : M ≃ₛₗ[RingHomClass.toRingHom e.symm] M :=
      { AddEquiv.refl M with map_smul' := fun _ _ => rfl }
    have : Free (Laurent 0) M := Free.of_equiv u
    infer_instance
  | succ d =>
    obtain ⟨S,_,_,f,hf,hs⟩ := denominator (R := Laurent (d+1)) (P := M)
    obtain ⟨e,hu⟩ := shearRing f
    exact stableChange S f hf hs e hu

end Lau.Split
end

section
namespace Lau.Split
open OMA.S_mo_514693 Module LinearMap

theorem stableBasis (R P : Type) [CommRing R] [Nontrivial R] [AddCommGroup P] [Module R P]
    [Module.Finite R P] [IsStablyFree R P] :
    ∃ k m : ℕ, Nonempty ((P × (Fin k → R)) ≃ₗ[R] Fin m → R) := by
  obtain ⟨N,_,_,_,_,_⟩ := IsStablyFree.exist_free_prod R P
  let b := (Module.finBasis R N).equivFun
  let c := (Module.finBasis R (P × N)).equivFun
  exact ⟨_,_,⟨((LinearEquiv.refl R P).prodCongr b.symm).trans c⟩⟩

theorem present {R : Type} [CommRing R] {n k m : ℕ}
    (E : Matrix (Fin n) (Fin n) R)
    (h : ∀ x : LinearMap.range E.toLin', E.toLin' x.val = x.val)
    (c : (LinearMap.range E.toLin' × (Fin k → R)) ≃ₗ[R] Fin m → R) :
    ∃ (Z : Matrix (Fin n ⊕ Fin k) (Fin m) R) (L : Matrix (Fin m) (Fin n ⊕ Fin k) R),
      Z * L = Matrix.fromBlocks E 0 0 1 ∧ L * Z = 1 := by
  let b := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin k) R R
  let i := (LinearMap.range E.toLin').subtype.prodMap (LinearMap.id : (Fin k → R) →ₗ[R] _)
  let p := E.toLin'.rangeRestrict.prodMap (LinearMap.id : (Fin k → R) →ₗ[R] _)
  have pi' (x) : p (i x) = x := Prod.ext (Subtype.ext (h x.1)) rfl
  let Z := b.symm.toLinearMap.comp (i.comp c.symm.toLinearMap)
  let L := c.toLinearMap.comp (p.comp b.toLinearMap)
  refine ⟨Z.toMatrix', L.toMatrix', ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change b.symm (i (c.symm (c (p (b x))))) = _
    rw [c.symm_apply_apply, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add]
    funext j
    cases j <;> rfl
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    apply LinearMap.ext
    intro x
    change c (p (b (b.symm (i (c.symm x))))) = x
    rw [b.apply_symm_apply, pi', c.apply_symm_apply]

theorem splitting (d n : ℕ) (E : Matrix (Fin n) (Fin n) (Laurent d)) (hE : E * E = E) :
    ∃ (k m : ℕ) (Z : Matrix (Fin n ⊕ Fin k) (Fin m) (Laurent d))
      (L : Matrix (Fin m) (Fin n ⊕ Fin k) (Laurent d)),
      Z * L = Matrix.fromBlocks E 0 0 1 ∧ L * Z = 1 := by
  have h (x : LinearMap.range E.toLin') : E.toLin' x.val = x.val := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy, ← Matrix.toLin'_mul_apply, hE]
  have : Projective (Laurent d) (LinearMap.range E.toLin') :=
    Projective.of_split (LinearMap.range E.toLin').subtype E.toLin'.rangeRestrict
      (LinearMap.ext fun x => Subtype.ext (h x))
  have := stable d (LinearMap.range E.toLin')
  obtain ⟨k,m,⟨c⟩⟩ := stableBasis (Laurent d) (LinearMap.range E.toLin')
  exact ⟨k,m,present E h c⟩

end Lau.Split
end

section
noncomputable section
namespace Lau.Neg
open Matrix

variable {ι κ : Type} {b : ℕ}

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def Strict (R : Matrix ι κ ℂ) := ∀ x, x ≠ 0 → energy (R *ᵥ x) < energy x

def iso (G : Sq (ι ⊕ κ)) := Gᴴ * signature ι κ * G = signature ι κ

theorem sig_sq : (signature ι κ : Sq _) * signature ι κ = 1 := by
  simp [signature, diagSum, fromBlocks_multiply, fromBlocks_one]

theorem iso.left {G : Sq (ι ⊕ κ)} (h : iso G) :
    signature ι κ * Gᴴ * signature ι κ * G = 1 := by
  unfold iso at h
  simp only [mul_assoc] at h ⊢
  rw [h, sig_sq]

theorem iso.unit {G : Sq (ι ⊕ κ)} (h : iso G) : IsUnit G :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse h.left)

theorem sig_form (x : ι ⊕ κ → ℂ) :
    form (signature ι κ) x = energy (x ∘ Sum.inl) - energy (x ∘ Sum.inr) := by
  simp [form, signature, diagSum, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
    energy, Complex.re_sum, neg_mulVec, ← Complex.normSq_eq_conj_mul_self, sub_eq_add_neg, ← Finset.sum_neg_distrib]

omit [DecidableEq ι] in
theorem energy_pos {x : ι → ℂ} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

omit [DecidableEq ι] in
theorem energy_zero : energy (0 : ι → ℂ) = 0 := by simp [energy]

theorem iso.balance {G : Sq (ι ⊕ κ)} (h : iso G) (x : ι → ℂ) (y : κ → ℂ) :
    energy (G.toBlocks₁₁ *ᵥ x + G.toBlocks₁₂ *ᵥ y) -
      energy (G.toBlocks₂₁ *ᵥ x + G.toBlocks₂₂ *ᵥ y) = energy x - energy y := by
  let v := Sum.elim x y
  have eq : form (signature ι κ) (G *ᵥ v) = form (signature ι κ) v := by
    unfold form
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      show Gᴴ * signature ι κ * G = _ from h]
  rw [sig_form, sig_form, ← fromBlocks_toBlocks G, fromBlocks_mulVec] at eq
  exact eq

theorem unit_ker {A : Sq ι} (h : ∀ x, A *ᵥ x = 0 → x = 0) : IsUnit A := by
  apply mulVec_injective_iff_isUnit.mp
  exact fun x y he => sub_eq_zero.mp (h (x-y) (by rw [mulVec_sub, he, sub_self]))

omit [DecidableEq κ] in
theorem pair_bounds {A : Sq ι} {D : Matrix ι κ ℂ} {B : Matrix κ ι ℂ} {L : Sq κ}
    (h : ∀ x y, energy (A *ᵥ x + D *ᵥ y) - energy (B *ᵥ x + L *ᵥ y) = energy x - energy y)
    (hu : Function.Injective (fromBlocks A D B L).mulVec) :
    IsUnit A ∧ Strict (A⁻¹ * D) := by
  have ha : IsUnit A := by
    apply unit_ker
    intro x hx
    by_contra hn
    have e := h x 0
    rw [hx, mulVec_zero, mulVec_zero, add_zero, add_zero, energy_zero, energy_zero] at e
    have hb : 0 ≤ energy (B *ᵥ x) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith [energy_pos hn]
  refine ⟨ha, ?_⟩
  intro y hy
  let x := -((A⁻¹ * D) *ᵥ y)
  have hz : A *ᵥ x + D *ᵥ y = 0 := by
    unfold x
    rw [mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ha),
      Matrix.one_mul, neg_add_cancel]
  have hn : B *ᵥ x + L *ᵥ y ≠ 0 := by
    intro hzero
    have hv : Sum.elim x y = (0 : ι ⊕ κ → ℂ) := by
      apply hu
      rw [mulVec_zero, fromBlocks_mulVec]
      change Sum.elim (A *ᵥ x + D *ᵥ y) (B *ᵥ x + L *ᵥ y) = _
      rw [hz, hzero]
      funext i
      cases i <;> rfl
    exact hy (congrArg (fun v => v ∘ Sum.inr) hv)
  have he := h x y
  rw [hz, energy_zero] at he
  have ex : energy x = energy ((A⁻¹ * D) *ᵥ y) := by simp [x, energy]
  linarith [energy_pos hn]

theorem iso.bounds {G : Sq (ι ⊕ κ)} (h : iso G) :
    (IsUnit G.toBlocks₁₁ ∧ Strict (G.toBlocks₁₁⁻¹ * G.toBlocks₁₂)) ∧
    (IsUnit G.toBlocks₂₂ ∧ Strict (G.toBlocks₂₂⁻¹ * G.toBlocks₂₁)) := by
  constructor
  · apply pair_bounds h.balance
    rw [fromBlocks_toBlocks]
    exact mulVec_injective_of_isUnit h.unit
  · apply pair_bounds (B := G.toBlocks₁₂) (L := G.toBlocks₁₁)
    · intro y x
      rw [add_comm (G.toBlocks₂₂ *ᵥ y), add_comm (G.toBlocks₁₂ *ᵥ y)]
      linarith [h.balance x y]
    · let e := Equiv.sumComm κ ι
      have he : fromBlocks G.toBlocks₂₂ G.toBlocks₂₁ G.toBlocks₁₂ G.toBlocks₁₁ =
          G.submatrix e e := by
        ext (i|i) (j|j) <;> rfl
      rw [he]
      exact mulVec_injective_of_isUnit ((isUnit_submatrix_equiv e e).mpr h.unit)

omit [DecidableEq ι] [DecidableEq κ] in
theorem shorter {R : Matrix ι κ ℂ} (h : Strict R) {x : ι → ℂ} {y : κ → ℂ}
    (hn : x ≠ 0 ∨ y ≠ 0) (he : x + R *ᵥ y = 0) : energy x < energy y := by
  have hy : y ≠ 0 := by
    intro hy
    rw [hy, mulVec_zero, add_zero] at he
    exact hn.elim (· he) (· hy)
  rw [eq_neg_of_add_eq_zero_left he]
  simpa [energy] using h y hy

theorem block_sign {R : Matrix ι κ ℂ} {S : Matrix κ ι ℂ} (hr : Strict R) (hs : Strict S)
    {v : ι ⊕ κ → ℂ} (hv : v ≠ 0) :
    let u := (fromBlocks 1 R S 1) *ᵥ v
    (u ∘ Sum.inr = 0 → 0 < form (signature ι κ) v) ∧
    (u ∘ Sum.inl = 0 → form (signature ι κ) v < 0) := by
  have hn : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    cases i with
    | inl i => exact congrFun h.1 i
    | inr i => exact congrFun h.2 i
  dsimp only
  rw [sig_form, fromBlocks_mulVec, one_mulVec, one_mulVec, add_comm (S *ᵥ _)]
  exact ⟨fun h => sub_pos.mpr (shorter hs hn.symm h),
    fun h => sub_neg.mpr (shorter hr hn h)⟩

theorem block_unit {R : Matrix ι κ ℂ} {S : Matrix κ ι ℂ} (hr : Strict R) (hs : Strict S) :
    IsUnit (fromBlocks 1 R S 1) := by
  apply unit_ker
  intro v h
  by_contra hn
  have he := block_sign hr hs hn
  dsimp only at he
  rw [h] at he
  exact (he.1 rfl).not_ge (he.2 rfl).le

omit [DecidableEq ι] [DecidableEq κ] in
theorem Strict.scale {R : Matrix ι κ ℂ} (h : Strict R) (t : unitInterval) :
    Strict (((t : ℝ) : ℂ) • R) := by
  intro x hx
  refine lt_of_le_of_lt ?_ (h x hx)
  rw [smul_mulVec]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (mul_le_one₀ t.2.2 t.2.1 t.2.2)

theorem inv_cont {X : Type} [TopologicalSpace X] {f : X → Sq ι}
    (hf : Continuous f) (hu : ∀ x, IsUnit (f x)) : Continuous (fun x => (f x)⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine (continuousAt_matrix_inv (f x) ?_).comp hf.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp (hu x)).ne_zero

def R (G : Sq (ι ⊕ κ)) := G.toBlocks₁₁⁻¹ * G.toBlocks₁₂
def S (G : Sq (ι ⊕ κ)) := G.toBlocks₂₂⁻¹ * G.toBlocks₂₁
def diagG (G : Sq (ι ⊕ κ)) := diagSum G.toBlocks₁₁ G.toBlocks₂₂

theorem diag_unit {A : Sq ι} {L : Sq κ} (ha : IsUnit A) (hl : IsUnit L) :
    IsUnit (diagSum A L) ∧ (diagSum A L)⁻¹ = diagSum A⁻¹ L⁻¹ := by
  have e : diagSum A⁻¹ L⁻¹ * diagSum A L = 1 := by
    simp [diagSum, fromBlocks_multiply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ha),
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hl), fromBlocks_one]
  exact ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse e), inv_eq_left_inv e⟩

theorem iso.factor {G : Sq (ι ⊕ κ)} (h : iso G) :
    (diagG G)⁻¹ * G = fromBlocks 1 (R G) (S G) 1 := by
  obtain ⟨⟨ha,_⟩,⟨hl,_⟩⟩ := h.bounds
  unfold diagG
  rw [(diag_unit ha hl).2]
  conv_lhs => rhs; rw [← fromBlocks_toBlocks G]
  simp [diagSum, fromBlocks_multiply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ha),
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hl), R, S]

end Lau.Neg
end
end

section
noncomputable section
namespace Lau.Neg
open Matrix

variable {ι κ : Type} {b : ℕ}

theorem neg_inj : Function.Injective (@negMode b) := by
  intro i j h
  unfold negMode at h
  exact Fin.ext (by omega)

theorem outside (F : Fourier) {g : Circle → Sq ι} (hg : Supported 0 b g)
    {k : ℤ} (hk : ¬ (0 ≤ k ∧ k ≤ b)) : coeff g k = 0 := by
  obtain ⟨a, h⟩ := hg
  rw [funext h, F.extract, if_neg hk]

theorem const_coeff (F : Fourier) (A : Matrix ι κ ℂ) (j : ℤ) :
    coeff (fun _ => A) j = if j = 0 then A else 0 := by
  have h := F.extract 0 0 (fun _ => A) j
  simpa [← le_antisymm_iff, eq_comm] using h

theorem sum_modes {α : Type} [Fintype α] (e : α → ℤ) (he : Function.Injective e)
    (f : ℤ → ℂ) (h : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k ≤ b)
    (hr : ∀ k, f k ≠ 0 → ∃ i, e i = k) :
    ∑ k ∈ Finset.Icc 0 (b : ℤ), f k = ∑ i, f (e i) := by
  classical
  let s := Finset.Icc 0 (b : ℤ)
  let t := Finset.univ.image e
  have h₁ : ∑ k ∈ s, f k = ∑ k ∈ s ∪ t, f k := by
    apply Finset.sum_subset Finset.subset_union_left
    intro k _ hn
    by_contra hk
    exact hn (Finset.mem_Icc.mpr (h k hk))
  have h₂ : ∑ k ∈ t, f k = ∑ k ∈ s ∪ t, f k := by
    apply Finset.sum_subset Finset.subset_union_right
    intro k _ hn
    by_contra hk
    obtain ⟨i,hi⟩ := hr k hk
    exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  exact h₁.trans (h₂.symm.trans (Finset.sum_image he.injOn))

def mode : Fin b ⊕ Fin b → ℤ := Sum.elim negMode posMode

theorem mode_inj : Function.Injective (@mode b) := by
  rintro (i|i) (j|j) h <;> simp [mode, negMode, posMode] at h ⊢ <;> omega

theorem mode_range {k : ℤ} (lo : -(b : ℤ) ≤ k) (hi : k < b) : ∃ i, @mode b i = k := by
  by_cases h : k < 0
  · exact ⟨Sum.inl ⟨(k+b).toNat, by omega⟩, by simp [mode, negMode]; omega⟩
  · exact ⟨Sum.inr ⟨k.toNat, by omega⟩, by simp [mode, posMode]; omega⟩

variable [Fintype ι]

theorem product_entry (r s t : Fin b → ℤ) (f g : Circle → Sq ι)
    (i j : Win b ι) :
    (window r s f * window s t g) i j =
      ∑ k : Fin b, (coeff f (r i.1 - s k) * coeff g (s k - t j.1)) i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

theorem mm_product (F : Fourier) {f g : Circle → Sq ι} (hf : Continuous f)
    (hg : Supported 0 b g) :
    mm b (fun w => f w * g w) = mm b f * mm b g + mp b f * pm b g := by
  ext ⟨i,u⟩ ⟨j,v⟩
  let a := negMode i
  let c := negMode j
  let p := fun k => (coeff f (a-c-k) * coeff g k) u v
  have hp (k) (h : p k ≠ 0) : 0 ≤ k ∧ k ≤ b := by
    by_contra hk
    exact h (by simp [p, outside F hg hk])
  have hs := sum_modes (b := b) (fun l : Fin b ⊕ Fin b => mode l - c)
    (fun _ _ h => mode_inj (sub_left_inj.mp h)) p hp (by
      intro k hk
      have := hp k hk
      unfold c negMode
      obtain ⟨l, hl⟩ := mode_range (b := b) (k := k+negMode j)
        (by unfold negMode; omega) (by unfold negMode; omega)
      exact ⟨l, by unfold negMode at hl; omega⟩)
  unfold mm mp pm
  rw [Matrix.add_apply, product_entry, product_entry]
  change coeff (fun w => f w * g w) (a-c) u v = _
  rw [F.right hf hg, Matrix.sum_apply, hs, Fintype.sum_sum_type]
  simp only [p, mode, Sum.elim_inl, Sum.elim_inr, sub_sub_sub_cancel_right]
  rfl

variable [DecidableEq ι]

theorem low_zero (F : Fourier) {g : Circle → Sq ι} (hg : Supported 0 b g)
    (hv : Valid .odd g) (hl : ∀ k, k < -(b : ℤ) → coeff (inverse g) k = 0)
    (hc : Continuous (inverse g)) : mm b g * mp b (inverse g) = 0 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  let a := negMode i
  let c := posMode j
  let p := fun k => (coeff g k * coeff (inverse g) (a-c-k)) u v
  have hp (k) (h : p k ≠ 0) : 0 ≤ k ∧ k ≤ b := by
    by_contra hk
    exact h (by simp [p, outside F hg hk])
  have hs := sum_modes (b := b) (fun l : Fin b => a - negMode l)
    (fun _ _ h => neg_inj (sub_right_inj.mp h)) p hp (by
      intro k hk
      have := hp k hk
      have hlow : -(b : ℤ) ≤ a-c-k := by
        by_contra! ht
        exact hk (by simp [p, hl _ ht])
      have ha : a < 0 := by unfold a negMode; omega
      have hcc : 0 ≤ c := by unfold c posMode; omega
      exact ⟨⟨(a-k+b).toNat, by omega⟩, by unfold negMode; dsimp; omega⟩)
  have he : (fun w => g w * inverse g w) = fun _ => (1 : Sq ι) :=
    funext fun w => mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hv.2 w).1)
  have ht := F.left hg hc (a-c)
  rw [he, const_coeff F, if_neg (by unfold a c negMode posMode; omega)] at ht
  have ht' := congrArg (fun A : Sq ι => A u v) ht.symm
  rw [Matrix.sum_apply, hs] at ht'
  unfold mm mp
  rw [product_entry]
  simp only [p, show ∀ k, a-c-(a-k) = k-c from fun k => by omega] at ht'
  exact ht'

theorem mm_one (F : Fourier) :
    mm b (fun _ => (1 : Sq ι)) = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  change coeff (fun _ => (1 : Sq ι)) (negMode i - negMode j) u v = _
  simp only [const_coeff F, sub_eq_zero, neg_inj.eq_iff]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem image_eq {E T D : Sq ι} (he : E * E = E)
    (ht : IsUnit T) (hr : E.rank = D.rank)
    (hh : ∀ x, E *ᵥ x = x → D *ᵥ (T *ᵥ x) = T *ᵥ x) (y : ι → ℂ) :
    (∃ x, E *ᵥ x = x ∧ T *ᵥ x = y) ↔ D *ᵥ y = y := by
  have hf (x) : E *ᵥ (E *ᵥ x) = E *ᵥ x := by rw [mulVec_mulVec, he]
  have inc : LinearMap.range (T * E).mulVecLin ≤ LinearMap.range D.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    exact ⟨T *ᵥ (E *ᵥ x), (hh _ (hf x)).trans (mulVec_mulVec _ _ _ )⟩
  have eq := Submodule.eq_of_le_of_finrank_eq inc
    ((rank_mul_eq_right_of_isUnit_det T E ((isUnit_iff_isUnit_det _).mp ht)).trans hr)
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hh x hx
  · intro hy
    have hmem : y ∈ LinearMap.range D.mulVecLin := ⟨y,hy⟩
    rw [← eq] at hmem
    obtain ⟨v,hv⟩ := hmem
    exact ⟨_, hf v, (mulVec_mulVec _ _ _).trans hv⟩

end Lau.Neg
end
end

section
noncomputable section
namespace Lau.Neg
open Matrix

variable {ι κ : Type} {b : ℕ}

def signAt : ι ⊕ κ → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)

variable [DecidableEq ι] [DecidableEq κ]

theorem sig_diag : (signature ι κ : Sq _) = diagonal signAt := by
  ext (i|i) (j|j) <;>
    simp [signature, diagSum, signAt, diagonal_apply, Matrix.one_apply]
  split <;> simp

theorem win_diag : winJ b ι κ = diagonal (fun i => signAt i.2) := by
  unfold winJ
  rw [sig_diag]
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [submatrix_apply, diagonal_apply, Equiv.apply_eq_iff_eq]
  cases u <;> rfl

variable [Fintype ι] [Fintype κ]

theorem inv_coeff (F : Fourier) {g : Circle → Sq (ι ⊕ κ)} (hc : Continuous g)
    (hi : ∀ w, iso (g w)) (k : ℤ) :
    coeff (inverse g) k = signature ι κ * (coeff g (-k))ᴴ * signature ι κ := by
  let J : Sq (ι ⊕ κ) := signature ι κ
  have hs : Supported 0 0 (fun _ => J) := ⟨fun _ => J, by simp⟩
  have he : inverse g = fun w => J * (g w)ᴴ * J :=
    funext fun w => inv_eq_left_inv (hi w).left
  rw [he, F.right (f := fun w => J * (g w)ᴴ) (continuous_const.mul hc.matrix_conjTranspose) hs]
  simp only [Finset.Icc_self, Finset.sum_singleton, sub_zero, const_coeff F, ite_true]
  rw [F.left hs hc.matrix_conjTranspose]
  simp only [Finset.Icc_self, Finset.sum_singleton, sub_zero, const_coeff F, ite_true, F.adjoint hc]
  rfl

theorem win_adjoint (F : Fourier) {g : Circle → Sq (ι ⊕ κ)} (hc : Continuous g)
    (hi : ∀ w, iso (g w)) :
    (oddE b g)ᴴ * winJ b ι κ = winJ b ι κ * oddE b g := by
  let J := winJ b ι κ
  have hJ : Jᴴ = J := by
    unfold J winJ signature diagSum
    rw [conjTranspose_submatrix, fromBlocks_conjTranspose]
    simp
  have he : mp b (inverse g) = J * (pm b g)ᴴ * J := by
    ext i j
    unfold J
    rw [win_diag, mul_diagonal, diagonal_mul]
    change coeff (inverse g) (negMode i.1 - posMode j.1) i.2 j.2 = _
    rw [inv_coeff F hc hi, sig_diag, mul_diagonal, diagonal_mul, neg_sub]
    rfl
  have hjj : J * J = 1 := by
    unfold J winJ
    rw [submatrix_mul_equiv, sig_sq, submatrix_one_equiv]
  change (oddE b g)ᴴ * J = J * oddE b g
  unfold oddE
  rw [he, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hJ, conjTranspose_conjTranspose]
  simp only [mul_assoc, hjj, mul_one]
  rw [← mul_assoc J J, hjj, one_mul]

end Lau.Neg
end

noncomputable section
namespace Lau.Neg
open Matrix

variable {ι κ : Type} {b : ℕ}

def scaled (t : unitInterval) (G : Sq (ι ⊕ κ)) :=
  fromBlocks G.toBlocks₁₁ (((t : ℝ) : ℂ) • G.toBlocks₁₂)
    (((t : ℝ) : ℂ) • G.toBlocks₂₁) G.toBlocks₂₂

theorem scaled_support {g : Circle → Sq (ι ⊕ κ)} (hg : Supported 0 b g) (t : unitInterval) :
    Supported 0 b (fun w => scaled t (g w)) := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun j => scaled t (a j), fun w => ?_⟩
  simp only [ha]
  ext (i|i) (j|j) <;>
    simp [scaled, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.sum_apply,
      Finset.mul_sum, mul_left_comm]

theorem sub_support {g : Circle → Sq ι} (hg : Supported 0 b g) (e : κ → ι) :
    Supported 0 b (fun w => (g w).submatrix e e) := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun j => (a j).submatrix e e, fun w => ?_⟩
  simp only [ha]
  ext
  simp [Matrix.sum_apply]

theorem scaled_cont {g : Circle → Sq (ι ⊕ κ)} (hg : Continuous g) :
    Continuous (Function.uncurry (fun t w => scaled t (g w))) := by
  have hc : Continuous (fun x : unitInterval × Circle => ((x.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hd := hg.comp (continuous_snd (X := unitInterval))
  exact (hd.matrix_submatrix Sum.inl Sum.inl).matrix_fromBlocks
    (hc.smul (hd.matrix_submatrix Sum.inl Sum.inr))
    (hc.smul (hd.matrix_submatrix Sum.inr Sum.inl))
    (hd.matrix_submatrix Sum.inr Sum.inr)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem iso.scaled_unit {G : Sq (ι ⊕ κ)} (hi : iso G) (t : unitInterval) :
    IsUnit (scaled t G) := by
  obtain ⟨⟨ha,hr⟩,⟨hl,hs⟩⟩ := hi.bounds
  have hu := (diag_unit ha hl).1.mul (block_unit (hr.scale t) (hs.scale t))
  unfold diagSum at hu
  rw [fromBlocks_multiply] at hu
  simpa [scaled, Matrix.mul_smul, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ha),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hl)] using hu

theorem odd_valid {X : Type} [TopologicalSpace X] {f : X → Sq ι}
    (hc : Continuous f) (hu : ∀ x, IsUnit (f x)) : Valid .odd f :=
  ⟨hc, fun x => ⟨hu x, fun h => nomatch h⟩⟩

theorem rank_compare (O : OddCore) (K : Ranks) {g : Circle → Sq (ι ⊕ κ)}
    (hb : 1 ≤ b) (hg : Supported 0 b g) (hc : Continuous g) (hi : ∀ w, iso (g w)) :
    (oddE b g).rank = (oddE b (fun w => diagG (g w))).rank := by
  let p := fun t w => scaled t (g w)
  have hv : Valid .odd (Function.uncurry p) :=
    odd_valid (scaled_cont hc) (fun x => (hi x.2).scaled_unit x.1)
  have he (t) := (O.polynomial hb (scaled_support hg t)
    (odd_valid (f := p t) (hv.1.comp (continuous_const.prodMk continuous_id))
      (fun w => (hi w).scaled_unit t))).2.1
  have h := K.path _ (O.cont b p hv) he
  have h₀ : p 0 = fun w => diagG (g w) := by funext w; simp [p, scaled, diagG, diagSum]
  have h₁ : p 1 = g := by funext w; simp [p, scaled, fromBlocks_toBlocks]
  change (oddE b (p 0)).rank = (oddE b (p 1)).rank at h
  rw [h₀, h₁] at h
  exact h.symm

end Lau.Neg
end

noncomputable section
namespace Lau.Neg
open Matrix

variable {ι κ : Type} {b : ℕ}

abbrev distW (b : ℕ) (ι κ : Type) := Equiv.prodSumDistrib (Fin b) ι κ

def left (x : Win b (ι ⊕ κ) → ℂ) (i : Win b ι) := x (i.1, Sum.inl i.2)
def right (x : Win b (ι ⊕ κ) → ℂ) (i : Win b κ) := x (i.1, Sum.inr i.2)

theorem mm_blocks (a : Circle → Sq ι) (d : Circle → Matrix ι κ ℂ)
    (e : Circle → Matrix κ ι ℂ) (l : Circle → Sq κ) :
    mm b (fun w => fromBlocks (a w) (d w) (e w) (l w)) =
    (fromBlocks (mm b a) (mm b d) (mm b e) (mm b l)).submatrix (distW b ι κ) (distW b ι κ) := by
  ext ⟨i,(u|u)⟩ ⟨j,(v|v)⟩ <;> rfl

theorem mm_cont (F : Fourier) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {g : X → Circle → Matrix ι κ ℂ} (hg : Continuous (Function.uncurry g)) :
    Continuous (fun x => mm b (g x)) :=
  continuous_matrix fun i j => (F.cont g hg (negMode i.1 - negMode j.1)).matrix_elem i.2 j.2

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem transform_eq (F : Fourier) {g : Circle → Sq (ι ⊕ κ)} (hi : ∀ w, iso (g w)) :
    mm b (fun w => inverse (fun v => diagG (g v)) w * g w) = negT b g := by
  have h : (fun w => inverse (fun v => diagG (g v)) w * g w) =
      fun w => fromBlocks 1 (R (g w)) (S (g w)) 1 := funext fun w => (hi w).factor
  rw [h, mm_blocks (fun _ => (1 : Sq ι)) (fun w => R (g w)) (fun w => S (g w))
    (fun _ => (1 : Sq κ)), mm_one F, mm_one F]
  rfl

theorem ratios_cont {X : Type} [TopologicalSpace X] {g : X → Sq (ι ⊕ κ)}
    (hc : Continuous g) (hi : ∀ x, iso (g x)) :
    Continuous (fun x => R (g x)) ∧ Continuous (fun x => S (g x)) := by
  exact ⟨(inv_cont (hc.matrix_submatrix Sum.inl Sum.inl) (fun x => (hi x).bounds.1.1)).matrix_mul
    (hc.matrix_submatrix Sum.inl Sum.inr),
    (inv_cont (hc.matrix_submatrix Sum.inr Sum.inr) (fun x => (hi x).bounds.2.1)).matrix_mul
    (hc.matrix_submatrix Sum.inr Sum.inl)⟩

theorem transform_cont (F : Fourier) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {g : X → Circle → Sq (ι ⊕ κ)} (hc : Continuous (Function.uncurry g))
    (hi : ∀ z w, iso (g z w)) : Continuous (fun z => negT b (g z)) := by
  obtain ⟨hr,hs⟩ := ratios_cont hc (fun x => hi x.1 x.2)
  have cr := mm_cont (b := b) F (g := fun z w => R (g z w)) hr
  have cs := mm_cont (b := b) F (g := fun z w => S (g z w)) hs
  exact (Continuous.matrix_fromBlocks continuous_const cr cs continuous_const).matrix_submatrix
    (distW b ι κ) (distW b ι κ)

theorem transform_strict (C : Compression) {g : Circle → Sq (ι ⊕ κ)}
    (hc : Continuous g) (hi : ∀ w, iso (g w)) :
    Strict (mm b (fun w => R (g w))) ∧ Strict (mm b (fun w => S (g w))) := by
  obtain ⟨hr,hs⟩ := ratios_cont hc hi
  exact ⟨C.strict b _ _ neg_inj neg_inj _ hr (fun w => (hi w).bounds.1.2),
    C.strict b _ _ neg_inj neg_inj _ hs (fun w => (hi w).bounds.2.2)⟩

theorem transform_unit (C : Compression) {g : Circle → Sq (ι ⊕ κ)}
    (hc : Continuous g) (hi : ∀ w, iso (g w)) : IsUnit (negT b g) := by
  obtain ⟨hr,hs⟩ := transform_strict (b := b) C hc hi
  exact (isUnit_submatrix_equiv (distW b ι κ) (distW b ι κ)).mpr (block_unit hr hs)

theorem transform_sign (C : Compression) {g : Circle → Sq (ι ⊕ κ)}
    (hc : Continuous g) (hi : ∀ w, iso (g w)) {x : Win b (ι ⊕ κ) → ℂ} (hx : x ≠ 0) :
    (right ((negT b g) *ᵥ x) = 0 → 0 < form (winJ b ι κ) x) ∧
    (left ((negT b g) *ᵥ x) = 0 → form (winJ b ι κ) x < 0) := by
  let e := distW b ι κ
  have hn : x ∘ e.symm ≠ 0 :=
    fun h => hx (e.symm.surjective.injective_comp_right (show x ∘ e.symm = (0 : Win b (ι ⊕ κ) → ℂ) ∘ e.symm from h))
  obtain ⟨hr,hs⟩ := transform_strict (b := b) C hc hi
  have he : form (winJ b ι κ) x = form (signature (Win b ι) (Win b κ)) (x ∘ e.symm) := by
    unfold winJ form
    rw [submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct]
    rfl
  rw [he]
  dsimp only [negT]
  rw [submatrix_mulVec_equiv]
  exact block_sign hr hs hn

end Lau.Neg
end
end

section
noncomputable section
namespace Lau.Neg
open Matrix

variable {ι κ : Type} {b : ℕ}

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem diag_fixed (O : OddCore) {a : Circle → Sq ι} {l : Circle → Sq κ}
    (ha : Valid .odd a) (hl : Valid .odd l) (y : Win b (ι ⊕ κ) → ℂ) :
    (oddE b (plusF a l)) *ᵥ y = y ↔
    (oddE b a) *ᵥ left y = left y ∧ (oddE b l) *ᵥ right y = right y := by
  let e := distW b ι κ
  have hm : (oddE b (plusF a l) *ᵥ y) ∘ e.symm =
      Sum.elim (oddE b a *ᵥ left y) (oddE b l *ᵥ right y) := by
    have he := congrArg (fun M : Sq (Win b ι ⊕ Win b κ) => M *ᵥ (y ∘ e.symm)) (O.sum b ha hl)
    change ((oddE b (plusF a l)).submatrix e.symm e.symm) *ᵥ (y ∘ e.symm) =
      (fromBlocks (oddE b a) 0 0 (oddE b l)) *ᵥ (y ∘ e.symm) at he
    rw [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add] at he
    exact he
  constructor
  · intro h
    rw [h] at hm
    exact ⟨funext fun i => (congrFun hm (Sum.inl i)).symm,
      funext fun j => (congrFun hm (Sum.inr j)).symm⟩
  · rintro ⟨h₁,h₂⟩
    apply e.symm.surjective.injective_comp_right
    change (oddE b (plusF a l) *ᵥ y) ∘ e.symm = y ∘ e.symm
    rw [hm, h₁, h₂]
    funext i
    cases i <;> rfl

/-- On the negative part of the inverse, the term through the negative
window of g vanishes. The surviving factor lands in the diagonal image. -/
theorem image_inclusion (F : Fourier) (O : OddCore) {g : Circle → Sq (ι ⊕ κ)}
    (hb : 1 ≤ b) (hg : Supported 0 b g) (hv : Valid .odd g)
    (hi : ∀ w, iso (g w)) (x : Win b (ι ⊕ κ) → ℂ) (hx : oddE b g *ᵥ x = x) :
    oddE b (fun w => diagG (g w)) *ᵥ (negT b g *ᵥ x) = negT b g *ᵥ x := by
  let d := fun w => diagG (g w)
  have hd : Valid .odd d := by
    apply odd_valid
    · exact (hv.1.matrix_submatrix Sum.inl Sum.inl).matrix_fromBlocks
        continuous_const continuous_const (hv.1.matrix_submatrix Sum.inr Sum.inr)
    · exact fun w => (diag_unit (hi w).bounds.1.1 (hi w).bounds.2.1).1
  have sd : Supported 0 b d := by
    have h := scaled_support hg 0
    simpa [scaled, d, diagG, diagSum] using h
  have hi' : Continuous (inverse d) := inv_cont hd.1 (fun w => (hd.2 w).1)
  have hz : mm b g * mp b (inverse g) = 0 := by
    apply low_zero F hg hv _ (inv_cont hv.1 (fun w => (hv.2 w).1))
    intro k hk
    rw [inv_coeff F hv.1 hi, outside F hg (k := -k) (by omega)]
    simp
  have ht : negT b g * mp b (inverse g) = mp b (inverse d) * (pm b g * mp b (inverse g)) := by
    rw [← transform_eq F hi, mm_product F hi' hg, add_mul, mul_assoc, hz, mul_zero, zero_add,
      mul_assoc]
  have he : oddE b d * mp b (inverse d) = mp b (inverse d) := (O.polynomial hb sd hd).1
  have hfix : oddE b d * (negT b g * oddE b g) = negT b g * oddE b g := by
    have hx' : negT b g * oddE b g = mp b (inverse d) * (pm b g * mp b (inverse g) * pm b g) := by
      unfold oddE
      rw [← mul_assoc, ht, mul_assoc (mp b (inverse d))]
    rw [hx', ← mul_assoc, he]
  change oddE b d *ᵥ (negT b g *ᵥ x) = negT b g *ᵥ x
  rw [← hx, mulVec_mulVec x (negT b g), mulVec_mulVec, hfix]

theorem compare (F : Fourier) (C : Compression) (O : OddCore) (K : Ranks)
    {g : Circle → Sq (ι ⊕ κ)} (hb : 1 ≤ b) (hg : Supported 0 b g)
    (hv : Valid .odd g) (hi : ∀ w, iso (g w))
    (ha : Valid .odd (fun w => (g w).toBlocks₁₁))
    (hl : Valid .odd (fun w => (g w).toBlocks₂₂)) (y : Win b (ι ⊕ κ) → ℂ) :
    (∃ x, oddE b g *ᵥ x = x ∧ negT b g *ᵥ x = y) ↔
    oddE b (fun w => (g w).toBlocks₁₁) *ᵥ left y = left y ∧
    oddE b (fun w => (g w).toBlocks₂₂) *ᵥ right y = right y :=
  (image_eq (O.polynomial hb hg hv).2.1 (transform_unit C hv.1 hi)
    (rank_compare O K hb hg hv.1 hi) (image_inclusion F O hb hg hv hi) y).trans
    (diag_fixed O ha hl y)

end Lau.Neg
end

noncomputable section
namespace Lau.Neg
open Matrix

variable {ι κ : Type} {b : ℕ}

theorem at_slice {X : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {g : X → Circle → Sq ι} (h : Valid .odd (Function.uncurry g)) (z : X) :
    Valid .odd (g z) :=
  ⟨h.1.comp (continuous_const.prodMk continuous_id), fun w => h.2 (z,w)⟩

theorem negativeWindow : Fourier → Compression → OddCore → Ranks → NegativeWindow := by
  intro F C O K d ι κ _ _ _ _ b g hb hc hg hi
  have hj : ∀ z w, iso (g z w) := hi
  have hv : Valid .odd (Function.uncurry g) :=
    odd_valid hc (fun x => (hj x.1 x.2).unit)
  let a := fun z w => (g z w).toBlocks₁₁
  let l := fun z w => (g z w).toBlocks₂₂
  have ha : Valid .odd (Function.uncurry a) :=
    odd_valid (hc.matrix_submatrix Sum.inl Sum.inl) (fun x => (hj x.1 x.2).bounds.1.1)
  have hl : Valid .odd (Function.uncurry l) :=
    odd_valid (hc.matrix_submatrix Sum.inr Sum.inr) (fun x => (hj x.1 x.2).bounds.2.1)
  have ht : Valid .odd (fun z => negT b (g z)) :=
    odd_valid (transform_cont F hc hj) (fun z => transform_unit C (at_slice hv z).1 (hj z))
  refine ⟨hv, ha, hl, O.cont b g hv, O.cont b a ha, O.cont b l hl, ht, ?_⟩
  intro z
  have vg := at_slice hv z
  have va := at_slice ha z
  have vl := at_slice hl z
  have sa : Supported 0 b (a z) := sub_support (hg z) Sum.inl
  have sl : Supported 0 b (l z) := sub_support (hg z) Sum.inr
  exact ⟨(O.polynomial hb (hg z) vg).2.1, (O.polynomial hb sa va).2.1,
    (O.polynomial hb sl vl).2.1, win_adjoint F vg.1 (hj z),
    compare F C O K hb (hg z) vg (hj z) va vl,
    fun _ hx _ => transform_sign C vg.1 (hj z) hx⟩

end Lau.Neg
end
end

/-- There is an invertible Hermitian matrix of size eight over the complex Laurent polynomials in five variables that is
positive definite on the torus and is not C*C with C invertible over the same ring. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514693.main) :=
  Lau.refutation_of Lau.PfDictionary.main Lau.PfSquares.main Lau.PfPaths.main Lau.PfRanks.main Lau.PfSigns.main
    Lau.Split.splitting Lau.PfBands.main Lau.PfDensity.main Lau.PfApproximation.main Lau.PfFourier.main
    Lau.PfExtraction.main Lau.PfPacking.main Lau.PfExtension.main Lau.PfFreeImage.main Lau.PfCompression.main
    Lau.PfCrossing.main Lau.PfOddCore.main Lau.PfEvenCore.main Lau.PfLaurentCuts.main Lau.PfOddValues.main
    Lau.PfCutPaths.main Lau.PfCutSums.main Lau.PfDoubling.main Lau.Neg.negativeWindow Lau.PfRepresentative.main
    Lau.PfModels.main Lau.PfDeformation.main Lau.PfScalarPath.main Lau.PfModelCuts.main
