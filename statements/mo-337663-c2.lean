-- corrects: mo-337663
import Mathlib

namespace OMA.S_mo_337663_c2
noncomputable section
open scoped ContDiff

/-!
https://mathoverflow.net/questions/337663

Work in the global ball chart with an arbitrary smooth Riemannian metric.
Smooth objects on the closed ball are represented by smooth extensions,
with no positivity requirement outside the ball. The degree is k + 1
(the normal trace of a scalar is automatically zero).
-/

abbrev V (d : ℕ) := Fin d → ℝ
abbrev Form (d p : ℕ) := V d → V d [⋀^Fin p]→L[ℝ] ℝ
variable {d k p : ℕ}

def disk (d : ℕ) : Set (V d) := {x | x ⬝ᵥ x ≤ 1}

structure BallMetric (d : ℕ) where
  g : V d → Matrix (Fin d) (Fin d) ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j)
  positive : ∀ x ∈ disk d, (g x).PosDef

def basisVec (i : Fin d) : V d := Pi.single i 1

def dg (G : BallMetric d) (x : V d) (i j l : Fin d) : ℝ :=
  fderiv ℝ (fun y => G.g y j l) x (basisVec i)

/-- Connection term ∇ᵢ v for a constant vector field v. -/
def connection (G : BallMetric d) (x : V d) (i : Fin d) (v : V d) : V d :=
  fun a => ∑ b, ∑ l, v b * (G.g x)⁻¹ a l *
    (dg G x i b l + dg G x b i l - dg G x l i b) / 2

def exterior (w : Form d p) (x : V d) (v : Fin (p+1) → V d) : ℝ :=
  ∑ i, (-1 : ℝ) ^ i.val * (fderiv ℝ w x (v i)) (v ∘ i.succAbove)

def covariant (G : BallMetric d) (w : Form d p) (x : V d) (i : Fin d)
    (v : Fin p → V d) : ℝ :=
  (fderiv ℝ w x (basisVec i)) v -
    ∑ a, w x (Function.update v a (connection G x i (v a)))

/-- Negative metric trace of the covariant derivative. -/
def codiff (G : BallMetric d) (w : Form d (k+1)) (x : V d) (v : Fin k → V d) : ℝ :=
  - ∑ i, ∑ j, (G.g x)⁻¹ i j * covariant G w x i (Fin.cons (basisVec j) v)

def coclosed (G : BallMetric d) : {q : ℕ} → Form d q → Prop
  | 0, _ => True
  | _+1, b => ∀ x ∈ disk d, ∀ v, codiff G b x v = 0

def tangentialZero (w : Form d p) : Prop :=
  ∀ x : V d, x ⬝ᵥ x = 1 → ∀ v : Fin p → V d, (∀ i, x ⬝ᵥ v i = 0) → w x v = 0

/-- Raising the conormal x gives an outward normal, without normalization. -/
def normalZero (G : BallMetric d) (w : Form d (k+1)) : Prop :=
  ∀ x : V d, x ⬝ᵥ x = 1 → ∀ v : Fin k → V d, w x (Fin.cons ((G.g x)⁻¹.mulVec x) v) = 0

abbrev Values (d p : ℕ) := ↥(disk d) → (Fin p → V d) → ℝ
abbrev DataPair (d k : ℕ) := Values d (k+2) × Values d k

def data (a : Form d (k+2)) (b : Form d k) : DataPair d k :=
  (fun x v => a x v, fun x v => b x v)

def equations (G : BallMetric d) (w : Form d (k+1)) : DataPair d k :=
  (fun x => exterior w x, fun x => codiff G w x)

def solves (G : BallMetric d) (y : DataPair d k) (w : Form d (k+1)) : Prop :=
  ContDiff ℝ ∞ w ∧ tangentialZero w ∧ equations G w = y

/-- Homogeneous adjoint tests, fixed independently of the input data.
The dual is algebraic. No representation by smooth test densities is asserted. -/
def adjointTest (G : BallMetric d) (L : Module.Dual ℝ (DataPair d k)) : Prop :=
  ∀ u : Form d (k+1), ContDiff ℝ ∞ u → tangentialZero u → normalZero G u →
    L (equations G u) = 0

/-- A necessary and sufficient system of linear moment conditions on (α, β).
Solvability and uniqueness on the ball are premises, since the two differential
compatibilities alone need not imply well-posedness. -/
theorem main :
    ∀ (d k : ℕ) (G : BallMetric d) (α : Form d (k+2)) (β : Form d k),
    ContDiff ℝ ∞ α → ContDiff ℝ ∞ β →
    (∀ x ∈ disk d, ∀ v, exterior α x v = 0) → coclosed G β →
    ∀ w : Form d (k+1), solves G (data α β) w →
    (∀ u, solves G (data α β) u → Set.EqOn u w (disk d)) →
    (normalZero G w ↔ ∀ L, adjointTest G L → L (data α β) = 0) := by sorry

end
end OMA.S_mo_337663_c2
