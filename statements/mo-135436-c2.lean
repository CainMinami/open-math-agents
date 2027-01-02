-- corrects: mo-135436
import Mathlib

namespace OMA.S_mo_135436_c2

/-!
Ritwik, MathOverflow 135436, questions 1, 2 and 3.
We work over ℂ. Projective subsets are given by their punctured cones.
For conics we use the ordinary symmetric matrix coordinates, with off-diagonal
entries counted twice. In other degrees we index by exponent triples.
-/

abbrev Point := Fin 3 → ℂ

abbrev Index : ℕ → Type
  | 2 => Fin 6
  | d => ↥(Finset.Nat.antidiagonalTuple 3 d)

abbrev Form (d : ℕ) := Index d → ℂ

noncomputable def ev : (d : ℕ) → Form d → Point → ℂ
  | 2, g, p => let f : Fin 6 → ℂ := g; f 0 * p 0 ^ 2 + 2 * f 1 * p 0 * p 1 + 2 * f 2 * p 0 * p 2 +
      f 3 * p 1 ^ 2 + 2 * f 4 * p 1 * p 2 + f 5 * p 2 ^ 2
  | 0, f, p => ∑ a : ↥(Finset.Nat.antidiagonalTuple 3 0), f a * ∏ j, p j ^ a.val j
  | 1, f, p => ∑ a : ↥(Finset.Nat.antidiagonalTuple 3 1), f a * ∏ j, p j ^ a.val j
  | n+3, f, p => ∑ a : ↥(Finset.Nat.antidiagonalTuple 3 (n+3)), f a * ∏ j, p j ^ a.val j

/-- Polynomial expressions in the affine coefficient coordinates. -/
inductive Poly (σ : Type) where
  | const (c : ℂ)
  | var (i : σ)
  | sub (a b : Poly σ)
  | mul (a b : Poly σ)

variable {σ : Type}

noncomputable def Poly.val (x : σ → ℂ) : Poly σ → ℂ
  | .const c => c
  | .var i => x i
  | .sub a b => a.val x - b.val x
  | .mul a b => a.val x * b.val x

noncomputable def Poly.diff (x u : σ → ℂ) : Poly σ → ℂ
  | .const _ => 0
  | .var i => u i
  | .sub a b => a.diff x u - b.diff x u
  | .mul a b => a.diff x u * b.val x + a.val x * b.diff x u

/-- Equations on a principal open neighborhood. -/
structure Chart (σ : Type) where
  denom : Poly σ
  m : ℕ
  eqn : Fin m → Poly σ

/-- Local Jacobian criterion. In ambient dimension (d+1)(d+2)/2 the
punctured cone has dimension k+1. Independent local defining equations
give its tangent space as the common kernel of their differentials. -/
structure Family (d k : ℕ) where
  cone : Set (Form d)
  inhabited : cone.Nonempty
  punctured : (0 : Form d) ∉ cone
  scaling : ∀ x ∈ cone, ∀ t : ℂ, t ≠ 0 → t • x ∈ cone
  chart : Form d → Chart (Index d)
  regular : ∀ x ∈ cone, let c := chart x
    c.denom.val x ≠ 0 ∧ c.m + (k+1) = (d+1)*(d+2)/2 ∧
    (∀ y, c.denom.val y ≠ 0 → (y ∈ cone ↔ ∀ i, (c.eqn i).val y = 0)) ∧
    Function.Surjective (fun u : Form d => fun i => (c.eqn i).diff x u)

variable {d k n : ℕ}

/-- Evaluations annihilate the radial direction at incidence points,
so their rank on the cone tangent is their projective rank. -/
def Transverse (V : Family d k) (p : Fin n → Point) : Prop :=
  ∀ x ∈ V.cone, (∀ i, ev d x (p i) = 0) →
    ∀ b : Fin n → ℂ, ∃ u : Form d,
      (∀ j, ((V.chart x).eqn j).diff x u = 0) ∧ ∀ i, ev d u (p i) = b i

def Avoids (V : Family d k) (p : Fin n → Point) : Prop :=
  ¬ ∃ x ∈ V.cone, ∀ i, ev d x (p i) = 0

/-- Joint Zariski genericity. For scale-invariant predicates the bad locus
is invariant under independent rescalings, so every multihomogeneous
component of an exceptional polynomial also vanishes on it. -/
def Generic (n : ℕ) (P : (Fin n → Point) → Prop) : Prop :=
  ∃ F : MvPolynomial (Fin n × Fin 3) ℂ, F ≠ 0 ∧
    ∀ p : Fin n → Point, (∀ i, p i ≠ 0) →
      MvPolynomial.eval (fun ij => p ij.1 ij.2) F ≠ 0 → P p

def Hyp (V : Family d (k+1)) (W : Family d k) : Prop :=
  Generic 1 (fun p => Transverse V p ∧ Transverse W p)

/-- The three proposed implications, in source order. In the first two,
the dimension of V is written k+1 so W has dimension k. On the open set
of transverse first sections, transversality of the second section on
the first is equivalent to joint surjectivity. Part 3 is independent of W. -/
theorem main :
    (∀ (d k : ℕ) (V : Family d (k+1)) (W : Family d k), Hyp V W →
      Generic (k+1) (fun p => Transverse V p ∧ Avoids W p)) ∧
    (∀ (d k : ℕ) (V : Family d (k+1)) (W : Family d k), Hyp V W →
      Generic 2 (Transverse V)) ∧
    (∀ (d k : ℕ) (V : Family d k), Generic k (Transverse V) →
      Generic (k+1) (Avoids V)) := by sorry

end OMA.S_mo_135436_c2
