-- corrects: mo-485130
import Mathlib

/-!
# A finite-dimensional criterion for continuous periodic cyclic duality
MathOverflow 485130. We use the unnormalised Connes complex.

Let A be any finite-dimensional Hausdorff locally convex unital complex algebra.
In a basis E, words of length n+1 index both the tensor basis of C_n and
the dual basis of continuous multilinear forms. In finite dimension the
projective tensor powers are already complete and all these forms continuous.
Periodic cochains are the direct sum over degrees of one parity. Its algebraic
dual is precisely the product of the chain spaces (a functional specifies one
arbitrary coefficient per word by its values on singletons). Evaluation is
thus the canonical continuous pairing, with no finite support restriction
on chains.

We give both annihilator identities on representatives. These are stronger
than detection of nonzero classes and do not require using D² = 0 in the
duality argument.
-/

namespace OMA.S_mo_485130_c2
noncomputable section

variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}

def degree (p : Bool) (k : ℕ) : ℕ := 2 * k + p.toNat

abbrev Word (r : ℕ) (p : Bool) :=
  Σ k : ℕ, Fin (degree p k + 1) → Fin r

abbrev Cochains (r : ℕ) (p : Bool) := Word r p →₀ ℂ

abbrev Chains (r : ℕ) (p : Bool) := Module.Dual ℂ (Cochains r p)

/-- The elementary covector indexed by w, extended by zero to other lengths. -/
def coeff (E : Module.Basis (Fin r) ℂ A) {p : Bool} (w : Word r p)
    (x : List A) : ℂ :=
  if h : x.length = degree p w.1 + 1 then
    ∏ i : Fin (degree p w.1 + 1), E.repr (x.get (Fin.cast h.symm i)) (w.2 i)
  else 0

/-- Evaluate a cochain on the Hochschild boundary of a pure tensor. -/
def hochschild (f : List A → ℂ) (x : List A) : ℂ :=
  let n := x.length - 1
  if hn : n = 0 then 0 else
    (∑ i : Fin n, (-1 : ℂ)^i.val *
      f (x.take i.val ++ (x[i.val]'(by omega) * x[i.val+1]'(by omega)) :: x.drop (i.val+2))) +
    (-1 : ℂ)^n * f ((x[n]'(by omega) * x[0]'(by omega)) :: (x.drop 1).take (n-1))

/-- Evaluate on B = (1-t) s N. The norm sums signed left rotations,
and t on the extended word is signed right rotation. -/
def connes (f : List A → ℂ) (x : List A) : ℂ :=
  let n := x.length - 1
  ∑ j ∈ Finset.range (n+1), (-1 : ℂ)^(n*j) *
    (let y := (1 : A) :: x.rotate j
     f y - (-1 : ℂ)^(n+1) * f (y.rotate (n+1)))

/-- Transpose b+B on one elementary covector. Only adjacent degrees
contribute, hence the finite range covers all possible output coordinates. -/
def column (E : Module.Basis (Fin r) ℂ A) (p : Bool) (w : Word r p) :
    Cochains r (!p) :=
  ∑ k ∈ Finset.range (w.1 + 2),
    ∑ v : Fin (degree (!p) k + 1) → Fin r,
      let x := List.ofFn (fun i => E (v i))
      Finsupp.single (⟨k, v⟩ : Word r (!p))
        (hochschild (coeff E w) x + connes (coeff E w) x)

def coboundary (E : Module.Basis (Fin r) ℂ A) (p : Bool) :
    Cochains r p →ₗ[ℂ] Cochains r (!p) :=
  Finsupp.linearCombination ℂ (column E p)

def boundary (E : Module.Basis (Fin r) ℂ A) (p : Bool) :
    Chains r (!p) →ₗ[ℂ] Chains r p :=
  (coboundary E p).dualMap

/-- The annihilators of cocycles and cycles are precisely boundaries
and coboundaries respectively. Varying p covers both parities. -/
theorem main : ∀ (A : Type) [Ring A] [Algebra ℂ A] [TopologicalSpace A]
    [T2Space A] [IsTopologicalRing A] [ContinuousSMul ℂ A]
    [LocallyConvexSpace ℝ A] [FiniteDimensional ℂ A]
    (r : ℕ) (E : Module.Basis (Fin r) ℂ A) (p : Bool),
    (∀ x : Chains r p, (∀ f : Cochains r p, coboundary E p f = 0 → x f = 0) ↔
      ∃ y : Chains r (!p), boundary E p y = x) ∧
    (∀ f : Cochains r (!p), (∀ y : Chains r (!p), boundary E p y = 0 → y f = 0) ↔
      ∃ g : Cochains r p, coboundary E p g = f) := by sorry

end
end OMA.S_mo_485130_c2
