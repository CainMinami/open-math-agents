-- corrects: mo-286813
import Mathlib

/-!
# Generic definedness of chord words on smooth cubic hypersurfaces

https://mathoverflow.net/questions/286813, paragraph beginning “If w is not universally undefined”.

A list of weighted degree-three monomials represents an arbitrary homogeneous cubic.
We work on nonzero representatives in the affine cone. In at least three homogeneous
coordinates a smooth projective hypersurface over an algebraically closed field is
automatically irreducible (two positive-degree factors would meet).
-/

namespace OMA.S_mo_286813_c2

abbrev Vec (K : Type) (n : ℕ) := Fin n → K
abbrev Cubic (K : Type) (n : ℕ) := List (K × Fin n × Fin n × Fin n)

variable {K : Type} [Field K] {n r : ℕ}

def form (F : Cubic K n) (p : Vec K n) : K :=
  (F.map fun (a,i,j,k) => a * p i * p j * p k).sum

/-- Coefficient of t in F(p+tq), the directional derivative. -/
def polar (F : Cubic K n) (p q : Vec K n) : K :=
  (F.map fun (a,i,j,k) => a * (q i * p j * p k + p i * q j * p k + p i * p j * q k)).sum

def OnCubic (F : Cubic K n) (p : Vec K n) : Prop := p ≠ 0 ∧ form F p = 0

def Smooth (F : Cubic K n) : Prop :=
  ∀ p, OnCubic F p → ∃ q, polar F p q ≠ 0

/-- For points on F the binary restriction is st(s polar(p,q) + t polar(q,p)).
The residual root gives the following vector. It vanishes for proportional inputs
or a contained line, and only then. Zero propagates through every further chord. -/
def chord (F : Cubic K n) (p q : Vec K n) : Vec K n :=
  polar F p q • q - polar F q p • p

def value (F : Cubic K n) (x : Fin r → Vec K n) : FreeMagma (Fin r) → Vec K n
  | .of i => x i
  | .mul u v => chord F (value F x u) (value F x v)

/-- Definedness is open by the polynomial formulas. Require density by meeting
every nonempty basic Zariski open in the space of tuples of representatives. -/
def GenerallyDefined (F : Cubic K n) (w : FreeMagma (Fin r)) : Prop :=
  ∀ H : MvPolynomial (Fin r × Fin n) K,
    (∃ x : Fin r → Vec K n, (∀ i, OnCubic F (x i)) ∧
      MvPolynomial.eval (Function.uncurry x) H ≠ 0) →
    ∃ x : Fin r → Vec K n, (∀ i, OnCubic F (x i)) ∧
      MvPolynomial.eval (Function.uncurry x) H ≠ 0 ∧ value F x w ≠ 0

theorem main : ∀ (r : ℕ) (w : FreeMagma (Fin r)),
    (∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (m : ℕ) (G : Cubic L m)
      (x : Fin r → Vec L m), (∃ p, form G p ≠ 0) ∧
      (∀ i, OnCubic G (x i)) ∧ value G x w ≠ 0) →
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (F : Cubic K n),
      3 ≤ n → (∃ p, form F p ≠ 0) → Smooth F → GenerallyDefined F w := by
  sorry

end OMA.S_mo_286813_c2
