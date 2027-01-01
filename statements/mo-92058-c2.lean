-- corrects: mo-92058
import Mathlib

/-!
For each coordinate use the coefficients below the leading term of its orbit
polynomial, and take Reynolds averages of monomials with each exponent below
N = n!. The second theorem uses formal univariate reduction in each coordinate.
For every box monomial b and generator f_j impose L(b f_j) = Y_j L(b),
together with L(1) = 1. All these equations live in the generator variables.
See https://mathoverflow.net/questions/92058.
-/
namespace OMA.S_mo_92058_c2
open MvPolynomial
noncomputable section
open scoped Classical

abbrev G (n : ℕ) := Equiv.Perm (Fin n)
abbrev N (n : ℕ) := Fintype.card (G n)
abbrev P (ι : Type) := MvPolynomial ι ℂ
abbrev Box (n : ℕ) (ι : Type) := ι → Fin (N n)
abbrev Idx (n : ℕ) (ι : Type) := (ι × Fin (N n)) ⊕ Box n ι
variable {n : ℕ} {ι : Type} [Fintype ι] (move : G n → ι → ι)

def expOf (b : Box n ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (b i).val)

def orbitPoly (i : ι) : Polynomial (P ι) :=
  ∏ g : G n, (Polynomial.X - Polynomial.C (X (move g i)))

def avg (p : P ι) : P ι :=
  (N n : ℂ)⁻¹ • ∑ g : G n, rename (move g) p

def gen : Idx n ι → P ι
  | .inl (i,k) => (orbitPoly move i).coeff k.val
  | .inr b => avg move (monomial (expOf b) 1)

/-- Coefficient of t^r after reducing t^a by the formal orbit polynomial at i. -/
def red (i : ι) (r : Fin (N n)) (a : ℕ) : P (Idx n ι) :=
  if h : a < N n then (if a = r.val then 1 else 0)
  else -∑ k : Fin (N n), X (.inl (i,k)) * red i r (a - N n + k.val)
termination_by a
decreasing_by have := k.isLt; omega

def liftMon (d : ι →₀ ℕ) : P (Idx n ι) :=
  ∑ b : Box n ι, (∏ i, red i (b i) (d i)) * X (.inr b)

def L (n : ℕ) (ι : Type) [Fintype ι] : P ι →ₗ[ℂ] P (Idx n ι) :=
  (basisMonomials ι ℂ).constr ℂ liftMon

def rel (b : Box n ι) (j : Idx n ι) : P (Idx n ι) :=
  L n ι (monomial (expOf b) 1 * gen move j) - X j * X (.inr b)

def Presentation : Prop :=
  (∀ p : P ι, (∀ g, rename (move g) p = p) ↔
    ∃ q : P (Idx n ι), aeval (gen move) q = p) ∧
  RingHom.ker (aeval (gen move)).toRingHom =
    Ideal.span (insert (L n ι 1 - 1) (Set.range fun t : Box n ι × Idx n ι =>
      rel move t.1 t.2))

theorem main : ∀ (n m : ℕ), 0 < n → 2 ≤ m →
    Presentation (fun (g : G n) (w : Fin m → Fin n) j => g (w j)) ∧
    Presentation (fun (g : G n) (s : Sym (Fin n) m) => Sym.map g s) := by sorry

end
end OMA.S_mo_92058_c2
