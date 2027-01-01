-- corrects: mo-393769
import Mathlib

/-!
MathOverflow 393769. We use quotient projectivization over ℂ. In Cox coordinates
(U,V; Xᵢ) the two degrees are (1,0) for U,V and (-dᵢ,1) for Xᵢ.
Thus Index parametrizes the entire monomial basis of bidegree (0,m).
Base loci are set theoretic on nonzero representatives. At a least-degree
coordinate j the gaps dᵢ-dⱼ give intrinsic weights on the affine fiber chart.

The proposed Du Val conclusion is false. We rule out even contact equivalence
of third jets with any ADE equation. This uses the normal forms themselves,
without assuming a Newton criterion or a classification of resolutions.
-/

namespace OMA.S_mo_393769_c2
noncomputable section
open Polynomial
variable {r : ℕ}

structure Index (d : Fin r → ℤ) (m : ℕ) where
  a : Fin r → ℕ
  s : ℕ
  t : ℕ
  degree : ∑ i, a i = m
  balance : (s : ℤ) + t = ∑ i, d i * (a i : ℤ)

def sectionValue {d : Fin r → ℤ} {m : ℕ} (c : Index d m →₀ ℂ)
    (p q : ℂ) (z : Fin r → ℂ) : ℂ :=
  c.sum fun b k => k * (p ^ b.s * q ^ b.t) * ∏ i, z i ^ b.a i

def base (d : Fin r → ℤ) (m : ℕ) (p q : ℂ) (z : Fin r → ℂ) : Prop :=
  ∀ c : Index d m →₀ ℂ, sectionValue c p q z = 0

def split4 : Fin 4 → ℤ := ![0, 0, -1, 1]

abbrev P := Polynomial ℂ
abbrev V := Fin 3 → ℂ

/-- The same complete system evaluated on polynomial arcs in the fiber. -/
def arcValue {d : Fin r → ℤ} {m : ℕ} (c : Index d m →₀ ℂ)
    (p q : ℂ) (z : Fin r → P) : P :=
  c.sum fun b k => C (k * (p ^ b.s * q ^ b.t)) * ∏ i, z i ^ b.a i

/-- Fiber equation on X₂ = 1 evaluated along a polynomial arc. -/
def localEq (c : Index split4 4 →₀ ℂ) (p q : ℂ) (x y z : P) : P :=
  arcValue c p q ![x,y,1,z]

inductive ADE
  | A (n : ℕ)
  | D (n : ℕ)
  | E6 | E7 | E8

/-- A n denotes A_(n+1), D n denotes D_(n+4). -/
def normal : ADE → P → P → P → P
  | .A n, x, y, z => x*y + z^(n+2)
  | .D n, x, y, z => x^2 + y^2*z + z^(n+3)
  | .E6, x, y, z => x^2 + y^3 + z^4
  | .E7, x, y, z => x^2 + y^3 + y*z^3
  | .E8, x, y, z => x^2 + y^3 + z^5

/-- A formal series starting in degree k, by homogeneous components. -/
abbrev Tail (k : ℕ) :=
  (n : ℕ) → {F : MvPolynomial (Fin 3) ℂ // F.IsHomogeneous (n+k)}

/-- Evaluate the tail on T times a polynomial vector, omitting the factor T^k.
Keeping N components suffices for every calculation modulo T^N. -/
def along {k : ℕ} (F : Tail k) (N : ℕ) (a : Fin 3 → P) : P :=
  ∑ n ∈ Finset.range N, X^n * MvPolynomial.eval₂ C a (F n).val

/-- The linear part applied coefficientwise to an arc. -/
def lin (L : V ≃ₗ[ℂ] V) (a : Fin 3 → P) (i : Fin 3) : P :=
  C (L ![1,0,0] i) * a 0 + C (L ![0,1,0] i) * a 1 + C (L ![0,0,1] i) * a 2

/-- Formal contact equivalence to an ADE normal form. The change of variables
has invertible linear term L and arbitrary terms of degrees ≥ 2. The unit has
nonzero constant u and arbitrary positive-degree terms. Equality is tested
modulo every power of T on all arcs through zero. Already the straight lines
detect each homogeneous component since ℂ is infinite. -/
def duVal (f : P → P → P → P) : Prop :=
  ∃ (g : ADE) (L : V ≃ₗ[ℂ] V) (R : Fin 3 → Tail 2) (u : ℂ) (U : Tail 1),
    u ≠ 0 ∧ ∀ (N : ℕ) (a : Fin 3 → P),
      let y := fun i => X * lin L a i + X^2 * along (R i) N a
      X^N ∣ f (y 0) (y 1) (y 2) -
        (C u + X * along U N a) * normal g (X*a 0) (X*a 1) (X*a 2)

/-- The arc estimate applies to every splitting type, in particular when
m = r and ∑ dᵢ = 0. Choose weights wᵢ with e wᵢ ≥ dᵢ - dⱼ. At a minimum
j one can take the exact gaps with e = 1, or ordinary transverse weights
with e the spread of the degrees. In the example these give weighted
order ≥ 4 and ordinary order ≥ 2 (singularity), respectively. -/
theorem main :
    (∀ (r : ℕ) (d : Fin r → ℤ) (m : ℕ), 0 < m →
      ∀ p q : ℂ, p ≠ 0 ∨ q ≠ 0 → ∀ z : Fin r → ℂ,
      base d m p q z ↔ ∀ i, 0 ≤ d i → z i = 0) ∧
    (∀ (r : ℕ) (d : Fin r → ℤ) (m : ℕ) (j : Fin r) (w : Fin r → ℕ) (e k : ℕ),
      0 < e → (∀ i, d i - d j ≤ (e : ℤ) * w i) → (e : ℤ) * k ≤ -(m : ℤ) * d j →
      ∀ (c : Index d m →₀ ℂ) (p q : ℂ) (z : Fin r → P),
        X^k ∣ arcValue c p q (fun i => X^(w i) * z i)) ∧
    (∀ p q : ℂ, p ≠ 0 ∨ q ≠ 0 → ∀ z : Fin 4 → ℂ,
      base split4 4 p q z ↔ z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0) ∧
    (∀ (c : Index split4 4 →₀ ℂ) (p q : ℂ), p ≠ 0 ∨ q ≠ 0 →
      ∀ x y z : P, X^2 ∣ localEq c p q (X*x) (X*y) (X*z) ∧
        X^4 ∣ localEq c p q (X*x) (X*y) (X^2*z)) ∧
    (∀ (c : Index split4 4 →₀ ℂ) (p q : ℂ), p ≠ 0 ∨ q ≠ 0 →
      ¬ duVal (localEq c p q)) := by sorry

end
end OMA.S_mo_393769_c2
