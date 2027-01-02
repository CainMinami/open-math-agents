-- corrects: arxiv-1807.09640
import Mathlib

/-!
Caradot's conjecture on singular configurations for the whole series A_(2r-1) - B_r - D_(r+2)

Antoine Caradot, "Root Systems and Quotients of Deformations of Simple Singularities",
https://arxiv.org/abs/1807.09640

Question (Conjecture 3.1): for the quotient, by the diagram symmetry, of the semiuniversal deformation of an
inhomogeneous simple singularity, "there exists a subset Theta of the set simple roots of Phi'" such that the singular
configurations of the fibres are exactly the types of the sub-root systems of Phi' that contain Theta and are
the full set of roots vanishing at a point h'. The paper proves it for B_2, B_3, C_3, F_4, G_2.

Partial answer: `main` proves the statement on singular configurations for type B_r, for every r ≥ 1, with
Phi' = D_(r+2) and Theta = {e_(r+1) - e_(r+2), e_(r+1) + e_(r+2)}, as in Table 4. For every monic P of degree r:
(1) the map `quot` identifies the fibre x y = P(z^2) modulo the symmetry with the surface
    W^2 + Z (X^2 - 4 (-1)^r P(Z)) = 0;
(2) P(Z) is the product of the Z - h_i^2 for some h in C^r;
(3) for each such h, the singular points of the surface correspond to mutually orthogonal pieces of
    phi' = {roots of D_(r+2) vanishing at (h, 0, 0)}, which together give all of phi', and the local type of
    each singular point (A_k, or D_m with m ≥ 3, where D_3 = A_3) is the type of its piece.
Any h in C^r occurs, so all these phi' are realised. Not covered: type C_r with r ≥ 4, which the paper leaves open
(C_3, F_4, G_2 are proved there). That the base change f of the conjecture, in flat coordinates, is P ↦ (h, 0, 0) up to the Weyl group is not proved,
only used as the dictionary. We did not check whether the case of general r is in the literature.

Modelling: the fibres of the B_r deformation are x y = P(z^2), with symmetry (x, y, z) ↦ ((-1)^r y, (-1)^r x, -z)
(proof of Theorem 2.3 in the paper). `LocalA k`, `LocalD m` are the normal forms c^2 + u a^2 + v b^(k+1) and
c^2 + u b a^2 + v b^(m-1) in local coordinates a, b, c at the point, with u, v units there.
The parent only inverted one explicit polynomial map in the case B_2.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1807_09640_c2

open MvPolynomial

/-- The fibre of the deformation of type `B_r` given by the monic polynomial `P` of degree `r`. -/
def fibre (P : Polynomial ℂ) : Set (ℂ × ℂ × ℂ) := {p | p.1 * p.2.1 = P.eval (p.2.2 ^ 2)}

/-- The diagram symmetry on the fibres. -/
def sym (r : ℕ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := ((-1) ^ r * p.2.1, (-1) ^ r * p.1, -p.2.2)

/-- The equation of the quotient surface, in the coordinates `X = X 0`, `W = X 1`, `Z = X 2`. -/
noncomputable def surface (r : ℕ) (P : Polynomial ℂ) : MvPolynomial (Fin 3) ℂ :=
  X 1 ^ 2 + X 2 * (X 0 ^ 2 - C (4 * (-1) ^ r) * Polynomial.aeval (X 2) P)

/-- The quotient map. -/
noncomputable def quot (r : ℕ) (p : ℂ × ℂ × ℂ) : Fin 3 → ℂ :=
  ![p.1 + (-1) ^ r * p.2.1, Complex.I * (p.2.2 * (p.1 - (-1) ^ r * p.2.1)), p.2.2 ^ 2]

/-- Singular points of the surface `F = 0`. -/
def singular (F : MvPolynomial (Fin 3) ℂ) : Set (Fin 3 → ℂ) :=
  {p | eval p F = 0 ∧ ∀ i, eval p (pderiv i F) = 0}

/-- `a, b, c` vanish at `p` and are local coordinates there. -/
def Coords (p : Fin 3 → ℂ) (a b c : MvPolynomial (Fin 3) ℂ) : Prop :=
  eval p a = 0 ∧ eval p b = 0 ∧ eval p c = 0 ∧
    (Matrix.of fun i j => eval p (pderiv j (![a, b, c] i))).det ≠ 0

/-- `F = 0` has a singularity of type `A_k` at `p`. -/
def LocalA (k : ℕ) (F : MvPolynomial (Fin 3) ℂ) (p : Fin 3 → ℂ) : Prop :=
  ∃ a b c u v, Coords p a b c ∧ eval p u ≠ 0 ∧ eval p v ≠ 0 ∧
    F = c ^ 2 + u * a ^ 2 + v * b ^ (k + 1)

/-- `F = 0` has a singularity of type `D_m` at `p`. -/
def LocalD (m : ℕ) (F : MvPolynomial (Fin 3) ℂ) (p : Fin 3 → ℂ) : Prop :=
  ∃ a b c u v, Coords p a b c ∧ eval p u ≠ 0 ∧ eval p v ≠ 0 ∧
    F = c ^ 2 + u * (b * a ^ 2) + v * b ^ (m - 1)

/-- The coordinates of `D_(r+2)`: the last two are the ones on which `Theta` lives. -/
abbrev Ix (r : ℕ) := Fin r ⊕ Fin 2

/-- The vector `± e_i`. -/
def e {r : ℕ} (i : Ix r) (s : ℤˣ) : Ix r → ℤ := Pi.single i (s : ℤ)

/-- The roots `± e_i ± e_j`, `i ≠ j`, of `D_(r+2)`. -/
def roots (r : ℕ) : Set (Ix r → ℤ) := {α | ∃ i j s t, i ≠ j ∧ α = e i s + e j t}

/-- The roots that vanish at the point `(h, 0, 0)`. -/
def vanishing {r : ℕ} (h : Fin r → ℂ) : Set (Ix r → ℤ) :=
  {α ∈ roots r | ∑ i, (α i : ℂ) * Sum.elim h 0 i = 0}

/-- A set of roots that is a root system of type `A_k`: all `g_a - g_b` for `k + 1` signed basis vectors. -/
def RootA {r : ℕ} (k : ℕ) (S : Set (Ix r → ℤ)) : Prop :=
  ∃ (i : Fin (k + 1) ↪ Ix r) (s : Fin (k + 1) → ℤˣ),
    S = {α | ∃ a b, a ≠ b ∧ α = e (i a) (s a) - e (i b) (s b)}

/-- A set of roots that is a root system of type `D_m`: all `± e_a ± e_b` for `m` basis vectors. -/
def RootD {r : ℕ} (m : ℕ) (S : Set (Ix r → ℤ)) : Prop :=
  ∃ i : Fin m ↪ Ix r, S = {α | ∃ a b s t, a ≠ b ∧ α = e (i a) s + e (i b) t}

theorem main : ∀ (r : ℕ) (P : Polynomial ℂ), 1 ≤ r → P.Monic → P.natDegree = r →
    (Set.image (quot r) (fibre P) = {q | eval q (surface r P) = 0} ∧
      ∀ p ∈ fibre P, sym r p ∈ fibre P ∧
        ∀ p' ∈ fibre P, quot r p = quot r p' ↔ p' = p ∨ p' = sym r p) ∧
    (∃ h : Fin r → ℂ, P = ∏ i, (Polynomial.X - Polynomial.C (h i ^ 2))) ∧
    ∀ h : Fin r → ℂ, P = ∏ i, (Polynomial.X - Polynomial.C (h i ^ 2)) →
      ∃ piece : (Fin 3 → ℂ) → Set (Ix r → ℤ),
        (∀ p ∈ singular (surface r P),
          (∃ k, 1 ≤ k ∧ LocalA k (surface r P) p ∧ RootA k (piece p)) ∨
          (∃ m, 3 ≤ m ∧ LocalD m (surface r P) p ∧ RootD m (piece p))) ∧
        (⋃ p ∈ singular (surface r P), piece p) = vanishing h ∧
        ∀ p ∈ singular (surface r P), ∀ q ∈ singular (surface r P), p ≠ q →
          ∀ α ∈ piece p, ∀ β ∈ piece q, ∑ i, α i * β i = 0 := by sorry

end OMA.S_arxiv_1807_09640_c2
