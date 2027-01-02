-- corrects: arxiv-2610.40235
import Mathlib

/-!
# Chiral Z_p Laurent-matrix construction, Toeplitz repair, and boundary determinant (Section 6)

Source: https://arxiv.org/abs/2610.40235 (Bowen Yang, *Three-dimensional
quantum cellular automata that are not stably circuits*, Section 6:
Lemma lem:matrix-isa, equation eq:tau-closed, Definition def:Zp,
Lemma lem:Zp-isa, Lemma lem:one-copy, equation eq:E, Lemma lem:toeplitz,
Lemma lem:normalized, Proposition prop:rho (algebraic half-plane identities),
and the algebraic core of Theorem thm:computation including det C_<2 = -x_1^-1).
Parent formalization: arxiv-2610.40235 (statement PR #144783 by @unbowedgod;
proof PR #145611 by @DanielZagaynov; shorter proof PR #239323 by @dreadloop).

Why corrected: The review (2026-12-13) flagged arxiv-2610.40235 because it
stated only the routine auxiliary identity N N' = N' N = 4 I from Lemma 6.3
(eqs. (4)-(5)), omitting the rest of Section 6. This corrected edition keeps
the parent definitions (Laurent, monomial, chiral, chiralAdjugate) and parent
two-sided product identity verbatim, and adds the full algebraic Section 6
pipeline leading to det C_<2 = -x_1^-1 (degree -1) and the non-squareness
of p^-1.

What this file states (for every odd prime p):
1. Parent verbatim: chiral p * chiralAdjugate p = 4 • 1 and
   chiralAdjugate p * chiral p = 4 • 1 over R_2 = ZMod p [x_1^+-1, x_2^+-1].
2. Lemma lem:matrix-isa and eq. eq:tau-closed: for any antihermitian
   invertible M in Mat_n(R_2), the block matrix H = [[1, 1], [M, -M]] has
   explicit inverse (1/2) [[1, M^-1], [1, -M^-1]], yielding the direct-sum
   decomposition R_2^{2n} = G + G' with G' = G^perp under the Laurent
   symplectic form lambda, and the Brauer swap matrix T_tau satisfies
   T_tau^2 = 1 and T_tau^dagger Lambda_2 T_tau = Lambda_2.
3. Lemma lem:Zp-isa and Lemma lem:one-copy (with eq. eq:E): for nonzero
   k in ZMod p, M = (k/2) N is antihermitian with inverse (2k)^-1 N';
   E_{2M} is a symplectic involution; the on-site map J is invertible,
   symplectic, and satisfies J T_tau J^-1 = 1 oplus E_{2M}.
4. Lemma lem:toeplitz: for R_1 = ZMod p [x_1^+-1] and F = R_1[x_2]^2 with
   sesquilinear pairing <f|g>, the Toeplitz map T(v) = pi(N' v) satisfies
   the explicit row formula, agrees with N' on x_2 F, is skew-adjoint
   (T^* = -T), is injective with image {w in F | f_- divides w_{0,1}} and
   explicit right inverse on that image, and has 1-dimensional cokernel
   F / range T linearly equivalent to ZMod p over ZMod p.
5. Lemma lem:normalized: with B(v) = v - x_1 v_{0,1} e and
   A(v) = T(v) + (f_+ v_{0,1} - v_{0,2}) e, we have T = B A, A is an
   R_1-linear bijection with explicit inverse eq:Ainv (agreeing with N' and
   (1/4) N on x_2 F), adjoint A^*(f) = -T(f) + <e|f> g, A e = (x_1^-1 f_+, -f_-),
   and A^{-*} e = (1/4)(A e - x_2 e), both in F_<2.
6. Proposition prop:rho (algebraic content) and eq. eq:CB: on F oplus F,
   rho(a, b) = (-(4k)^-1 A b, 4k A^{-*} a) is an R_1-linear bijection
   preserving the Laurent symplectic pairing, agrees with E on x_2^2 F oplus x_2^2 F,
   and satisfies rho^2(a, b) = (C a, C^{-*} b) where C = -A A^{-*} is an
   R_1-linear bijection satisfying C(B z) = z - x_1^-1 <A^{-*} e|z> A e,
   fixing x_2^2 F pointwise, and mapping F_<2 bijectively onto F_<2.
7. Algebraic core of Theorem thm:computation: in the basis
   (e, (0,1), x_2 e, x_2 (0,1)) of F_<2, the 4x4 matrix C_<2 of C|_{F_<2}
   and B_<2 = diag(f_-, 1, 1, 1) satisfy C_<2 B_<2 = 1 + u w^T,
   f_- det(C_<2) = 1 - x_1^-1, det(C_<2) = -x_1^-1, and p^-1 is not a
   square in Q.

Conventions: R_2 = AddMonoidAlgebra (ZMod p) (Z x Z); R_1 = AddMonoidAlgebra
(ZMod p) Z; F = Polynomial (R_1 p) x Polynomial (R_1 p); involution on R_1
and R_2 maps exponents i -> -i and (i, j) -> (-i, -j). Sesquilinear forms
are conjugate-linear in the first argument and linear in the second.

Not covered: C*-algebraic / operator-algebraic realization of Weyl algebras,
locality-preserving automorphisms, the GNVW index functor and Brauer group Br_2,
Corollary cor:one-copy, the index conclusion I(B_{p,k}) = [p] in
Theorem thm:computation, Remarks rem:3dqca and rem:haah-z3, Theorem thm:parity,
Proposition prop:repair, Corollary cor:parity, Theorem thm:main,
Corollary cor:inf-gen, Sections 7-8, and the open Conjecture conj:anyons
(that I(B) = [|M|] = [D_M^2] for a 2D invertible subalgebra hosting an
abelian anyon theory M).

Credit: @unbowedgod, @DanielZagaynov, @dreadloop, @yhay81
-/

noncomputable section

namespace OMA.S_arxiv_2610_40235_c2

open Polynomial

/-- Two-variable Laurent polynomial ring F_p[x_1^+-1, x_2^+-1] (parent verbatim). -/
abbrev Laurent (p : ℕ) := AddMonoidAlgebra (ZMod p) (ℤ × ℤ)

/-- Monomial x_1^i x_2^j in Laurent p (parent verbatim). -/
def monomial (p : ℕ) (i j : ℤ) : Laurent p :=
  AddMonoidAlgebra.single (i, j) 1

/-- The chiral 2x2 Laurent matrix N (parent verbatim). -/
def chiral (p : ℕ) : Matrix (Fin 2) (Fin 2) (Laurent p) :=
  let x := monomial p 1 0
  let xInv := monomial p (-1) 0
  let y := monomial p 0 1
  let yInv := monomial p 0 (-1)
  !![y - yInv, xInv * y + xInv + y - 1;
     -(x * yInv) - x - yInv + 1, xInv - x]

/-- The matrix N' satisfying N N' = N' N = 4 I (parent verbatim). -/
def chiralAdjugate (p : ℕ) : Matrix (Fin 2) (Fin 2) (Laurent p) :=
  let x := monomial p 1 0
  let xInv := monomial p (-1) 0
  let y := monomial p 0 1
  let yInv := monomial p 0 (-1)
  !![xInv - x, -(xInv * y + xInv + y - 1);
     x * yInv + x + yInv - 1, y - yInv]

/-- One-variable Laurent polynomial ring R = F_p[x_1^+-1]. -/
abbrev R1 (p : ℕ) := AddMonoidAlgebra (ZMod p) ℤ

/-- Monomial x_1^i in R1 p. -/
def mon1 (p : ℕ) (i : ℤ) : R1 p :=
  AddMonoidAlgebra.single i 1

/-- f_+ = 1 + x_1 in R1 p. -/
def fPlus (p : ℕ) : R1 p := 1 + mon1 p 1

/-- f_- = 1 - x_1 in R1 p. -/
def fMinus (p : ℕ) : R1 p := 1 - mon1 p 1

/-- Antipode involution f -> f(x_1^-1, x_2^-1) on R_2. -/
def bar2 (p : ℕ) : Laurent p ≃+* Laurent p :=
  AddMonoidAlgebra.mapDomainRingEquiv (ZMod p)
    (AddEquiv.neg (ℤ × ℤ))

/-- Antipode involution f -> f(x_1^-1) on R_1. -/
def bar1 (p : ℕ) : R1 p ≃+* R1 p :=
  AddMonoidAlgebra.mapDomainRingEquiv (ZMod p)
    (AddEquiv.neg ℤ)

/-- Conjugate transpose A^dagger = (bar2 A)^T of a matrix over R_2. -/
def dagger {p m n : ℕ} (A : Matrix (Fin m) (Fin n) (Laurent p)) :
    Matrix (Fin n) (Fin m) (Laurent p) :=
  Matrix.of fun i j => bar2 p (A j i)

/-- Standard symplectic matrix [[0, I_n], [-I_n, 0]] on R_2^{2n}. -/
def sympMat (p n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Laurent p) :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Block-diagonal two-copy symplectic matrix on R_2^{2n} x R_2^{2n}. -/
def sympMat2 (p n : ℕ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))
           ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) (Laurent p) :=
  Matrix.fromBlocks (sympMat p n) 0 0 (sympMat p n)

/-- Sesquilinear Laurent symplectic form lambda(u, v) = u_X^dagger v_Z - u_Z^dagger v_X. -/
def lambdaForm {p n : ℕ} (u v : Fin n ⊕ Fin n → Laurent p) : Laurent p :=
  (∑ i : Fin n, bar2 p (u (Sum.inl i)) * v (Sum.inr i)) -
  (∑ i : Fin n, bar2 p (u (Sum.inr i)) * v (Sum.inl i))

/-- Block matrix H = [[I, I], [M, -M]] of Lemma lem:matrix-isa. -/
def HMat {p n : ℕ} (M : Matrix (Fin n) (Fin n) (Laurent p)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Laurent p) :=
  Matrix.fromBlocks 1 1 M (-M)

/-- Inverse block matrix H^-1 = (1/2) [[I, M^-1], [I, -M^-1]]. -/
def HMatInv {p n : ℕ} (Minv : Matrix (Fin n) (Fin n) (Laurent p)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Laurent p) :=
  ((2 : ZMod p)⁻¹ : ZMod p) • Matrix.fromBlocks 1 Minv 1 (-Minv)

/-- Brauer swap matrix T_tau of equation eq:tau-closed. -/
def tauMat {p n : ℕ} (M Minv : Matrix (Fin n) (Fin n) (Laurent p)) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))
           ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) (Laurent p) :=
  ((2 : ZMod p)⁻¹ : ZMod p) • Matrix.fromBlocks
    (Matrix.fromBlocks 1 (-Minv) (-M) 1)
    (Matrix.fromBlocks 1 Minv M 1)
    (Matrix.fromBlocks 1 Minv M 1)
    (Matrix.fromBlocks 1 (-Minv) (-M) 1)

/-- Reduction matrix E_{M'} = [[0, -M'^-1], [-M', 0]] of eq:E. -/
def EMat {p n : ℕ} (M' M'inv : Matrix (Fin n) (Fin n) (Laurent p)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Laurent p) :=
  Matrix.fromBlocks 0 (-M'inv) (-M') 0

/-- On-site map D(v_X, v_Z) = ((1/2) v_X, v_Z) of Lemma lem:one-copy. -/
def DMat (p n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Laurent p) :=
  Matrix.fromBlocks (((2 : ZMod p)⁻¹ : ZMod p) • (1 : Matrix (Fin n) (Fin n) (Laurent p))) 0 0 1

/-- On-site symplectic intertwining matrix J of Lemma lem:one-copy. -/
def JMat (p n : ℕ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))
           ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) (Laurent p) :=
  Matrix.fromBlocks (DMat p n) (DMat p n) (DMat p n) (-DMat p n)

/-- Explicit inverse of JMat. -/
def JMatInv (p n : ℕ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))
           ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) (Laurent p) :=
  let Dinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Laurent p) :=
    Matrix.fromBlocks ((2 : ZMod p) • (1 : Matrix (Fin n) (Fin n) (Laurent p))) 0 0 1
  ((2 : ZMod p)⁻¹ : ZMod p) • Matrix.fromBlocks Dinv Dinv Dinv (-Dinv)

/-- The matrix M = (k/2) N of Definition def:Zp. -/
def chiralM (p : ℕ) (k : ZMod p) : Matrix (Fin 2) (Fin 2) (Laurent p) :=
  ((2 : ZMod p)⁻¹ * k) • chiral p

/-- Inverse matrix M^-1 = (2k)^-1 N' of Lemma lem:Zp-isa. -/
def chiralMInv (p : ℕ) (k : ZMod p) : Matrix (Fin 2) (Fin 2) (Laurent p) :=
  ((2 : ZMod p) * k)⁻¹ • chiralAdjugate p

/-- Upper half-plane module F = R_1[x_2]^2. -/
abbrev F (p : ℕ) := Polynomial (R1 p) × Polynomial (R1 p)

/-- Basis vector e = (1, 0)^T in F. -/
def eVec (p : ℕ) : F p := (1, 0)

/-- Vector g = (x_1^-1 f_+, -1)^T in Lemma lem:normalized(b). -/
def gVec (p : ℕ) : F p := (Polynomial.C (mon1 p (-1) * fPlus p), -1)

/-- Vector (f_+ - x_1 x_2, -x_1 f_-)^T appearing in eq:Ainv. -/
def hAinv (p : ℕ) : F p :=
  (Polynomial.C (fPlus p) - Polynomial.C (mon1 p 1) * Polynomial.X,
   Polynomial.C (-mon1 p 1 * fMinus p))

/-- Row j of v in F as a pair in R_1 x R_1. -/
def rowAt {p : ℕ} (v : F p) (j : ℕ) : R1 p × R1 p :=
  (v.1.coeff j, v.2.coeff j)

/-- Embed a single entry of R_1 into R_2 = R_1[x_2^+-1] at x_2^j. -/
def emb1 (p : ℕ) (r : R1 p) (j : ℤ) : Laurent p :=
  r.coeff.sum fun i c => AddMonoidAlgebra.single (i, j) c

/-- Embed F = R_1[x_2]^2 into R_2^2. -/
def embedF (p : ℕ) (v : F p) : Fin 2 → Laurent p :=
  ![v.1.sum fun j r => emb1 p r j, v.2.sum fun j r => emb1 p r j]

/-- Extract the coefficient of x_2^j (as an element of R_1) from an element of R_2. -/
def slice2 (p : ℕ) (f : Laurent p) (j : ℤ) : R1 p :=
  f.coeff.sum fun ab c => if ab.2 = j then AddMonoidAlgebra.single ab.1 c else 0

/-- Truncation pi discarding negative powers of x_2, mapping R_2^2 -> F. -/
def piF (p : ℕ) (w : Fin 2 → Laurent p) : F p :=
  let toPoly : Laurent p → Polynomial (R1 p) := fun f =>
    f.coeff.sum fun ab c =>
      if 0 ≤ ab.2 then Polynomial.monomial ab.2.toNat (AddMonoidAlgebra.single ab.1 c) else 0
  (toPoly (w 0), toPoly (w 1))

/-- Sesquilinear pairing <f | g> = sum_j bar1(f_j)^T g_j in R_1 on F. -/
def innerF (p : ℕ) (f g : F p) : R1 p :=
  ((f.1.support ∪ g.1.support).sum fun j => bar1 p (f.1.coeff j) * g.1.coeff j) +
  ((f.2.support ∪ g.2.support).sum fun j => bar1 p (f.2.coeff j) * g.2.coeff j)

/-- Multiplication by x_2 on F, whose image is x_2 F. -/
def mulX2 (p : ℕ) (v : F p) : F p :=
  (Polynomial.X * v.1, Polynomial.X * v.2)

/-- Support submodule F_<2 = R_1^2 + x_2 R_1^2. -/
def inFLt2 {p : ℕ} (v : F p) : Prop :=
  (∀ j : ℕ, 2 ≤ j → v.1.coeff j = 0 ∧ v.2.coeff j = 0)

/-- The Toeplitz operator T(v) = pi(N' v) on F. -/
def TOp (p : ℕ) (v : F p) : F p :=
  piF p (Matrix.mulVec (chiralAdjugate p) (embedF p v))

/-- The defect-normalization map B(v) = v - x_1 v_{0,1} e on F. -/
def BOp (p : ℕ) (v : F p) : F p :=
  (v.1 - Polynomial.C (mon1 p 1 * v.1.coeff 0), v.2)

/-- The repaired map A(v) = T(v) + (f_+ v_{0,1} - v_{0,2}) e on F. -/
def AOp (p : ℕ) (v : F p) : F p :=
  let c := fPlus p * v.1.coeff 0 - v.2.coeff 0
  let t := TOp p v
  (t.1 + Polynomial.C c, t.2)

/-- The explicit inverse A^-1(z) of equation eq:Ainv. -/
def AInvOp (p : ℕ) (z : F p) : F p :=
  let pz := piF p (Matrix.mulVec (chiral p) (embedF p z))
  let s := (4 : ZMod p)⁻¹
  let h := hAinv p
  (s • (pz.1 + Polynomial.C (z.1.coeff 0) * h.1),
   s • (pz.2 + Polynomial.C (z.1.coeff 0) * h.2))

/-- The adjoint A^*(f) = -T(f) + <e|f> g of Lemma lem:normalized(b). -/
def AStarOp (p : ℕ) (f : F p) : F p :=
  let t := TOp p f
  let g := gVec p
  (-t.1 + Polynomial.C (f.1.coeff 0) * g.1,
   -t.2 + Polynomial.C (f.1.coeff 0) * g.2)

/-- Explicit inverse A^{-*} of A^* on F. -/
def AStarInvOp (p : ℕ) (z : F p) : F p :=
  let pz := piF p (Matrix.mulVec (chiral p) (embedF p z))
  let s := (4 : ZMod p)⁻¹
  let ip := innerF p (hAinv p) z
  (s • (-pz.1 + Polynomial.C ip), s • (-pz.2))

/-- Half-plane map rho(a, b) = (-(4k)^-1 A b, 4k A^{-*} a) of Proposition prop:rho. -/
def rhoOp (p : ℕ) (k : ZMod p) (ab : F p × F p) : F p × F p :=
  let s := -((4 * k)⁻¹)
  let t := 4 * k
  let y := AOp p ab.2
  let z := AStarInvOp p ab.1
  ((s • y.1, s • y.2), (t • z.1, t • z.2))

/-- The upper-left block C = -A A^{-*} of rho^2 on F. -/
def COp (p : ℕ) (v : F p) : F p :=
  let y := AOp p (AStarInvOp p v)
  (-y.1, -y.2)

/-- The inverse C^-1 = -A^* A^-1 of C on F. -/
def CInvOp (p : ℕ) (v : F p) : F p :=
  let y := AStarOp p (AInvOp p v)
  (-y.1, -y.2)

/-- The conjugate-transpose inverse C^{-*} = -A^{-*} A of C on F. -/
def CStarInvOp (p : ℕ) (v : F p) : F p :=
  let y := AStarInvOp p (AOp p v)
  (-y.1, -y.2)

/-- Basis embedding Fin 4 -> F_<2 given by (e, (0,1), x_2 e, x_2 (0,1)). -/
def basisLt2 (p : ℕ) (i : Fin 4) : F p :=
  match i with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (Polynomial.X, 0)
  | 3 => (0, Polynomial.X)

/-- Coordinate extraction F -> (Fin 4 -> R_1) for the basis of F_<2. -/
def coordsLt2 (p : ℕ) (v : F p) : Fin 4 → R1 p :=
  ![v.1.coeff 0, v.2.coeff 0, v.1.coeff 1, v.2.coeff 1]

/-- The 4x4 matrix C_<2 of C|_{F_<2} in basis (e, (0,1), x_2 e, x_2 (0,1)). -/
def CLt2 (p : ℕ) : Matrix (Fin 4) (Fin 4) (R1 p) :=
  Matrix.of fun i j => coordsLt2 p (COp p (basisLt2 p j)) i

/-- The 4x4 diagonal matrix B_<2 = diag(f_-, 1, 1, 1). -/
def BLt2 (p : ℕ) : Matrix (Fin 4) (Fin 4) (R1 p) :=
  Matrix.diagonal ![fMinus p, 1, 1, 1]

/-- Full Section 6 algebraic theorem for the chiral Z_p construction. -/
theorem main :
    ∀ (p : ℕ) (_hp : p.Prime) (_hodd : Odd p),
      (chiral p * chiralAdjugate p = 4 • (1 : Matrix (Fin 2) (Fin 2) (Laurent p)) ∧
       chiralAdjugate p * chiral p = 4 • (1 : Matrix (Fin 2) (Fin 2) (Laurent p))) ∧
      (∀ (n : ℕ) (M Minv : Matrix (Fin n) (Fin n) (Laurent p)),
        dagger M = -M → M * Minv = 1 → Minv * M = 1 →
        HMat M * HMatInv Minv = 1 ∧
        HMatInv Minv * HMat M = 1 ∧
        (∀ u : Fin n ⊕ Fin n → Laurent p,
          ∃! gp : (Fin n → Laurent p) × (Fin n → Laurent p),
            u = Matrix.mulVec (HMat M) (Sum.elim gp.1 gp.2)) ∧
        (∀ g h : Fin n → Laurent p,
          lambdaForm (Matrix.mulVec (HMat M) (Sum.elim g 0))
                     (Matrix.mulVec (HMat M) (Sum.elim 0 h)) = 0) ∧
        (∀ w : Fin n ⊕ Fin n → Laurent p,
          (∀ g : Fin n → Laurent p,
            lambdaForm (Matrix.mulVec (HMat M) (Sum.elim g 0)) w = 0) ↔
          ∃ h : Fin n → Laurent p,
            w = Matrix.mulVec (HMat M) (Sum.elim 0 h)) ∧
        tauMat M Minv * tauMat M Minv = 1 ∧
        Matrix.of (fun i j => bar2 p (tauMat M Minv j i)) * sympMat2 p n * tauMat M Minv =
          sympMat2 p n) ∧
      (∀ k : ZMod p, k ≠ 0 →
        let M := chiralM p k
        let Minv := chiralMInv p k
        let E := EMat (2 • M) (((2 : ZMod p)⁻¹) • Minv)
        let J := JMat p 2
        let Jinv := JMatInv p 2
        dagger M = -M ∧ M * Minv = 1 ∧ Minv * M = 1 ∧
        E = Matrix.fromBlocks 0 (-((4 * k)⁻¹ • chiralAdjugate p)) (-(k • chiral p)) 0 ∧
        E * E = 1 ∧
        Matrix.of (fun i j => bar2 p (E j i)) * sympMat p 2 * E = sympMat p 2 ∧
        J * Jinv = 1 ∧ Jinv * J = 1 ∧
        Matrix.of (fun i j => bar2 p (J j i)) * sympMat2 p 2 * J = sympMat2 p 2 ∧
        J * tauMat M Minv * Jinv = Matrix.fromBlocks 1 0 0 E) ∧
      ((∀ (v : F p) (j : ℕ),
          let vm1 : R1 p := if j = 0 then 0 else v.2.coeff (j - 1)
          (TOp p v).1.coeff j =
            mon1 p (-1) * (fPlus p * fMinus p * v.1.coeff j - fMinus p * v.2.coeff j -
              fPlus p * vm1) ∧
          (TOp p v).2.coeff j =
            -fMinus p * v.1.coeff j + fPlus p * v.1.coeff (j + 1) -
              v.2.coeff (j + 1) + vm1) ∧
       (∀ v : F p, embedF p (TOp p (mulX2 p v)) =
          Matrix.mulVec (chiralAdjugate p) (embedF p (mulX2 p v))) ∧
       (∀ f g : F p, innerF p (TOp p f) g = -innerF p f (TOp p g)) ∧
       (∀ v : F p, TOp p v = 0 → v = 0) ∧
       (∀ w : F p, (∃ v : F p, TOp p v = w) ↔ (∃ r : R1 p, w.1.coeff 0 = fMinus p * r)) ∧
       (∀ w : F p, ∀ r : R1 p, w.1.coeff 0 = fMinus p * r →
          let pw := piF p (Matrix.mulVec (chiral p) (embedF p w))
          let v : F p := ((4 : ZMod p)⁻¹ • (pw.1 + Polynomial.C (fPlus p * r)),
                          (4 : ZMod p)⁻¹ • pw.2)
          TOp p v = w) ∧
       (∃ (rng : Submodule (ZMod p) (F p)),
          (∀ w : F p, w ∈ rng ↔ ∃ v : F p, TOp p v = w) ∧
          Nonempty ((F p ⧸ rng) ≃ₗ[ZMod p] ZMod p))) ∧
      ((∀ v : F p, TOp p v = BOp p (AOp p v)) ∧
       (∀ v : F p, AInvOp p (AOp p v) = v) ∧
       (∀ z : F p, AOp p (AInvOp p z) = z) ∧
       (∀ v : F p, embedF p (AOp p (mulX2 p v)) =
          Matrix.mulVec (chiralAdjugate p) (embedF p (mulX2 p v))) ∧
       (∀ z : F p, embedF p (AInvOp p (mulX2 p z)) =
          (4 : ZMod p)⁻¹ • Matrix.mulVec (chiral p) (embedF p (mulX2 p z))) ∧
       (∀ f v : F p, innerF p (AStarOp p f) v = innerF p f (AOp p v)) ∧
       (∀ f z : F p, innerF p (AStarInvOp p f) z = innerF p f (AInvOp p z)) ∧
       AOp p (eVec p) = (Polynomial.C (mon1 p (-1) * fPlus p), Polynomial.C (-fMinus p)) ∧
       AStarInvOp p (eVec p) =
          ((4 : ZMod p)⁻¹ • ((AOp p (eVec p)).1 - Polynomial.X),
           (4 : ZMod p)⁻¹ • (AOp p (eVec p)).2) ∧
       inFLt2 (AOp p (eVec p)) ∧ inFLt2 (AStarInvOp p (eVec p))) ∧
      (∀ k : ZMod p, k ≠ 0 →
        (∀ a₁ b₁ a₂ b₂ : F p,
          innerF p (rhoOp p k (a₁, b₁)).1 (rhoOp p k (a₂, b₂)).2 -
          innerF p (rhoOp p k (a₁, b₁)).2 (rhoOp p k (a₂, b₂)).1 =
            innerF p a₁ b₂ - innerF p b₁ a₂) ∧
        (∀ a b : F p,
          let E := EMat (2 • chiralM p k) (((2 : ZMod p)⁻¹) • chiralMInv p k)
          let ab2 := (mulX2 p (mulX2 p a), mulX2 p (mulX2 p b))
          let rab := rhoOp p k ab2
          Sum.elim (embedF p rab.1) (embedF p rab.2) =
            Matrix.mulVec E (Sum.elim (embedF p ab2.1) (embedF p ab2.2))) ∧
        (∀ a b : F p, rhoOp p k (rhoOp p k (a, b)) = (COp p a, CStarInvOp p b)) ∧
        (∀ f z : F p, innerF p (CStarInvOp p f) z = innerF p f (CInvOp p z)) ∧
        (∀ v : F p, CInvOp p (COp p v) = v) ∧
        (∀ v : F p, COp p (CInvOp p v) = v) ∧
        (∀ z : F p,
          let ip := innerF p (AStarInvOp p (eVec p)) z
          let ae := AOp p (eVec p)
          COp p (BOp p z) =
            (z.1 - Polynomial.C (mon1 p (-1) * ip) * ae.1,
             z.2 - Polynomial.C (mon1 p (-1) * ip) * ae.2)) ∧
        (∀ v : F p, COp p (mulX2 p (mulX2 p v)) = mulX2 p (mulX2 p v)) ∧
        (∀ v : F p, inFLt2 v → inFLt2 (COp p v) ∧ inFLt2 (CInvOp p v))) ∧
      (let u : Fin 4 → R1 p := fun i => -mon1 p (-1) * coordsLt2 p (AOp p (eVec p)) i
       let w : Fin 4 → R1 p := fun i => bar1 p (coordsLt2 p (AStarInvOp p (eVec p)) i)
       CLt2 p * BLt2 p = 1 + Matrix.vecMulVec u w ∧
       fMinus p * (CLt2 p).det = 1 - mon1 p (-1) ∧
       (CLt2 p).det = -mon1 p (-1) ∧
       ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ)⁻¹) := by
  sorry

end OMA.S_arxiv_2610_40235_c2
