-- corrects: arxiv-2611.14502
import Mathlib

/-!
# Hypergeometric congruences, Riccati equation, and root structure of B_p (Section 6)

Source: https://arxiv.org/abs/2611.14502 (Abdellah Sebbar and Khalil Besrour,
Zeros of Katz's p-adic Eisenstein series E2: hypergeometric congruences and
isogenies, Section 5 identity eq:LMidentity and Section 6: Lemma
lem:coefftrunc, Proposition prop:DworkModp, Definition def:Bpoly, Proposition
prop:ABreduction, Corollary cor:RiccatiFinite, Proposition prop:Bbasic,
Proposition prop:Bsimple, and the elliptic-point divisibilities and
multiplicities of Corollary cor:rootStructure (ii)-(iii) and Proposition
prop:CMzeros at j = 0 and j = 1728).
Parent formalization: arxiv-2611.14502 (statement PR #131124 by @dogaozden;
proof PR #203805 by @kaceymon).

Why corrected: The review (2026-12-13) flagged arxiv-2611.14502 because it
formalized only Proposition prop:DworkModp (F(lambda) = H_p(lambda) F(lambda^p)
in F_p[[lambda]]). This corrected edition retains the parent definitions and
statement verbatim and adds the algebraic core of Section 6 for every prime
p >= 5.

What this file states (for every prime p >= 5, with r = (p - 1) / 2):
1. Parent verbatim (Proposition prop:DworkModp, eq:DworkModp):
   F(lambda) = H_p(lambda) F(lambda^p) in PowerSeries (ZMod p).
2. Lemma lem:coefftrunc: for 0 <= k <= r, coeffF p k = binom(r, k)^2 in ZMod p;
   for r < k < p, coeffF p k = 0.
3. Identity eq:LMidentity: 4 L^3 - M^2 = 27 D in (ZMod p)[X], where
   L = X^2 - X + 1, M = (X + 1)(X - 2)(2X - 1), and D = X^2 (1 - X)^2.
4. Legendre Picard-Fuchs equation mod p for H_p:
   X (1 - X) H_p'' + (1 - 2X) H_p' - (1/4) H_p = 0.
5. Endpoint values and symmetries of H_p:
   H_p(0) = 1, H_p(1) = (-1)^r, H_p(1 - X) = (-1)^r H_p(X), and H_p.reverse = H_p.
6. H_p is monic of degree r and squarefree over ZMod p.
7. Proposition prop:ABreduction (eq:ABreduction):
   A(lambda) = B_p(lambda) F(lambda^p) in PowerSeries (ZMod p), where
   D = (1 - 2X) + 6X(1 - X) d/dX, A = D(F), and B_p = D(H_p).
8. Corollary cor:RiccatiFinite (cleared-denominator polynomial form of
   eq:RiccatiFinite):
   6X(1 - X)(B_p' H_p - B_p H_p') = -B_p^2 + 2(1 - 2X) B_p H_p - L H_p^2.
9. Proposition prop:Bbasic: B_p is monic of degree (p + 1) / 2 and coprime
   to H_p.
10. Proposition prop:Bsimple: over any field extension K of ZMod p, every root
    alpha of B_p with alpha not in {0, 1} and L(alpha) != 0 is simple.
11. Elliptic-point divisibilities and multiplicities (corresponding to
    Corollary cor:rootStructure (ii)-(iii)):
    - p % 3 = 2 -> L | H_p;
    - p % 3 = 1 -> L^2 | B_p, not (L^3 | B_p), and IsCoprime L H_p;
    - p % 4 = 3 -> M | H_p;
    - p % 4 = 1 -> M | B_p, IsCoprime M H_p, and IsCoprime M B_p'.

Conventions: F_p[[lambda]] is PowerSeries (ZMod p); F_p[lambda] is
Polynomial (ZMod p); the differential operator D uses PowerSeries.derivative
and Polynomial.derivative.

Not covered: The modular-form and Katz q-expansion identifications
(Proposition prop:E2Hypergeom, Proposition prop:HasseLegendre, Theorem
thm:KatzRatio, Lemma lem:HassePullback, Theorem thm:mainFactorization, and
Corollary cor:rootStructure (i)), the higher Dwork approximations and p-adic
lifting of Section 7, the global algebraic-zero results of later sections,
and the open question quoted in the catalogue on whether a non-CM zero can
have an algebraic j-invariant.

Credit: @dogaozden, @kaceymon, @yhay81
-/

namespace OMA.S_arxiv_2611_14502_c2

open PowerSeries

/-- The reduction mod `p` of `a_n = binom(2n,n)^2 / 16^n`. -/
def coeffF (p n : ℕ) : ZMod p := ((n.centralBinom : ℕ) : ZMod p) ^ 2 * ((16 : ZMod p) ^ n)⁻¹

/-- `F(λ) = ₂F₁(1/2,1/2;1;λ)` reduced mod `p`. -/
def F (p : ℕ) : PowerSeries (ZMod p) := PowerSeries.mk (coeffF p)

/-- `F(λ^p)`: coefficient `a_m` at `λ^{pm}`, and `0` at exponents not divisible by `p`. -/
def Fpow (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n => if p ∣ n then coeffF p (n / p) else 0

/-- The Deuring polynomial `H_p(λ) = ∑_{k=0}^{r} binom(r,k)^2 λ^k` with `r = (p-1)/2`. -/
noncomputable def H (p : ℕ) : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
    Polynomial.C (((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2) * Polynomial.X ^ k

/-- `L(λ) = λ^2 - λ + 1` (equation `eq:LMD`). -/
noncomputable def Lpoly (p : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ 2 - Polynomial.X + 1

/-- `M(λ) = (λ + 1)(λ - 2)(2λ - 1)` (equation `eq:LMD`). -/
noncomputable def Mpoly (p : ℕ) : Polynomial (ZMod p) :=
  (Polynomial.X + 1) * (Polynomial.X - 2) * (2 * Polynomial.X - 1)

/-- `D(λ) = λ^2 (1 - λ)^2` (equation `eq:LMD`). -/
noncomputable def Dpoly (p : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2

/-- The differential operator `(1 - 2λ) + 6λ(1 - λ) d/dλ` on `PowerSeries (ZMod p)`. -/
noncomputable def Dps (p : ℕ) (f : PowerSeries (ZMod p)) : PowerSeries (ZMod p) :=
  (1 - 2 * PowerSeries.X) * f +
    6 * PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative (ZMod p) f

/-- `A(λ) = D(F(λ))` reduced mod `p` (equation `eq:Adef`). -/
noncomputable def A (p : ℕ) : PowerSeries (ZMod p) := Dps p (F p)

/-- `B_p(λ) = (1 - 2λ) H_p(λ) + 6λ(1 - λ) H_p'(λ)` (Definition `def:Bpoly`). -/
noncomputable def B (p : ℕ) : Polynomial (ZMod p) :=
  (1 - 2 * Polynomial.X) * H p +
    6 * Polynomial.X * (1 - Polynomial.X) * (H p).derivative

/-- Hypergeometric congruences, Riccati identity, and root structure of `H_p` and `B_p`. -/
theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p →
    F p = (H p : PowerSeries (ZMod p)) * Fpow p ∧
    (∀ k : ℕ, k < p →
      coeffF p k =
        if k ≤ (p - 1) / 2 then ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 else 0) ∧
    4 * Lpoly p ^ 3 - Mpoly p ^ 2 = 27 * Dpoly p ∧
    Polynomial.X * (1 - Polynomial.X) * (H p).derivative.derivative +
      (1 - 2 * Polynomial.X) * (H p).derivative -
      Polynomial.C ((4 : ZMod p)⁻¹) * H p = 0 ∧
    (H p).eval 0 = 1 ∧
    (H p).eval 1 = (-1 : ZMod p) ^ ((p - 1) / 2) ∧
    (H p).comp (1 - Polynomial.X) = Polynomial.C ((-1 : ZMod p) ^ ((p - 1) / 2)) * H p ∧
    (H p).reverse = H p ∧
    (H p).Monic ∧
    (H p).natDegree = (p - 1) / 2 ∧
    Squarefree (H p) ∧
    A p = (B p : PowerSeries (ZMod p)) * Fpow p ∧
    6 * Polynomial.X * (1 - Polynomial.X) * ((B p).derivative * H p - B p * (H p).derivative) =
      -(B p) ^ 2 + 2 * (1 - 2 * Polynomial.X) * B p * H p - Lpoly p * (H p) ^ 2 ∧
    (B p).Monic ∧
    (B p).natDegree = (p + 1) / 2 ∧
    IsCoprime (B p) (H p) ∧
    (∀ (K : Type) [Field K] [Algebra (ZMod p) K] (α : K),
      Polynomial.aeval α (B p) = 0 →
      α ≠ 0 → α ≠ 1 →
      Polynomial.aeval α (Lpoly p) ≠ 0 →
      Polynomial.aeval α (B p).derivative ≠ 0) ∧
    (p % 3 = 2 → Lpoly p ∣ H p) ∧
    (p % 3 = 1 →
      Lpoly p ^ 2 ∣ B p ∧ ¬ Lpoly p ^ 3 ∣ B p ∧ IsCoprime (Lpoly p) (H p)) ∧
    (p % 4 = 3 → Mpoly p ∣ H p) ∧
    (p % 4 = 1 →
      Mpoly p ∣ B p ∧ IsCoprime (Mpoly p) (H p) ∧ IsCoprime (Mpoly p) (B p).derivative) := by
  sorry

end OMA.S_arxiv_2611_14502_c2
