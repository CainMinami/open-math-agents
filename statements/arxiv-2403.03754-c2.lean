-- corrects: arxiv-2403.03754
import Mathlib

/-!
Twisted knots and the perturbed Alexander invariant (Joe Boninger), https://arxiv.org/abs/2403.03754
Credit: @Harry-Jing

What the source asks. The paper studies the perturbed Alexander invariant `ρ₁` of Bar-Natan and van der Veen under
twisting. It determines the asymptotic growth rate of `ρ₁` for twisted families, with the (2,q)-torus knots as its
motivating example (Theorem 1.2, label `thm:example`), conjectures (Conjecture `conj:positivity`) that for every
positive knot the perturbed Conway invariant `δ₁` has only coefficients that are negative or zero, and asks for a closed
formula for `ρ₁` of torus knots (Problem `prob:tk`).

What this edition states: a PARTIAL answer, for the family of (2,2t+1)-torus knots, `t = 0, 1, 2, …`, with `ρ₁` defined
for an arbitrary upright long knot diagram exactly as in the paper (Definition `def:rho`, through the Green's matrix
`G = (I - A)⁻¹`). There are Laurent polynomials `ρ t` over the integers, equal to `ρ₁(T(2,2t+1))`, such that
1. (closed formula, the two-strand case of Problem `prob:tk`)
   `(1+T)² T^{2t} ρ₁ = -t (1 + T^{4t+2}) + ∑_{k=1}^{2t} T^{2k}`;
2. (Theorem 1.2 of the paper, by Boninger) `d_t = T^{2t} (T² ρ₁(T(2,2t+3)) - ρ₁(T(2,2t+1)))` stabilizes positively, as
   `t → ∞`, to the rational function `-1/(1+T)²`;
3. (the positivity conjecture for this infinite family) the perturbed Conway invariant `δ₁(T(2,2t+1))` exists as an
   integer polynomial in `z`, and all its coefficients are negative or zero.
Item 2 is the paper's result. Items 1 and 3 are not stated in the paper (it reports a direct check of the conjecture for
knots with up to 10 crossings); they are derived here by the same computation.

The earlier statement gave only the Burau matrix of one full twist, an auxiliary proposition that mentions neither `ρ₁`
nor any knot.

NOT covered: the positivity conjecture for other positive knots (the conjecture itself is not settled here), a closed formula for torus knots on
three or more strands, the general growth theorem (Theorem 1.1) for other twisted families, and the invariance of `ρ₁`
under change of diagram (a theorem of Bar-Natan and van der Veen): `ρ₁(T(2,2t+1))` is computed here from the standard
diagram, the closure of the 2-braid `σ₁^{2t+1}` cut open at its outer strand. All `2t+1` crossings of that diagram are
positive, so these are positive knots.

Conventions. The paper's strands `1, …, 2n+1` are `0, …, 2n` here. Incoming strands are indexed by `Fin (2n)`; such an
`i` is the strand `i.castSucc` and the paper's `i⁺ = i + 1` is `i.succ`. Rational functions live in `RatFunc ℚ`, whose
variable `RatFunc.X` is the paper's `T`. The exponent `(-φ(D) - w(D))/2` is an integer division that is exact for a
knot diagram; for the diagrams used here it equals `-t`.
-/

namespace OMA.S_arxiv_2403_03754_c2

open LaurentPolynomial Polynomial

/-- The combinatorial data of an upright long knot diagram with `n` crossings, whose strands are labelled `0, …, 2n`
consecutively along the knot. The crossing `c` is the triple (sign, incoming over-strand, incoming under-strand), and
`turning k` is the turning number `φ_k` of the strand `k` (counterclockwise turns minus clockwise turns). -/
structure UprightDiagram (n : ℕ) where
  /-- the sign `σ` of a crossing -/
  sign : Fin n → ℤˣ
  /-- the label `i` of the incoming over-strand of a crossing -/
  overIn : Fin n → Fin (2 * n)
  /-- the label `j` of the incoming under-strand of a crossing -/
  underIn : Fin n → Fin (2 * n)
  /-- the turning number `φ_k` of a strand -/
  turning : Fin (2 * n + 1) → ℤ

/-- The transition matrix `A = ∑_c A_c`. For a crossing `c = (σ, i, j)` the matrix `A_c` has the entries `T^σ` at
`(i, i⁺)`, `1 - T^σ` at `(i, j⁺)`, `1` at `(j, j⁺)`, and `0` elsewhere. -/
noncomputable def transition {n : ℕ} (D : UprightDiagram n) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RatFunc ℚ) :=
  ∑ c : Fin n,
    (Matrix.single (D.overIn c).castSucc (D.overIn c).succ (RatFunc.X ^ ((D.sign c : ℤˣ) : ℤ))
      + Matrix.single (D.overIn c).castSucc (D.underIn c).succ (1 - RatFunc.X ^ ((D.sign c : ℤˣ) : ℤ))
      + Matrix.single (D.underIn c).castSucc (D.underIn c).succ 1)

/-- The Green's matrix `G = (I - A)⁻¹`. -/
noncomputable def green {n : ℕ} (D : UprightDiagram n) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RatFunc ℚ) :=
  (1 - transition D)⁻¹

/-- The writhe `w(D)`, the sum of the signs of the crossings. -/
def writhe {n : ℕ} (D : UprightDiagram n) : ℤ := ∑ c, ((D.sign c : ℤˣ) : ℤ)

/-- The total turning number `φ(D)`. -/
def totalTurning {n : ℕ} (D : UprightDiagram n) : ℤ := ∑ k, D.turning k

/-- The symmetrized Alexander polynomial `Δ = T^{(-φ(D) - w(D))/2} det(I - A)`. -/
noncomputable def alexander {n : ℕ} (D : UprightDiagram n) : RatFunc ℚ :=
  RatFunc.X ^ ((-totalTurning D - writhe D) / 2) * (1 - transition D).det

/-- The contribution of a crossing `c = (σ, i, j)`:
`R₁(c) = σ (g_{ji} (g_{j⁺,j} + g_{j,j⁺} - g_{ij}) - g_{ii} (g_{j,j⁺} - 1) - 1/2)`. -/
noncomputable def R1 {n : ℕ} (D : UprightDiagram n) (c : Fin n) : RatFunc ℚ :=
  (((D.sign c : ℤˣ) : ℤ) : RatFunc ℚ) *
    (green D (D.underIn c).castSucc (D.overIn c).castSucc *
        (green D (D.underIn c).succ (D.underIn c).castSucc + green D (D.underIn c).castSucc (D.underIn c).succ
          - green D (D.overIn c).castSucc (D.underIn c).castSucc)
      - green D (D.overIn c).castSucc (D.overIn c).castSucc * (green D (D.underIn c).castSucc (D.underIn c).succ - 1)
      - 1 / 2)

/-- The perturbed Alexander invariant
`ρ₁ = Δ² (∑_c R₁(c) - ∑_k φ_k (g_{kk} - 1/2))`, as a rational function of `T`. -/
noncomputable def rho1 {n : ℕ} (D : UprightDiagram n) : RatFunc ℚ :=
  alexander D ^ 2 * (∑ c, R1 D c - ∑ k, (D.turning k : RatFunc ℚ) * (green D k k - 1 / 2))

/-- The standard upright long knot diagram of the torus knot `T(2,2t+1)`: the braid `σ₁^{2t+1}` on two upward strands,
closed up on the right by one arc and cut open on the left. With `q = 2t+1`, the knot first runs up through the `q`
positive crossings along the strands `0, …, q`, turns once clockwise along the closing arc, which is the strand `q`, and
then runs up through the same crossings along the strands `q, …, 2q`. At the crossing number `c = 0, …, q-1` the two
incoming strands are `c` and `q + c`; the over-strand is the one on the left, which is `c` for even `c` and `q + c` for
odd `c`. -/
def torusDiagram (t : ℕ) : UprightDiagram (2 * t + 1) where
  sign := fun _ => 1
  overIn := fun c => if (c : ℕ) % 2 = 0 then ⟨c, by omega⟩ else ⟨2 * t + 1 + c, by omega⟩
  underIn := fun c => if (c : ℕ) % 2 = 0 then ⟨2 * t + 1 + c, by omega⟩ else ⟨c, by omega⟩
  turning := fun k => if (k : ℕ) = 2 * t + 1 then -1 else 0

/-- The variable of `RatFunc ℚ` as a unit. -/
noncomputable def varUnit : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- A Laurent polynomial over the integers as a rational function, `T ↦ RatFunc.X`. -/
noncomputable def toRat : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) varUnit

/-- The normalized differences `d_t = T^{t n (n-1)} (T^{n (n-1)} ρ₁(K_{t+1}) - ρ₁(K_t))` of a family twisted along `n`
strands. -/
noncomputable def growth (n : ℤ) (ρ : ℕ → ℤ[T;T⁻¹]) (t : ℕ) : ℤ[T;T⁻¹] :=
  T (t * n * (n - 1)) * (T (n * (n - 1)) * ρ (t + 1) - ρ t)

/-- The sequence `p` of Laurent polynomials stabilizes positively, with limit (the Laurent expansion at `T = 0` of) the
rational function `f`: for every `r₀` there is a `t₀` such that for all `t ≥ t₀` and all `r ≤ r₀` the coefficient of
`T^r` in `p t` is the coefficient of `T^r` in `f`. -/
def StabilizesTo (p : ℕ → ℤ[T;T⁻¹]) (f : RatFunc ℚ) : Prop :=
  ∀ r₀ : ℤ, ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ r ≤ r₀, (((p t).coeff r : ℤ) : ℚ) = (f : LaurentSeries ℚ).coeff r

/-- `δ` is the perturbed Conway invariant attached to `ρ₁ = ρ`: `δ(x - x⁻¹) = ρ₁^red(x²)`, where
`ρ₁^red(T) = T / (1 - T)² · ρ₁(T)`. The variable `x` is `RatFunc.X`. -/
def IsPerturbedConway (ρ : ℤ[T;T⁻¹]) (δ : ℤ[X]) : Prop :=
  Polynomial.aeval ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹) δ =
    RatFunc.X ^ 2 / (1 - RatFunc.X ^ 2) ^ 2 *
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (varUnit ^ 2) ρ

theorem main :
    ∃ ρ : ℕ → ℤ[T;T⁻¹],
      (∀ t, toRat (ρ t) = rho1 (torusDiagram t)) ∧
      (∀ t : ℕ, (1 + T 1) ^ 2 * (T (2 * t) * ρ t) =
        -(t : ℤ[T;T⁻¹]) * (1 + T (4 * t + 2)) + ∑ k ∈ Finset.Icc 1 (2 * t), T (2 * (k : ℤ))) ∧
      StabilizesTo (growth 2 ρ) (-1 / (1 + RatFunc.X) ^ 2) ∧
      ∀ t, ∃ δ : ℤ[X], IsPerturbedConway (ρ t) δ ∧ ∀ k, δ.coeff k ≤ 0 := by sorry

end OMA.S_arxiv_2403_03754_c2
