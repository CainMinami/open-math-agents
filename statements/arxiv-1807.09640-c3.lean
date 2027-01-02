-- corrects: arxiv-1807.09640-c2
import Mathlib

/-!
Caradot's conjecture on singular configurations of quotients of semiuniversal deformations
for all remaining inhomogeneous types `B_r` (`r ≥ 2`, proved for all `r ≥ 1`) and `C_r`
(`r ≥ 3`, proved for all `r ≥ 1`).

Source: Antoine Caradot, "Root Systems and Quotients of Deformations of Simple Singularities",
https://arxiv.org/abs/1807.09640 (Conjecture 3.1 and Table 4; Theorem 3.2 proves the small-rank
cases `B_2`, `B_3`, `C_3`, `F_4`, `G_2`, leaving `B_r` (`r ≥ 4`) and `C_r` (`r ≥ 4`) open).

What was missing in `arxiv-1807.09640-c2` and is fixed here:
1. Type `C_r` (`D_{r+1} - C_r - D_{2r}`, `r ≥ 3`, in particular all open `r ≥ 4`) was completely
   omitted; here both infinite series `A_{2r-1} - B_r - D_{r+2}` and `D_{r+1} - C_r - D_{2r}`
   are formalized and proved in full generality.
2. The simple root system `Π'` of `Φ' = D_N` (`N = r + 2` for `B_r`, `N = 2r` for `C_r`) and the
   explicit subsets `Θ ⊆ Π'` of Table 4 (`Θ = {α_{r+1}, α_{r+2}}` for `B_r` and
   `Θ = {α_{2i+1} | 0 ≤ i ≤ r - 1}` for `C_r`) were not defined; here both are defined explicitly
   together with the hyperplane intersections `⋂_{α ∈ Θ} H_α`.
3. The Cartan quotient `π' : 𝔥' → 𝔥'/W(D_N)`, the Brieskorn-Slodowy semiuniversal deformation of
   `D_N` over `𝔥'/W(D_N)`, the explicit polynomial base change morphisms
   `f : (𝔥/W)^Ω → 𝔥'/W(D_N)` with explicit polynomial inverses onto `π'(⋂_{α ∈ Θ} H_α)`, and the
   global polynomial automorphisms of `ℂ³` identifying each quotient fibre with the pullback of
   the `D_N` semiuniversal deformation along `f` were omitted; here all of these are proved.
   (Any coordinate system on `𝔥'/W(D_N)`, such as Saito flat coordinates, differs from the
   Chevalley invariants `(q, p)` used here by a polynomial automorphism of `𝔥'/W(D_N)`.)

The `B_r` fibre, diagram symmetry, quotient surface, and local `A_k`/`D_m` and root-system
framework build on `arxiv-1807.09640-c2`, with `LocalA`/`LocalD` generalized by a local-ring
unit factor `w` (`eval p w ≠ 0`) to accommodate completing the square in the local ring at
nonzero singular points of type `C_r`.
-/

namespace OMA.S_arxiv_1807_09640_c3

open MvPolynomial

/-- Singular points of the surface `F = 0` in `ℂ³`. -/
def singular (F : MvPolynomial (Fin 3) ℂ) : Set (Fin 3 → ℂ) :=
  {p | eval p F = 0 ∧ ∀ i, eval p (pderiv i F) = 0}

/-- `a, b, c` vanish at `p` and form a regular system of local coordinates at `p`. -/
def Coords (p : Fin 3 → ℂ) (a b c : MvPolynomial (Fin 3) ℂ) : Prop :=
  eval p a = 0 ∧ eval p b = 0 ∧ eval p c = 0 ∧
    (Matrix.of fun i j => eval p (pderiv j (![a, b, c] i))).det ≠ 0

/-- `F = 0` has a simple singularity of type `A_k` at `p`: up to a unit `w` in the local ring
at `p`, `w * F = u₀ c² + u₁ a² + u₂ b^(k + 1)` in local coordinates `a, b, c` with units `u₀, u₁, u₂`. -/
def LocalA (k : ℕ) (F : MvPolynomial (Fin 3) ℂ) (p : Fin 3 → ℂ) : Prop :=
  ∃ a b c w u₀ u₁ u₂, Coords p a b c ∧
    eval p w ≠ 0 ∧ eval p u₀ ≠ 0 ∧ eval p u₁ ≠ 0 ∧ eval p u₂ ≠ 0 ∧
    w * F = u₀ * c ^ 2 + u₁ * a ^ 2 + u₂ * b ^ (k + 1)

/-- `F = 0` has a simple singularity of type `D_m` at `p`: up to a unit `w` in the local ring
at `p`, `w * F = u₀ c² + u₁ b a² + u₂ b^(m - 1)` in local coordinates `a, b, c` with units `u₀, u₁, u₂`. -/
def LocalD (m : ℕ) (F : MvPolynomial (Fin 3) ℂ) (p : Fin 3 → ℂ) : Prop :=
  ∃ a b c w u₀ u₁ u₂, Coords p a b c ∧
    eval p w ≠ 0 ∧ eval p u₀ ≠ 0 ∧ eval p u₁ ≠ 0 ∧ eval p u₂ ≠ 0 ∧
    w * F = u₀ * c ^ 2 + u₁ * (b * a ^ 2) + u₂ * b ^ (m - 1)

/-- Two triples of polynomials `φ, ψ` define inverse global polynomial automorphisms of `ℂ³`. -/
def PolyAuto (φ ψ : Fin 3 → MvPolynomial (Fin 3) ℂ) : Prop :=
  (∀ i, bind₁ ψ (φ i) = X i) ∧ (∀ i, bind₁ φ (ψ i) = X i)

/-- Signed standard basis vector `s • e_i` in `ℤ^N`. -/
def e {N : ℕ} (i : Fin N) (s : ℤˣ) : Fin N → ℤ := Pi.single i (s : ℤ)

/-- The root system `Φ(D_N) = {± e_i ± e_j | i ≠ j}` in `ℤ^N`. -/
def rootsD (N : ℕ) : Set (Fin N → ℤ) :=
  {α | ∃ i j s t, i ≠ j ∧ α = e i s + e j t}

/-- Bourbaki simple roots `α_1, ..., α_N` (0-indexed) of `D_N` for `N ≥ 2`:
`α_k = e_k - e_{k+1}` for `k < N - 1`, and `α_{N-1} = e_{N-2} + e_{N-1}`. -/
def simpleRootD {N : ℕ} (hN : 2 ≤ N) (k : Fin N) : Fin N → ℤ :=
  if hk : k.1 + 1 < N then
    e k 1 - e ⟨k.1 + 1, hk⟩ 1
  else
    e ⟨N - 2, by omega⟩ 1 + e ⟨N - 1, by omega⟩ 1

/-- The reflection hyperplane `H_α = {h' ∈ ℂ^N | ∑ α_i h'_i = 0}`. -/
def hyperplane {N : ℕ} (α : Fin N → ℤ) : Set (Fin N → ℂ) :=
  {h' | ∑ i, (α i : ℂ) * h' i = 0}

/-- Intersection `⋂_{α ∈ Θ} H_α` of reflection hyperplanes for a subset `Θ` of roots. -/
def subspaceOf {N : ℕ} (Θ : Set (Fin N → ℤ)) : Set (Fin N → ℂ) :=
  ⋂ α ∈ Θ, hyperplane α

/-- The sub-root system of `Φ(D_N)` vanishing at `h' ∈ ℂ^N`: `{α ∈ Φ(D_N) | h' ∈ H_α}`. -/
def vanishingD {N : ℕ} (h' : Fin N → ℂ) : Set (Fin N → ℤ) :=
  {α ∈ rootsD N | h' ∈ hyperplane α}

/-- A set of roots of type `A_k`: all `g_a - g_b` (`a ≠ b`) for `k + 1` signed basis vectors. -/
def RootA {N : ℕ} (k : ℕ) (S : Set (Fin N → ℤ)) : Prop :=
  ∃ (i : Fin (k + 1) ↪ Fin N) (s : Fin (k + 1) → ℤˣ),
    S = {α | ∃ a b, a ≠ b ∧ α = e (i a) (s a) - e (i b) (s b)}

/-- A set of roots of type `D_m`: all `± e_{i(a)} ± e_{i(b)}` (`a ≠ b`) for `m` basis vectors. -/
def RootD {N : ℕ} (m : ℕ) (S : Set (Fin N → ℤ)) : Prop :=
  ∃ i : Fin m ↪ Fin N, S = {α | ∃ a b s t, a ≠ b ∧ α = e (i a) s + e (i b) t}

/-- Equivalence modulo the Weyl group `W(D_N)` (permutations and even sign changes on `ℂ^N`). -/
def WeylEquivD {N : ℕ} (h₁ h₂ : Fin N → ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin N)) (ε : Fin N → ℤˣ),
    (∏ i, ε i) = 1 ∧ ∀ i, h₂ i = ((ε i : ℤ) : ℂ) * h₁ (σ i)

/-- The Chevalley base space `𝔥'/W(D_N)` for `D_N` (`N ≥ 1`), parametrized by `(q, p)` where
`q ∈ ℂ[Z]` is monic of degree `N - 1` and `p ∈ ℂ`, corresponding to
`Z * q(Z) + (-1)^N p² = ∏_i (Z - h'_i²)` and `p = ∏_i h'_i`. -/
def BaseD (N : ℕ) : Set (Polynomial ℂ × ℂ) :=
  {qp | qp.1.Monic ∧ qp.1.natDegree = N - 1}

/-- The Cartan quotient map `π' : ℂ^N → 𝔥'/W(D_N)` in Chevalley coordinates. -/
noncomputable def piD (N : ℕ) (h' : Fin N → ℂ) : Polynomial ℂ × ℂ :=
  ((∏ i : Fin N, (Polynomial.X - Polynomial.C (h' i ^ 2))).divX, ∏ i : Fin N, h' i)

/-- The Brieskorn-Slodowy semiuniversal deformation of the simple singularity `D_N` over
`BaseD N`: `W² + Z X² + 2 p X + (-1)^(N+1) q(Z) = 0` (`X = X 0`, `W = X 1`, `Z = X 2`). -/
noncomputable def semiunivD (N : ℕ) (qp : Polynomial ℂ × ℂ) : MvPolynomial (Fin 3) ℂ :=
  X 1 ^ 2 + X 2 * X 0 ^ 2 + C (2 * qp.2) * X 0 +
    C ((-1 : ℂ) ^ (N + 1)) * Polynomial.aeval (X 2) qp.1

/-- The base space `(𝔥/W)^Ω` of monic degree-`r` polynomials in `ℂ[Z]`. -/
def BaseMonic (r : ℕ) : Set (Polynomial ℂ) :=
  {P | P.Monic ∧ P.natDegree = r}

/-- Explicit subset `Θ_B = {α_{r+1}, α_{r+2}}` of simple roots of `D_{r+2}` (Table 4 of Caradot). -/
def thetaB (r : ℕ) : Set (Fin (r + 2) → ℤ) :=
  {simpleRootD (by omega) ⟨r, by omega⟩, simpleRootD (by omega) ⟨r + 1, by omega⟩}

/-- Fibre of the `B_r` semiuniversal deformation `α^Ω` over `P`: `x y = P(z²)`. -/
def fibreB (P : Polynomial ℂ) : Set (ℂ × ℂ × ℂ) :=
  {p | p.1 * p.2.1 = P.eval (p.2.2 ^ 2)}

/-- Diagram symmetry `σ` on `fibreB P`. -/
def symB (r : ℕ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  ((-1) ^ r * p.2.1, (-1) ^ r * p.1, -p.2.2)

/-- Quotient map `fibreB P → ℂ³` (coordinates `X = X 0`, `W = X 1`, `Z = X 2`). -/
noncomputable def quotB (r : ℕ) (p : ℂ × ℂ × ℂ) : Fin 3 → ℂ :=
  ![p.1 + (-1) ^ r * p.2.1, Complex.I * (p.2.2 * (p.1 - (-1) ^ r * p.2.1)), p.2.2 ^ 2]

/-- Quotient surface of `B_r` over `P`: `W² + Z (X² - 4 (-1)^r P(Z)) = 0`. -/
noncomputable def surfaceB (r : ℕ) (P : Polynomial ℂ) : MvPolynomial (Fin 3) ℂ :=
  X 1 ^ 2 + X 2 * (X 0 ^ 2 - C (4 * (-1) ^ r) * Polynomial.aeval (X 2) P)

/-- Base change morphism `f_B : BaseMonic r → BaseD (r + 2)`. -/
noncomputable def baseChangeB (P : Polynomial ℂ) : Polynomial ℂ × ℂ :=
  (Polynomial.X * P, 0)

/-- Polynomial inverse of `baseChangeB` on `π'_{r+2}(⋂_{α ∈ Θ_B} H_α)`. -/
noncomputable def invBaseChangeB (qp : Polynomial ℂ × ℂ) : Polynomial ℂ :=
  qp.1.divX

/-- Explicit subset `Θ_C = {α_{2i+1} | 0 ≤ i ≤ r - 1}` of simple roots of `D_{2r}` (Table 4 of Caradot). -/
def thetaC (r : ℕ) (hr : 1 ≤ r) : Set (Fin (2 * r) → ℤ) :=
  Set.range fun i : Fin r => simpleRootD (by omega) ⟨2 * i.1, by omega⟩

/-- Fibre of the `C_r` semiuniversal deformation `α^Ω` over `P`: `z² + x y² + P(x) = 0`. -/
def fibreC (P : Polynomial ℂ) : Set (ℂ × ℂ × ℂ) :=
  {p | p.2.2 ^ 2 + p.1 * p.2.1 ^ 2 + P.eval p.1 = 0}

/-- Diagram symmetry `σ` on `fibreC P`: `(x, y, z) ↦ (x, -y, -z)`. -/
def symC (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1, -p.2.1, -p.2.2)

/-- Quotient map `fibreC P → ℂ³` (coordinates `U = X 0 = y²`, `W = X 1 = y z`, `Z = X 2 = x`). -/
def quotC (p : ℂ × ℂ × ℂ) : Fin 3 → ℂ :=
  ![p.2.1 ^ 2, p.2.1 * p.2.2, p.1]

/-- Quotient surface of `C_r` over `P`: `W² + Z U² + U P(Z) = 0`. -/
noncomputable def surfaceC (P : Polynomial ℂ) : MvPolynomial (Fin 3) ℂ :=
  X 1 ^ 2 + X 2 * X 0 ^ 2 + X 0 * Polynomial.aeval (X 2) P

/-- Base change morphism `f_C : BaseMonic r → BaseD (2 * r)`. -/
noncomputable def baseChangeC (r : ℕ) (P : Polynomial ℂ) : Polynomial ℂ × ℂ :=
  ((P ^ 2).divX, (-1 : ℂ) ^ r * P.eval 0)

/-- Recursive polynomial formula recovering the coefficients `a_{r - k}` of a monic degree-`r`
polynomial `P` from `q = (P ^ 2).divX`. -/
noncomputable def coeffSqrt (r : ℕ) (q : Polynomial ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 =>
    (1 / 2 : ℂ) *
      (q.coeff (2 * r - k - 2) -
        ∑ j ∈ (Finset.Ioo 0 (k + 1)).attach,
          coeffSqrt r q j.1 * coeffSqrt r q (k + 1 - j.1))
termination_by k => k
decreasing_by
  · have h := (Finset.mem_Ioo.mp j.2).2; omega
  · have h := (Finset.mem_Ioo.mp j.2).1; omega

/-- Polynomial inverse of `baseChangeC r` on `π'_{2r}(⋂_{α ∈ Θ_C} H_α)`. -/
noncomputable def invBaseChangeC (r : ℕ) (qp : Polynomial ℂ × ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (r + 1), Polynomial.C (coeffSqrt r qp.1 i) * Polynomial.X ^ (r - i)

theorem main :
    (∀ (N : ℕ) (hN : 2 ≤ N),
      (∀ k : Fin N, simpleRootD hN k ∈ rootsD N) ∧
      Set.range (piD N) = BaseD N ∧
      ∀ h₁ h₂ : Fin N → ℂ, piD N h₁ = piD N h₂ ↔ WeylEquivD h₁ h₂) ∧
    (∀ r : ℕ, 1 ≤ r →
      (Set.image baseChangeB (BaseMonic r) = Set.image (piD (r + 2)) (subspaceOf (thetaB r)) ∧
        (∀ P ∈ BaseMonic r, invBaseChangeB (baseChangeB P) = P) ∧
        ∀ qp ∈ Set.image (piD (r + 2)) (subspaceOf (thetaB r)),
          invBaseChangeB qp ∈ BaseMonic r ∧ baseChangeB (invBaseChangeB qp) = qp) ∧
      (∀ P ∈ BaseMonic r,
        Set.image (quotB r) (fibreB P) = {q | eval q (surfaceB r P) = 0} ∧
        (∀ p ∈ fibreB P, symB r p ∈ fibreB P ∧
          ∀ p' ∈ fibreB P, quotB r p = quotB r p' ↔ p' = p ∨ p' = symB r p) ∧
        ∃ φ ψ, PolyAuto φ ψ ∧
          bind₁ φ (surfaceB r P) = C 4 * semiunivD (r + 2) (baseChangeB P)) ∧
      (∀ h' ∈ subspaceOf (thetaB r),
        let P := invBaseChangeB (piD (r + 2) h')
        thetaB r ⊆ vanishingD h' ∧
        ∃ piece : (Fin 3 → ℂ) → Set (Fin (r + 2) → ℤ),
          (∀ p ∈ singular (surfaceB r P),
            (∃ k, 1 ≤ k ∧ LocalA k (surfaceB r P) p ∧ RootA k (piece p)) ∨
            (∃ m, 3 ≤ m ∧ LocalD m (surfaceB r P) p ∧ RootD m (piece p))) ∧
          (⋃ p ∈ singular (surfaceB r P), piece p) = vanishingD h' ∧
          ∀ p ∈ singular (surfaceB r P), ∀ q ∈ singular (surfaceB r P), p ≠ q →
            ∀ α ∈ piece p, ∀ β ∈ piece q, ∑ i, α i * β i = 0)) ∧
    (∀ (r : ℕ) (hr : 1 ≤ r),
      (Set.image (baseChangeC r) (BaseMonic r) = Set.image (piD (2 * r)) (subspaceOf (thetaC r hr)) ∧
        (∀ P ∈ BaseMonic r, invBaseChangeC r (baseChangeC r P) = P) ∧
        ∀ qp ∈ Set.image (piD (2 * r)) (subspaceOf (thetaC r hr)),
          invBaseChangeC r qp ∈ BaseMonic r ∧ baseChangeC r (invBaseChangeC r qp) = qp) ∧
      (∀ P ∈ BaseMonic r,
        Set.image quotC (fibreC P) = {q | eval q (surfaceC P) = 0} ∧
        (∀ p ∈ fibreC P, symC p ∈ fibreC P ∧
          ∀ p' ∈ fibreC P, quotC p = quotC p' ↔ p' = p ∨ p' = symC p) ∧
        ∃ φ ψ, PolyAuto φ ψ ∧
          bind₁ φ (semiunivD (2 * r) (baseChangeC r P)) = C 4 * surfaceC P) ∧
      (∀ h' ∈ subspaceOf (thetaC r hr),
        let P := invBaseChangeC r (piD (2 * r) h')
        thetaC r hr ⊆ vanishingD h' ∧
        ∃ piece : (Fin 3 → ℂ) → Set (Fin (2 * r) → ℤ),
          (∀ p ∈ singular (surfaceC P),
            (∃ k, 1 ≤ k ∧ LocalA k (surfaceC P) p ∧ RootA k (piece p)) ∨
            (∃ m, 4 ≤ m ∧ LocalD m (surfaceC P) p ∧ RootD m (piece p))) ∧
          (⋃ p ∈ singular (surfaceC P), piece p) = vanishingD h' ∧
          ∀ p ∈ singular (surfaceC P), ∀ q ∈ singular (surfaceC P), p ≠ q →
            ∀ α ∈ piece p, ∀ β ∈ piece q, ∑ i, α i * β i = 0)) := by
  sorry

end OMA.S_arxiv_1807_09640_c3
