-- corrects: arxiv-2301.00962
import Mathlib

/-!
The derived moduli stack of logarithmic flat connections, https://arxiv.org/abs/2301.00962
Credit: @Harry-Jing

The open problem of the source (Conjecture 1.2 of F. Bischoff's paper) is whether the map that restricts
a logarithmic flat connection on `ℂ^k` to the complement of the free divisor `D` carries a shifted
coisotropic structure. An implication the paper draws from it is that the moduli stacks of logarithmic
connections are `2(1 - k)`-shifted Poisson.

This edition is a PARTIAL ANSWER. It states the result by which the paper itself supports the
conjecture, Theorem 5.14 (announced in the abstract) for the plane curves `x ^ p = y ^ q`, `p < q`
coprime: the shifted tangent complex `𝕋₀[-1]` of the moduli stack at the canonical connection `α₀ S`,
`S ∈ 𝔤` semisimple, has an explicit `(-3)`-shifted Lie bialgebra structure, built from an invariant
inner product `k` on `𝔤` and the intersection pairing of the curve `f = 1`. As in the paper, the
bialgebra is given by its Manin triple. `main` says: `𝔤₀ = M^⊥` for the coisotropic subalgebra
`M = 𝕋₀[-1] ⊕ ℂ[ε] ⊗ 𝔭₋` of `ℂ[ε] ⊗ L`; the bracket and the pairing of `ℂ[ε] ⊗ L` descend to the
finite-dimensional reduction `M / M^⊥`; there `(M / M^⊥, 𝕋₀[-1], (ℂ[ε] ⊗ 𝔭₋) / M^⊥)` is a
`(-3)`-shifted Manin triple; and the bracket it induces on `𝕋₀[-1]` is the one of the tangent complex.
The result and the construction are Bischoff's, https://arxiv.org/abs/2301.00962, section 5.

NOT covered. The conjecture itself stays open: no derived stack, no restriction map and no coisotropic
structure is stated here. Three steps of the paper are used only to choose the definitions or to read
the result, and are not stated: that `𝕋₀[-1]` of the moduli stack is the graded Lie algebra `tangent`
below (Corollary 5.4 and Theorem 5.7 of the paper); that a shifted Manin triple is the same as a
shifted Lie bialgebra, and that the latter gives a `(-2)`-shifted Poisson structure on the formal
neighbourhood of `α₀ S` (Lemma 1.3 and Proposition 1.5 of Pimenov, cited in the paper).

The earlier statement was only Lemma 5.1 of the paper, a count of the monomials `x ^ i * y ^ j` of a
given weight, which says nothing about shifted Poisson or coisotropic geometry.

Conventions. `𝔤` is any finite-dimensional complex Lie algebra with a non-degenerate invariant
symmetric bilinear form `k`, and `S` any element with `ad S` semisimple; this contains the reductive
case of the paper. `f` is a formal variable, so `f ^ c` with `c < 0` makes sense; the monomials
`x ^ a * y ^ b` of `C` are indexed by `Fin (p - 1) × Fin (q - 1)`. Gradings are cohomological with
Koszul signs, and `x₀ + ε x₁` is the pair `(x₀, x₁)`. The normalisation of the intersection pairing is
the one displayed in the paper.
-/

namespace OMA.S_arxiv_2301_00962_c2

section General

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A graded Lie algebra over `ℂ` (cohomological grading, Koszul signs): a vector space `V`, the
internal direct sum of the subspaces `deg i`, with a bilinear bracket of degree `0` which is graded
skew-symmetric and satisfies the graded Jacobi identity. -/
structure IsGradedLieAlgebra (deg : ℤ → Submodule ℂ V) (br : V →ₗ[ℂ] V →ₗ[ℂ] V) : Prop where
  internal : DirectSum.IsInternal deg
  bracket_mem : ∀ i j : ℤ, ∀ x ∈ deg i, ∀ y ∈ deg j, br x y ∈ deg (i + j)
  skew : ∀ i j : ℤ, ∀ x ∈ deg i, ∀ y ∈ deg j, br x y = -((-1 : ℂ) ^ (i * j) • br y x)
  jacobi : ∀ i j l : ℤ, ∀ x ∈ deg i, ∀ y ∈ deg j, ∀ z ∈ deg l,
    br x (br y z) = br (br x y) z + (-1 : ℂ) ^ (i * j) • br y (br x z)

/-- A homogeneous subspace closed under the bracket: a graded Lie subalgebra. -/
structure IsGradedSubalgebra (deg : ℤ → Submodule ℂ V) (br : V →ₗ[ℂ] V →ₗ[ℂ] V)
    (A : Submodule ℂ V) : Prop where
  homogeneous : A = ⨆ i, A ⊓ deg i
  bracket_mem : ∀ x ∈ A, ∀ y ∈ A, br x y ∈ A

/-- A `(-n)`-shifted Manin triple `(V, A, A')`: a graded Lie algebra `V` with a graded symmetric,
invariant, non-degenerate pairing `B : S²(V) → ℂ[-n]` (so `deg i` pairs only with `deg (n - i)`)
and two complementary graded Lie subalgebras `A`, `A'`, both Lagrangian (`A` is its own orthogonal).
Such a triple is how the source presents a `(-n)`-shifted Lie bialgebra structure on `A`. -/
structure IsShiftedManinTriple (n : ℤ) (deg : ℤ → Submodule ℂ V) (br : V →ₗ[ℂ] V →ₗ[ℂ] V)
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (A A' : Submodule ℂ V) : Prop where
  lie : IsGradedLieAlgebra deg br
  pair_degree : ∀ i j : ℤ, i + j ≠ n → ∀ x ∈ deg i, ∀ y ∈ deg j, B x y = 0
  pair_symm : ∀ i j : ℤ, ∀ x ∈ deg i, ∀ y ∈ deg j, B x y = (-1 : ℂ) ^ (i * j) * B y x
  pair_invariant : ∀ x y z : V, B (br x y) z = B x (br y z)
  pair_nondegenerate : ∀ x : V, (∀ y : V, B x y = 0) → x = 0
  subalgebra : IsGradedSubalgebra deg br A
  subalgebra' : IsGradedSubalgebra deg br A'
  lagrangian : ∀ x : V, x ∈ A ↔ ∀ y ∈ A, B x y = 0
  lagrangian' : ∀ x : V, x ∈ A' ↔ ∀ y ∈ A', B x y = 0
  isCompl : IsCompl A A'

end General

variable (g : Type*) [LieRing g] [LieAlgebra ℂ g]

/-- `ℂ[f, f⁻¹] ⊗ 𝔤`, the Lie algebra of Laurent polynomials in `f` with coefficients in `𝔤`
(Mathlib's loop algebra); `f` stands for the function `x ^ p - y ^ q`. -/
def Loop : Type _ := LieAlgebra.loopAlgebra ℂ ℤ g

/-- The Lie bracket of `ℂ[f, f⁻¹] ⊗ 𝔤`: `[f ^ c * X, f ^ d * Y] = f ^ (c + d) * [X, Y]`. -/
noncomputable instance : LieRing (Loop g) := inferInstanceAs (LieRing (LieAlgebra.loopAlgebra ℂ ℤ g))

/-- `ℂ[f, f⁻¹] ⊗ 𝔤` is a complex Lie algebra. -/
noncomputable instance : LieAlgebra ℂ (Loop g) :=
  inferInstanceAs (LieAlgebra ℂ (LieAlgebra.loopAlgebra ℂ ℤ g))

/-- The index set of the monomial basis `x ^ a * y ^ b`, `0 ≤ a ≤ p - 2`, `0 ≤ b ≤ q - 2`, of
`C = ℂ[x, y] / (x ^ (p - 1), y ^ (q - 1))`. -/
abbrev Mon (p q : ℕ) : Type := Fin (p - 1) × Fin (q - 1)

/-- `C ⊗ ℂ[f, f⁻¹] ⊗ 𝔤`: the family `v` stands for the sum of the `x ^ a * y ^ b * v (a, b)`. -/
abbrev CLoop (p q : ℕ) : Type _ := Mon p q → Loop g

variable {g}

/-- A Laurent polynomial as the finitely supported function `c ↦ coefficient of f ^ c`. -/
noncomputable def toFun : Loop g ≃ₗ[ℂ] (ℤ →₀ g) := LieAlgebra.LoopAlgebra.toFinsupp ℂ ℤ g

/-- The coefficient in `𝔤` of `f ^ c`. -/
noncomputable def coef (c : ℤ) : Loop g →ₗ[ℂ] g :=
  Finsupp.lapply c ∘ₗ (toFun (g := g)).toLinearMap

open scoped Classical in
/-- The projection of `ℂ[f, f⁻¹] ⊗ 𝔤` that keeps the terms `f ^ c * X` with `c ∈ s` and deletes
the others. -/
noncomputable def trunc (s : Set ℤ) : Loop g →ₗ[ℂ] Loop g :=
  (toFun (g := g)).symm.toLinearMap ∘ₗ
    ((Finsupp.supported g ℂ s).subtype ∘ₗ Finsupp.restrictDom g ℂ s) ∘ₗ
      (toFun (g := g)).toLinearMap

/-- `𝔤_t`, the eigenspace of `ad S` for the eigenvalue `t`. -/
noncomputable def eig (S : g) (t : ℂ) : Submodule ℂ g :=
  Module.End.eigenspace (LieAlgebra.ad ℂ g S) t

open scoped Classical in
/-- The direct sum over `c ∈ s` of the `f ^ c * 𝔤_{t - c p q}`. -/
noncomputable def wt (S : g) (p q : ℕ) (t : ℂ) (s : Set ℤ) : Submodule ℂ (Loop g) :=
  ⨅ c : ℤ, (if c ∈ s then eig S (t - c * p * q) else ⊥).comap (coef c)

/-- `w₀ = p q - p - q`, the weight of the vector field `V`. -/
def w0 (p q : ℕ) : ℂ := p * q - p - q

/-- The direct sum over `c ∈ s` and over the monomials `x ^ a * y ^ b` of `C` of the
`f ^ c * x ^ a * y ^ b * 𝔤_{w₀ - c p q - a q - b p}`. For `s = ℤ` this is `𝔎`, for `s = {0}` it is
`𝔥`, for `s = {c ≥ 0}` it is `𝔫₊ ⊕ 𝔥 = H¹(U₀)` and for `s = {c ≤ 0}` it is `𝔫₋ ⊕ 𝔥`. -/
noncomputable def wtC (S : g) (p q : ℕ) (s : Set ℤ) : Submodule ℂ (CLoop g p q) :=
  Submodule.pi Set.univ fun m => wt S p q (w0 p q - (m.1 : ℕ) * q - (m.2 : ℕ) * p) s

/-! ### The tangent complex -/

/-- The bracket of `H(U₀)`, where `H⁰(U₀) ⊆ ℂ[f] ⊗ 𝔤` and `H¹(U₀) ⊆ C ⊗ ℂ[f] ⊗ 𝔤`: the bracket of
`H⁰`, the action of `H⁰` on `H¹`, and zero on `H¹ × H¹`. -/
noncomputable def brH {p q : ℕ} (x y : Loop g × CLoop g p q) : Loop g × CLoop g p q :=
  (⁅x.1, y.1⁆, fun m => ⁅x.1, y.2 m⁆ - ⁅y.1, x.2 m⁆)

/-- The bracket of `H(U₀) ⋉ H(U₀)[-1] = ℂ[ε] ⊗ H(U₀)`, `ε` of degree `1`; the pair `(x₀, x₁)` stands
for `x₀ + ε x₁`, and `[x₀, ε y₁] = (-1) ^ |x₀| ε [x₀, y₁]`. -/
noncomputable def brT {p q : ℕ} (x y : (Loop g × CLoop g p q) × (Loop g × CLoop g p q)) :
    (Loop g × CLoop g p q) × (Loop g × CLoop g p q) :=
  (brH x.1 y.1, brH x.2 y.1 + brH (x.1.1, -x.1.2) y.2)

/-- The shifted tangent complex `𝕋₀[-1]` of the moduli stack at the connection `α₀ S`, in the finite
dimensional model of the source: `H⁰(U₀) ⊕ H¹(U₀) ⊕ ε H⁰(U₀)₊ ⊕ ε H¹(U₀)`, where
`H⁰(U₀)` is the sum of the `f ^ c * 𝔤_{- c p q}` with `c ≥ 0`, and `H⁰(U₀)₊` the part `c > 0`. -/
noncomputable def tangent (S : g) (p q : ℕ) :
    Submodule ℂ ((Loop g × CLoop g p q) × (Loop g × CLoop g p q)) :=
  ((wt S p q 0 (Set.Ici 0)).prod (wtC S p q (Set.Ici 0))).prod
    ((wt S p q 0 (Set.Ioi 0)).prod (wtC S p q (Set.Ici 0)))

/-- The degree `i` part of `𝕋₀[-1]`: `H⁰`, then `H¹ ⊕ ε H⁰₊`, then `ε H¹`, in degrees `0, 1, 2`. -/
noncomputable def degT (g : Type*) [LieRing g] [LieAlgebra ℂ g] (p q : ℕ) (i : ℤ) :
    Submodule ℂ ((Loop g × CLoop g p q) × (Loop g × CLoop g p q)) :=
  ((if i = 0 then ⊤ else ⊥ : Submodule ℂ (Loop g)).prod
      (if i = 1 then ⊤ else ⊥ : Submodule ℂ (CLoop g p q))).prod
    ((if i = 1 then ⊤ else ⊥ : Submodule ℂ (Loop g)).prod
      (if i = 2 then ⊤ else ⊥ : Submodule ℂ (CLoop g p q)))

/-! ### The graded Lie algebra `L = 𝔟 ⊕ (𝔎 ⊕ 𝔥)[-1] ⊕ 𝔟⁻[-2]` and its pairing -/

/-- The value `I(x ^ a * y ^ b, x ^ (p - 2 - a) * y ^ (q - 2 - b)) = 1 / (a q + b p - w₀)` of the
intersection pairing of the curve `f = 1`; `I` vanishes on all other pairs of monomials of `C`. -/
noncomputable def interCoef {p q : ℕ} (m : Mon p q) : ℂ :=
  1 / ((m.1 : ℕ) * q + (m.2 : ℕ) * p - w0 p q)

/-- The dual monomial: `(a, b)` goes to `(p - 2 - a, q - 2 - b)`. -/
def dual {p q : ℕ} (m : Mon p q) : Mon p q := (m.1.rev, m.2.rev)

/-- The map `ω`: the `ℂ[f, f⁻¹]`-linear extension of `I` combined with the bracket of `𝔤`. -/
noncomputable def om {p q : ℕ} (u v : CLoop g p q) : Loop g :=
  ∑ m, interCoef m • ⁅u m, v (dual m)⁆

/-- The pairing of `ℂ[f, f⁻¹] ⊗ 𝔤` induced by the inner product `k`:
`f ^ c * X` and `f ^ d * Y` pair to `k X Y` if `c + d = 0` and to `0` otherwise. -/
noncomputable def kap (k : LinearMap.BilinForm ℂ g) : Loop g →ₗ[ℂ] Loop g →ₗ[ℂ] ℂ :=
  (Finsupp.lsum ℂ fun c : ℤ => k.compl₂ (coef (-c))) ∘ₗ (toFun (g := g)).toLinearMap

/-- The pairing `Ω`: the intersection pairing `I` combined with `k`. -/
noncomputable def Om (k : LinearMap.BilinForm ℂ g) {p q : ℕ} (u v : CLoop g p q) : ℂ :=
  ∑ m, interCoef m * kap k (u m) (v (dual m))

/-- The space containing `L`; a vector `(b, v, h, u)` has the components `b ∈ 𝔟` in degree `0`,
`v ∈ 𝔎` and `h ∈ 𝔥` in degree `1`, and `u ∈ 𝔟⁻` in degree `2`. -/
abbrev Amb (g : Type*) [LieRing g] [LieAlgebra ℂ g] (p q : ℕ) : Type _ :=
  Loop g × CLoop g p q × CLoop g p q × Loop g

/-- The bracket of `L`: the bracket of `𝔟`, the action of `𝔟` on `𝔎`, on the quotient
`𝔥 = (𝔫₊ ⊕ 𝔥) / 𝔫₊` and on `𝔟⁻ = 𝔠 / 𝔟₊`, the symmetric pairing `μ` (`ω` followed by the
projection to `𝔟⁻`) on `𝔎`, and `-ν` on `𝔥`, where `ν` is induced by `μ`. -/
noncomputable def brL {p q : ℕ} (x y : Amb g p q) : Amb g p q :=
  (⁅x.1, y.1⁆,
    fun m => ⁅x.1, y.2.1 m⁆ - ⁅y.1, x.2.1 m⁆,
    fun m => trunc {0} (⁅x.1, y.2.2.1 m⁆ - ⁅y.1, x.2.2.1 m⁆),
    trunc (Set.Iic 0) (⁅x.1, y.2.2.2⁆ - ⁅y.1, x.2.2.2⁆ + om x.2.1 y.2.1 - om x.2.2.1 y.2.2.1))

/-- The pairing `B((b, v, h, u), (b', v', h', u')) = k(b, u') + k(u, b') + Ω(v, v') - Ω(h, h')`. -/
noncomputable def pairL (k : LinearMap.BilinForm ℂ g) {p q : ℕ} (x y : Amb g p q) : ℂ :=
  kap k x.1 y.2.2.2 + kap k x.2.2.2 y.1 + Om k x.2.1 y.2.1 - Om k x.2.2.1 y.2.2.1

/-- The parity `(-1) ^ |x|`. -/
noncomputable def par {p q : ℕ} (x : Amb g p q) : Amb g p q := (x.1, -x.2.1, -x.2.2.1, x.2.2.2)

/-- The degree `i` part of the space containing `L`. -/
noncomputable def degL (g : Type*) [LieRing g] [LieAlgebra ℂ g] (p q : ℕ) (i : ℤ) : Submodule ℂ (Amb g p q) :=
  (if i = 0 then ⊤ else ⊥ : Submodule ℂ (Loop g)).prod
    ((if i = 1 then ⊤ else ⊥ : Submodule ℂ (CLoop g p q)).prod
      ((if i = 1 then ⊤ else ⊥ : Submodule ℂ (CLoop g p q)).prod
        (if i = 2 then ⊤ else ⊥ : Submodule ℂ (Loop g))))

/-- The subspace `L = 𝔟 ⊕ (𝔎 ⊕ 𝔥)[-1] ⊕ 𝔟⁻[-2]`. -/
noncomputable def algL (S : g) (p q : ℕ) : Submodule ℂ (Amb g p q) :=
  (wt S p q 0 (Set.Ici 0)).prod ((wtC S p q Set.univ).prod
    ((wtC S p q {0}).prod (wt S p q 0 (Set.Iic 0))))

/-! ### The extension to `ℂ[ε] ⊗ L` and the coisotropic reduction -/

/-- The bracket of `ℂ[ε] ⊗ L`; the pair `(x₀, x₁)` stands for `x₀ + ε x₁`. -/
noncomputable def brE {p q : ℕ} (x y : Amb g p q × Amb g p q) : Amb g p q × Amb g p q :=
  (brL x.1 y.1, brL x.2 y.1 + brL (par x.1) y.2)

/-- The pairing of `ℂ[ε] ⊗ L`: `B(f y, g z) = (-1) ^ (|y| |g|) tr(f g) B(y, z)`, where `tr` takes the
coefficient of `ε`. -/
noncomputable def pairE (k : LinearMap.BilinForm ℂ g) {p q : ℕ} (x y : Amb g p q × Amb g p q) : ℂ :=
  pairL k x.2 y.1 + pairL k (par x.1) y.2

/-- The degree `i` part of the space containing `ℂ[ε] ⊗ L`. -/
noncomputable def degE (g : Type*) [LieRing g] [LieAlgebra ℂ g] (p q : ℕ) (i : ℤ) :
    Submodule ℂ (Amb g p q × Amb g p q) :=
  (degL g p q i).prod (degL g p q (i - 1))

/-- The embedding of `H(U₀) = 𝔭₊` in `L`, `(b, n + h) ↦ (b, n + h, h, 0)`. -/
noncomputable def embPos (g : Type*) [LieRing g] [LieAlgebra ℂ g] (p q : ℕ) :
    Loop g × CLoop g p q →ₗ[ℂ] Amb g p q :=
  (LinearMap.fst ℂ _ _).prod ((LinearMap.snd ℂ _ _).prod
    (((trunc {0}).compLeft (Mon p q) ∘ₗ LinearMap.snd ℂ _ _).prod 0))

/-- The embedding of `𝔭₋` in `L`, `(n + h, u) ↦ (0, n + h, -h, u)`. -/
noncomputable def embNeg (g : Type*) [LieRing g] [LieAlgebra ℂ g] (p q : ℕ) :
    CLoop g p q × Loop g →ₗ[ℂ] Amb g p q :=
  LinearMap.prod 0 ((LinearMap.fst ℂ _ _).prod
    ((-((trunc {0}).compLeft (Mon p q) ∘ₗ LinearMap.fst ℂ _ _)).prod (LinearMap.snd ℂ _ _)))

/-- The subalgebra `𝕋₀[-1]` of `ℂ[ε] ⊗ 𝔭₊ ⊆ ℂ[ε] ⊗ L`. -/
noncomputable def posE (S : g) (p q : ℕ) : Submodule ℂ (Amb g p q × Amb g p q) :=
  (tangent S p q).map ((embPos g p q).prodMap (embPos g p q))

/-- The subalgebra `ℂ[ε] ⊗ 𝔭₋` of `ℂ[ε] ⊗ L`. -/
noncomputable def negE (S : g) (p q : ℕ) : Submodule ℂ (Amb g p q × Amb g p q) :=
  (((wtC S p q (Set.Iic 0)).prod (wt S p q 0 (Set.Iic 0))).map (embNeg g p q)).prod
    (((wtC S p q (Set.Iic 0)).prod (wt S p q 0 (Set.Iic 0))).map (embNeg g p q))

/-- The coisotropic subalgebra `M = 𝕋₀[-1] ⊕ ℂ[ε] ⊗ 𝔭₋` of `ℂ[ε] ⊗ L`. -/
noncomputable def coiso (S : g) (p q : ℕ) : Submodule ℂ (Amb g p q × Amb g p q) :=
  posE S p q ⊔ negE S p q

/-- The ideal `𝔤₀ ⊆ 𝔟⁻ ⊆ M` (the `c = 0` part of `𝔟⁻`, without `ε`). -/
noncomputable def ideal0 (S : g) (p q : ℕ) : Submodule ℂ (Amb g p q × Amb g p q) :=
  ((⊥ : Submodule ℂ (Loop g)).prod ((⊥ : Submodule ℂ (CLoop g p q)).prod
    ((⊥ : Submodule ℂ (CLoop g p q)).prod (wt S p q 0 {0})))).prod ⊥

/-- The reduction `M / 𝔤₀`. -/
abbrev Red (S : g) (p q : ℕ) : Type _ :=
  ↥(coiso S p q) ⧸ (ideal0 S p q).submoduleOf (coiso S p q)

/-- The class in `M / 𝔤₀` of an element of `M`. -/
noncomputable def cls (S : g) (p q : ℕ) : ↥(coiso S p q) →ₗ[ℂ] Red S p q :=
  Submodule.mkQ _

/-- The image in `M / 𝔤₀` of a subspace of `ℂ[ε] ⊗ L` (of its intersection with `M`). -/
noncomputable def img (S : g) (p q : ℕ) (A : Submodule ℂ (Amb g p q × Amb g p q)) :
    Submodule ℂ (Red S p q) :=
  (A.submoduleOf (coiso S p q)).map (cls S p q)

theorem main : ∀ (g : Type*) [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
    (k : LinearMap.BilinForm ℂ g) (_ : k.IsSymm) (_ : k.Nondegenerate)
    (_ : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆)
    (S : g) (_ : (LieAlgebra.ad ℂ g S).IsSemisimple)
    (p q : ℕ) (_ : 0 < p) (_ : p < q) (_ : p.Coprime q),
    (∀ x ∈ (algL S p q).prod (algL S p q),
      (∀ y ∈ coiso S p q, pairE k x y = 0) ↔ x ∈ ideal0 S p q) ∧
    Module.Finite ℂ (Red S p q) ∧
    ∃ (br : Red S p q →ₗ[ℂ] Red S p q →ₗ[ℂ] Red S p q)
      (B : Red S p q →ₗ[ℂ] Red S p q →ₗ[ℂ] ℂ)
      (φ : ↥(tangent S p q) →ₗ[ℂ] Red S p q),
      (∀ x y : ↥(coiso S p q), ∃ h : brE x.1 y.1 ∈ coiso S p q,
        br (cls S p q x) (cls S p q y) = cls S p q ⟨brE x.1 y.1, h⟩) ∧
      (∀ x y : ↥(coiso S p q), B (cls S p q x) (cls S p q y) = pairE k x.1 y.1) ∧
      IsShiftedManinTriple 3 (fun i => img S p q (degE g p q i)) br B
        (img S p q (posE S p q)) (img S p q (negE S p q)) ∧
      Function.Injective φ ∧
      LinearMap.range φ = img S p q (posE S p q) ∧
      (∀ x : ↥(tangent S p q), ∃ h : (embPos g p q x.1.1, embPos g p q x.1.2) ∈ coiso S p q,
        φ x = cls S p q ⟨(embPos g p q x.1.1, embPos g p q x.1.2), h⟩) ∧
      (∀ i : ℤ, ∀ x : ↥(tangent S p q), x.1 ∈ degT g p q i → φ x ∈ img S p q (degE g p q i)) ∧
      (∀ x y : ↥(tangent S p q), ∃ h : brT x.1 y.1 ∈ tangent S p q,
        φ ⟨brT x.1 y.1, h⟩ = br (φ x) (φ y)) := by sorry

end OMA.S_arxiv_2301_00962_c2
