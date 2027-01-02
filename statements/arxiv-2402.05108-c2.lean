-- corrects: arxiv-2402.05108
import Mathlib

/-!
A topological algorithm for the Fourier transform of Stokes data at infinity,
https://arxiv.org/abs/2402.05108
Credit: @Harry-Jing

What the source asks. J. Douçot and A. Hohl show that the Fourier transform induces an explicit algebraic
isomorphism `Φ` between the reduced representation varieties (wild character varieties with a minimal framing)
`E_Θ` and `E_Θ^` of an irregular class `Θ` of pure slope larger than 1 at infinity and of its Legendre transform `Θ^`.
They conjecture (Conjecture at the end of Section 5) that `Φ` is always compatible with the quasi-Hamiltonian
structures on both sides.

What this edition states. A PARTIAL ANSWER: the case `Θ = <z^(5/3)>`, `Θ^ = <w^(5/2)>` of the conjecture, which the
paper itself singles out and settles in Section 6.3 (Proposition 6.5: the Fourier transform induces the isomorphism
`t_1 = -s_6, t_2 = -s_9, t_3 = s_7, t_4 = -s_5, t_5 = -s_8`, and this isomorphism is symplectic). The result is
theirs. `main` says that this explicit map is an isomorphism of affine schemes from `E_Θ` to `E_Θ^` (it is bijective
on points over every commutative ring), that `E_Θ` is nonempty, and that at every complex point the map carries
the tangent space isomorphically to the tangent space, the quasi-Hamiltonian two-form to the quasi-Hamiltonian
two-form, and the moment map to the moment map up to the sign `(-1)^5` by which the Fourier transform twists the
formal monodromy (Theorem 1.1 of the paper); and that the two-form is nondegenerate, so that these are
symplectic surfaces. The remaining part of the structure, the action of the residual group `GL_1`, is trivial on both
sides, as the paper notes, because there is one active circle of multiplicity one.

What is NOT covered: the conjecture for every other irregular class, which stays open as far as we know (the authors'
sequel https://arxiv.org/abs/2608.17992 leaves the relation with symplectic structures to future work); and the fact
that the displayed map is the one induced by the Fourier transform of connections, which the paper derives from a
theorem of T. Mochizuki. Here the map is given by the explicit formula of Proposition 6.5.

What the earlier statement got wrong: it only said for which formal monodromy the two varieties are nonempty
(Lemma 6.3); it contained neither the isomorphism nor any quasi-Hamiltonian structure.

Conventions. Indices start at 0, so `s_6` is `s 5`. The matrices, their order and the formal monodromies are those
displayed in Section 6.3; `E_Θ` is the set of `(τ, S_1, ..., S_m)` with `h(τ) S_m ... S_1 = 1`. (In Lemma 6.3 and
Proposition 6.5 the printed labels `5/3` and `5/2` are interchanged; we follow the displayed matrices.) The two-form
is the one of P. Boalch, Geometry and braiding of Stokes data, https://arxiv.org/abs/1111.6228, formulas (9) and (16):
`ω = 1/2 * ∑ (γ_(k-1), γ_k)` where `γ_k` is the pullback by `C_k = S_k ... S_1` of the left-invariant Maurer-Cartan form
and the pairing is the trace form. Tangent vectors and derivatives are taken algebraically, with dual numbers.
-/

namespace OMA.S_arxiv_2402_05108_c2

open Matrix

/-- The shape of the Stokes data at infinity in rank `n` with `m` one-dimensional Stokes groups: the formal monodromy
as a function of its parameter `τ`, and for each singular direction (in positive order) the position of the only
nontrivial entry of the corresponding Stokes matrix. -/
structure StokesShape (n m : ℕ) where
  /-- the formal monodromy `h(τ)` in a minimal framing -/
  formal : {R : Type} → [CommRing R] → R → Matrix (Fin n) (Fin n) R
  /-- the position (row, column) of the free entry of the `k`-th Stokes matrix -/
  arrow : Fin m → Fin n × Fin n

/-- The Stokes data of the class `<z^(5/3)>`: rank 3, ten Stokes matrices (Section 6.3 of the paper). -/
def slopeFiveThirds : StokesShape 3 10 where
  formal := fun τ => !![0, 0, τ; 1, 0, 0; 0, 1, 0]
  arrow := ![(2, 0), (2, 1), (0, 1), (0, 2), (1, 2), (1, 0), (2, 0), (2, 1), (0, 1), (0, 2)]

/-- The Stokes data of the class `<w^(5/2)>`: rank 2, five Stokes matrices (Section 6.3 of the paper). -/
def slopeFiveHalves : StokesShape 2 5 where
  formal := fun τ => !![0, τ; -1, 0]
  arrow := ![(1, 0), (0, 1), (1, 0), (0, 1), (1, 0)]

variable {n m : ℕ}

/-- The `k`-th Stokes matrix (counted from 0): the identity plus the free entry `s k` at the prescribed position. -/
def stokesMatrix (Θ : StokesShape n m) {R : Type} [CommRing R] (s : Fin m → R) (k : Fin m) :
    Matrix (Fin n) (Fin n) R :=
  1 + Matrix.single (Θ.arrow k).1 (Θ.arrow k).2 (s k)

/-- The partial product `C_k = S_k ... S_2 S_1` of the first `k` Stokes matrices (`C_0 = 1`). -/
def partialProduct (Θ : StokesShape n m) {R : Type} [CommRing R] (s : Fin m → R) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | k + 1 => (if hk : k < m then stokesMatrix Θ s ⟨k, hk⟩ else 1) * partialProduct Θ s k

/-- The points over `R` of the reduced representation variety `E_Θ`: an invertible formal monodromy parameter `τ` and
Stokes matrices `S_1, ..., S_m` with `h(τ) S_m ... S_1 = 1`. -/
def RepVariety (Θ : StokesShape n m) (R : Type) [CommRing R] : Set (R × (Fin m → R)) :=
  {p | IsUnit p.1 ∧ Θ.formal p.1 * partialProduct Θ p.2 m = 1}

/-- The point `p + ε u` with coordinates in the dual numbers. -/
def infinitesimal (p u : ℂ × (Fin m → ℂ)) : DualNumber ℂ × (Fin m → DualNumber ℂ) :=
  (TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr u.1,
    fun k => TrivSqZeroExt.inl (p.2 k) + TrivSqZeroExt.inr (u.2 k))

/-- The (Zariski) tangent space of `E_Θ` at `p`: the vectors `u` such that `p + ε u` satisfies the equations of `E_Θ`
over the dual numbers, that is, to first order. -/
def TangentVectors (Θ : StokesShape n m) (p : ℂ × (Fin m → ℂ)) : Set (ℂ × (Fin m → ℂ)) :=
  {u | infinitesimal p u ∈ RepVariety Θ (DualNumber ℂ)}

/-- The derivative of the partial product `C_k` at `p` in the direction `u`. -/
def dPartialProduct (Θ : StokesShape n m) (p u : ℂ × (Fin m → ℂ)) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (partialProduct Θ (infinitesimal p u).2 k).map TrivSqZeroExt.snd

/-- The value at `u` of `γ_k = C_k⁻¹ dC_k`, the pullback by `C_k` of the left-invariant Maurer-Cartan form. -/
noncomputable def maurerCartan (Θ : StokesShape n m) (p u : ℂ × (Fin m → ℂ)) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (partialProduct Θ p.2 k)⁻¹ * dPartialProduct Θ p u k

/-- Boalch's quasi-Hamiltonian two-form `ω = 1/2 * ∑_{k=1}^{m} (γ_(k-1), γ_k)` on `E_Θ`, where
`(α, β)(u, v) = Tr (α(u) β(v)) - Tr (α(v) β(u))`. -/
noncomputable def twoForm (Θ : StokesShape n m) (p u v : ℂ × (Fin m → ℂ)) : ℂ :=
  (1 / 2) * ∑ k ∈ Finset.range m,
    (Matrix.trace (maurerCartan Θ p u k * maurerCartan Θ p v (k + 1)) -
      Matrix.trace (maurerCartan Θ p v k * maurerCartan Θ p u (k + 1)))

/-- The moment map for the residual group `GL_1`: the monodromy, in the negative sense, of the formal local system
around its only active circle. That circle covers the circle of directions `n` times, so this is the inverse of the
scalar by which the `n`-th power of the formal monodromy acts on the framed line. -/
noncomputable def momentMap [NeZero n] (Θ : StokesShape n m) (p : ℂ × (Fin m → ℂ)) : ℂ :=
  ((Θ.formal p.1 ^ n) 0 0)⁻¹

/-- The map of Proposition 6.5: `t_1 = -s_6, t_2 = -s_9, t_3 = s_7, t_4 = -s_5, t_5 = -s_8`, with the parameter of the
formal monodromy unchanged. It is linear, so over the complex numbers it is its own derivative. -/
def fourierMap {R : Type} [CommRing R] (p : R × (Fin 10 → R)) : R × (Fin 5 → R) :=
  (p.1, ![-p.2 5, -p.2 8, p.2 6, -p.2 4, -p.2 7])

/-- The conjecture of Douçot and Hohl for the irregular class `<z^(5/3)>`: the isomorphism of Proposition 6.5 from the
reduced representation variety of `<z^(5/3)>` to that of `<w^(5/2)>` is compatible with the quasi-Hamiltonian
structures, and both are symplectic. -/
theorem main :
    (∀ (R : Type) [CommRing R],
      Set.BijOn (fourierMap (R := R)) (RepVariety slopeFiveThirds R) (RepVariety slopeFiveHalves R)) ∧
    (RepVariety slopeFiveThirds ℂ).Nonempty ∧
    ∀ p ∈ RepVariety slopeFiveThirds ℂ,
      momentMap slopeFiveHalves (fourierMap p) = (-1) ^ 5 * momentMap slopeFiveThirds p ∧
      Set.BijOn fourierMap (TangentVectors slopeFiveThirds p) (TangentVectors slopeFiveHalves (fourierMap p)) ∧
      (∀ u ∈ TangentVectors slopeFiveThirds p, ∀ v ∈ TangentVectors slopeFiveThirds p,
        twoForm slopeFiveHalves (fourierMap p) (fourierMap u) (fourierMap v) =
          twoForm slopeFiveThirds p u v) ∧
      (∀ u ∈ TangentVectors slopeFiveThirds p,
        (∀ v ∈ TangentVectors slopeFiveThirds p, twoForm slopeFiveThirds p u v = 0) → u = 0) := by sorry

end OMA.S_arxiv_2402_05108_c2
