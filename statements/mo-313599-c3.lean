-- corrects: mo-313599-c2
import Mathlib

/-!
# Modular analogue of Mednykh's formula

Source: https://mathoverflow.net/questions/313599

The source question asks for a modular representation-theoretic analogue of Mednykh's formula
for closed orientable surfaces `Σ_g` of every genus `g`, in terms of the irreducible
representations of a finite group `G` in characteristic `p`, their dimension vector `x`, the
decomposition matrix `D`, and the Cartan matrix `C = D^t D`. A solution must yield `x^t C x = |G|`
at genus `g = 0` and the equality between the number of irreducible representations in
characteristic `p` and the number of `p`-regular conjugacy classes at genus `g = 1`.

In `mo-313599-c2`, the left-hand side keeps all homomorphisms `π_1(Σ_g) → G`, so at `g = 1` it
still counts all conjugacy classes of `G` rather than only the `p`-regular conjugacy classes,
missing the required modular `g = 1` identity. The definitions `IsFullList`, `brauer`,
`IsDecompositionMatrix`, `degree`, and `word` below are reused from `mo-313599-c2`.

Here we replace the left-hand side by the count `pRegSolutions G p g` of homomorphisms
`π_1(Σ_g) → G` (with standard presentation `⟨a_1, b_1, ..., a_g, b_g | ∏ [a_m, b_m] = 1⟩`)
whose meridian generators `a_1, ..., a_g` map to `p`-regular elements of `G`. For every genus
`g : ℕ`, with `C = D^t D` (which is invertible over `ℂ`) and `P = D C⁻¹ D^t`, we state the
exact modular Mednykh formula:

  `pRegSolutions G p g / |G| = |G| ^ (-(2 - 2g)) * ∑ i, (D x)_i ^ (2 - 2g) * (P_{ii}) ^ g`.

This formula satisfies all requirements of the question:
- At `g = 0`, `pRegSolutions G p 0 = 1` and the identity reduces to `x^t C x = |G|`.
- At `g = 1`, `pRegSolutions G p 1 / |G|` equals the number of `p`-regular conjugacy classes of
  `G`, while `∑ i, P_{ii} = tr(D C⁻¹ D^t) = |J|`, yielding the equality between the number of
  `p`-regular conjugacy classes and the number of irreducible representations in characteristic `p`.
- When `p` does not divide `|G|`, every element is `p`-regular and `P_{ii} = 1` for all `i`,
  recovering classical Mednykh's formula.
-/

namespace OMA.S_mo_313599_c3

noncomputable section
open Classical

/-- A complete system of pairwise non-isomorphic irreducible representations of `G` over `K`.
Reused from `mo-313599-c2`. -/
def IsFullList {K G I : Type} [Field K] [Group G] {n : I → ℕ}
    (ρ : ∀ i, Representation K G (Fin (n i) → K)) : Prop :=
  (∀ i, (ρ i).IsIrreducible) ∧
  ∀ (V : Type) [AddCommGroup V] [Module K V] (τ : Representation K G V),
    τ.IsIrreducible → ∃! i, Nonempty (τ.Equiv (ρ i))

/-- The Brauer character value of a modular representation `σ` at `z`, obtained by lifting the
eigenvalues of `σ z` (with multiplicity) along `L`. Reused from `mo-313599-c2`. -/
def brauer {k G : Type} [Field k] [Group G] {m : ℕ}
    (L : k →*₀ ℂ) (σ : Representation k G (Fin m → k)) (z : G) : ℂ :=
  (((σ z).charpoly.roots).map L).sum

/-- The decomposition matrix `D` expresses the restriction of each ordinary irreducible character
`ρ i` to `p`-regular elements as a nonnegative integer combination of irreducible Brauer
characters. Reused from `mo-313599-c2`. -/
def IsDecompositionMatrix {k G I J : Type} [Field k] [Group G] [Fintype J]
    {n : I → ℕ} {x : J → ℕ} (p : ℕ) (L : k →*₀ ℂ)
    (ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ))
    (σ : ∀ j, Representation k G (Fin (x j) → k)) (D : Matrix I J ℕ) : Prop :=
  ∀ i z, Nat.Coprime (orderOf z) p →
    (ρ i).character z = ∑ j, (D i j : ℂ) * brauer L (σ j) z

/-- The `i`-th entry of `D x`, equal to the complex degree `dim(ρ i)`.
Reused from `mo-313599-c2`. -/
def degree {I J : Type} [Fintype J] (D : Matrix I J ℕ) (x : J → ℕ) (i : I) : ℂ :=
  ∑ j, (D i j : ℂ) * (x j : ℂ)

/-- The Cartan matrix `C = D^t D` viewed over `ℂ`. -/
def cartan {I J : Type} [Fintype I] (D : Matrix I J ℕ) : Matrix J J ℂ :=
  (D.map (Nat.cast : ℕ → ℂ)).transpose * D.map (Nat.cast : ℕ → ℂ)

/-- The `i`-th diagonal entry of the orthogonal projection matrix `P = D C⁻¹ D^t`. -/
def projDiag {I J : Type} [Fintype I] [Fintype J] (D : Matrix I J ℕ) (i : I) : ℂ :=
  (D.map (Nat.cast : ℕ → ℂ) * (cartan D)⁻¹ * (D.map (Nat.cast : ℕ → ℂ)).transpose) i i

/-- The product of commutators `∏ [a_m, b_m]` in the standard surface group presentation.
Reused from `mo-313599-c2`. -/
def word {G : Type} [Group G] {g : ℕ} (t : Fin g → G × G) : G :=
  (List.ofFn (fun i => (t i).1 * (t i).2 * (t i).1⁻¹ * (t i).2⁻¹)).prod

/-- The number of homomorphisms `π_1(Σ_g) → G` sending each meridian generator `a_m` to a
`p`-regular element of `G`. -/
def pRegSolutions (G : Type) [Group G] [Fintype G] (p g : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin g → G × G =>
    (∀ m : Fin g, Nat.Coprime (orderOf (t m).1) p) ∧ word t = 1)).card

/-- The number of `p`-regular conjugacy classes of `G`. -/
def pRegClassCount (G : Type) [Group G] [Fintype G] (p : ℕ) : ℕ :=
  ((Finset.univ.filter (fun g : G => Nat.Coprime (orderOf g) p)).image ConjClasses.mk).card

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime]
      (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
      (L : k →*₀ ℂ), Set.InjOn L {a : k | a ^ Fintype.card G = 1} →
    ∀ (I J : Type) [Fintype I] [Fintype J] (n : I → ℕ) (x : J → ℕ)
      (ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ))
      (σ : ∀ j, Representation k G (Fin (x j) → k)) (D : Matrix I J ℕ),
      IsFullList ρ → IsFullList σ → IsDecompositionMatrix p L ρ σ D →
      IsUnit (cartan D).det ∧
      (∀ g : ℕ,
        (pRegSolutions G p g : ℂ) / (Fintype.card G : ℂ) =
          (Fintype.card G : ℂ) ^ (-(2 - 2 * (g : ℤ))) *
            ∑ i : I, (degree D x i) ^ (2 - 2 * (g : ℤ)) * (projDiag D i) ^ g) ∧
      (pRegSolutions G p 0 = 1 ∧
        ∑ j₁ : J, ∑ j₂ : J, (x j₁ : ℂ) * cartan D j₁ j₂ * (x j₂ : ℂ) = (Fintype.card G : ℂ)) ∧
      (pRegSolutions G p 1 = Fintype.card G * pRegClassCount G p ∧
        ∑ i : I, projDiag D i = (Fintype.card J : ℂ) ∧
        pRegClassCount G p = Fintype.card J) ∧
      (Nat.Coprime (Fintype.card G) p → ∀ i : I, projDiag D i = 1) := by sorry

end
end OMA.S_mo_313599_c3
