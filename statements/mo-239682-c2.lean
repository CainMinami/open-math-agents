-- corrects: mo-239682
import Mathlib

/-!
Schur orthogonality along left Følner exhaustions.
https://mathoverflow.net/questions/239682

This gives a class of reasonable choices of finite sets for infinite discrete
groups, including finitely generated amenable groups. No choice of generators
is needed. We use the scalar commutant characterization of irreducibility
for complex unitary representations, and the vanishing of the intertwiner
space for inequivalence between irreducibles. Coordinates are in orthonormal
bases. Summing the diagonal coefficients gives character orthonormality.
-/

namespace OMA.S_mo_239682_c2
open Filter Topology Matrix
open scoped ComplexConjugate

def FolnerExhaustion {G : Type} [Group G] [DecidableEq G] (F : ℕ → Finset G) : Prop :=
  Monotone F ∧ (∀ g, ∃ k, g ∈ F k) ∧
  ∀ a : G, Tendsto (fun k =>
    let s := (F k).map (Equiv.mulLeft a).toEmbedding
    ((s \ F k).card + ((F k \ s).card : ℝ)) / (F k).card) atTop (𝓝 0)

structure Irrep (G : Type) [Group G] (n : ℕ) where
  pos : 0 < n
  ρ : G →* Matrix (Fin n) (Fin n) ℂ
  unitary : ∀ g, (ρ g)ᴴ * ρ g = 1
  irreducible : ∀ X : Matrix (Fin n) (Fin n) ℂ,
    (∀ g, ρ g * X = X * ρ g) → ∃ c : ℂ, X = c • (1 : Matrix (Fin n) (Fin n) ℂ)

def Inequivalent {G : Type} [Group G] {n m : ℕ} (U : Irrep G n) (V : Irrep G m) : Prop :=
  ∀ X : Matrix (Fin n) (Fin m) ℂ, (∀ g, U.ρ g * X = X * V.ρ g) → X = 0

noncomputable def pairing {G : Type} (F : ℕ → Finset G) (f h : G → ℂ) (k : ℕ) : ℂ :=
  ((F k).card : ℂ)⁻¹ * ∑ g ∈ F k, f g * conj (h g)

theorem main : ∀ (G : Type) [Group G] [Infinite G] [DecidableEq G] (F : ℕ → Finset G),
    FolnerExhaustion F → ∀ (n : ℕ) (U : Irrep G n),
    (∀ i j r s : Fin n, Tendsto (pairing F (fun g => U.ρ g i j) (fun g => U.ρ g r s))
      atTop (𝓝 (if i = r ∧ j = s then (n : ℂ)⁻¹ else 0))) ∧
    (∀ (m : ℕ) (V : Irrep G m), Inequivalent U V →
      ∀ (i j : Fin n) (r s : Fin m),
      Tendsto (pairing F (fun g => U.ρ g i j) (fun g => V.ρ g r s))
        atTop (𝓝 0)) := by sorry

end OMA.S_mo_239682_c2
