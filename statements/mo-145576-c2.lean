-- corrects: mo-145576
import Mathlib

/-!
Peter Crooks, MathOverflow 145576. In affine coordinates a complex linear
algebraic group is a closed affine variety with regular product and inverse.
We use the classical topology for connectedness and simple connectivity.
Semisimplicity means that the connected solvable radical is trivial.
Regularity of the representation is expressed by its matrix coefficients.

An orbit is scaling-invariant exactly when its representative belongs to
a 2-eigenspace of some group element (including the zero vector).
-/
namespace OMA.S_mo_145576_c2

structure AffineGroup (G : Type) [Group G] [TopologicalSpace G] (n : ℕ) where
  coord : G → Fin n → ℂ
  embedding : Topology.IsEmbedding coord
  closedRange : ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
    Set.range coord = MvPolynomial.zeroLocus ℂ I
  product : ∀ i, ∃ p : MvPolynomial (Fin n ⊕ Fin n) ℂ, ∀ g h,
    MvPolynomial.aeval (Sum.elim (coord g) (coord h)) p = coord (g * h) i
  inverse : ∀ i, ∃ p : MvPolynomial (Fin n) ℂ, ∀ g,
    MvPolynomial.aeval (coord g) p = coord g⁻¹ i

def SemisimpleGroup {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}
    (A : AffineGroup G n) : Prop :=
  ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → IsConnected (N : Set G) →
    (∃ I : Ideal (MvPolynomial (Fin n) ℂ),
      A.coord '' (N : Set G) = MvPolynomial.zeroLocus ℂ I) → N = ⊥

def RegularRep {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℂ V] {n : ℕ} (A : AffineGroup G n) (ρ : Representation ℂ G V) : Prop :=
  ∀ (w : V) (l : Module.Dual ℂ V), ∃ p : MvPolynomial (Fin n) ℂ, ∀ g,
    MvPolynomial.aeval (A.coord g) p = l (ρ g w)

theorem main : ∀ (G V : Type) [Group G] [TopologicalSpace G]
    [ConnectedSpace G] [SimplyConnectedSpace G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (n : ℕ) (A : AffineGroup G n), SemisimpleGroup A →
    ∀ (ρ : Representation ℂ G V), RegularRep A ρ → ∀ v : V,
    (∀ (c : ℂˣ) (w : V), w ∈ Set.range (fun g => ρ g v) →
      (c : ℂ) • w ∈ Set.range (fun g => ρ g v)) ↔
    ∃ g : G, ρ g v = (2 : ℂ) • v := by sorry

end OMA.S_mo_145576_c2
