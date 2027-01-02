-- corrects: arxiv-2410.17905
import Mathlib

/-!
Key subgroups in the Polish group of all automorphisms of the rational circle,
https://arxiv.org/abs/2410.17905 (Michael Megrelishvili)
Credit: @Harry-Jing

What the source asks. Pestov's question: let `G` be a Polish group with an (extremely amenable)
subgroup `H` such that the universal minimal flow `M(G)` is a metrizable completion of `G/H`;
under which conditions is `H` inj-key in `G`, and when is `H` inj-key but not co-minimal?
The paper says that the study of this question in full generality is open. It settles the problem
of Megrelishvili and Shlossberg (Problem 1.1 there): find examples of inj-key
subgroups which are not co-minimal.

What this edition states (a PARTIAL answer to Pestov's question, and the paper's main result,
Theorem 3.1, in full). Let `G = Aut(ℚ/ℤ)` be the group of all permutations of the rational
circle that preserve the circular order, with the pointwise topology `τ₀` (`ℚ/ℤ` taken discrete).
Then `(G, τ₀)` is a Polish topological group and for every point `a₀` the stabilizer `H` of `a₀` is
an inj-key subgroup of `G` (two coarser Hausdorff group topologies on `G` which agree on `H` are
equal) and is not co-minimal (some coarser Hausdorff group topology induces on `G/H` a quotient
topology different from the original one). The result is Megrelishvili's.

What the earlier statement got wrong: it only stated elementary facts on circular orders and cuts
(Definition 2.8 and Remark 2.9 of the paper), nothing on topological groups or key subgroups.

NOT covered: Pestov's question for other Polish groups (open according to the paper); the
background facts that `H` is isomorphic to the automorphism group of the ordered set `ℚ`, that this `H` is extremely amenable (a theorem of Pestov, 1998) and that `M(G)`
is the circle with every rational point doubled (Glasner and Megrelishvili), which show that this
`G` and `H` are an instance of the question; Question 3.19 of the paper (is there an instance in
which `H` is not inj-key?) and the questions of its Section 4.

Conventions. The circular order of `ℚ/ℤ` is Mathlib's, `sbtw a b c` being the strict relation
`[a,b,c]`. In Mathlib's order on topologies `γ ≤ σ` means that `σ` is coarser than `γ` (every
`σ`-open set is `γ`-open). The restriction of a topology to `H` is the induced one and the
topology of `G/H` is the one coinduced by `g ↦ gH`.
-/

namespace OMA.S_arxiv_2410_17905_c2

/-- The circumference `1` of the rational circle is positive; Mathlib needs this to put the
circular order on `ℚ/ℤ`. -/
instance factOnePos : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩

/-- The rational circle `ℚ/ℤ`, with Mathlib's circular order. -/
abbrev Q0 : Type := AddCircle (1 : ℚ)

/-- The group `Aut(ℚ/ℤ)` of all permutations of the rational circle which preserve the circular
order. -/
def AutQ0 : Subgroup (Equiv.Perm Q0) where
  carrier := {g | ∀ a b c : Q0, sbtw (g a) (g b) (g c) ↔ sbtw a b c}
  mul_mem' := fun {g h} hg hh a b c => (hg (h a) (h b) (h c)).trans (hh a b c)
  one_mem' := fun _ _ _ => Iff.rfl
  inv_mem' := fun {g} hg a b c => by
    have e : ∀ x, g (g⁻¹ x) = x := fun x => g.apply_symm_apply x
    have h := hg (g⁻¹ a) (g⁻¹ b) (g⁻¹ c)
    rw [e, e, e] at h
    exact h.symm

/-- The pointwise topology `τ₀` on `Aut(ℚ/ℤ)`: the one inherited from the product
`(ℚ/ℤ)^(ℚ/ℤ)` of discrete spaces. -/
abbrev tau0 : TopologicalSpace AutQ0 :=
  TopologicalSpace.induced (fun g : AutQ0 => fun x : Q0 => g.1 x)
    (@Pi.topologicalSpace Q0 (fun _ => Q0) (fun _ => ⊥))

/-- The stabilizer `{g ∈ Aut(ℚ/ℤ) : g a = a}` of a point `a` of the rational circle. -/
def stab (a : Q0) : Subgroup AutQ0 where
  carrier := {g | g.1 a = a}
  mul_mem' := fun {g h} hg hh => by
    change g.1 (h.1 a) = a
    rw [show h.1 a = a from hh]
    exact hg
  one_mem' := rfl
  inv_mem' := fun {g} hg => by
    change g.1⁻¹ a = a
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (show g.1 a = a from hg).symm

/-- The set of all Hausdorff group topologies on `G` that are coarser than (or equal to) `γ`. -/
def CoarserHausdorffGroupTopologies {G : Type*} [Group G] (γ : TopologicalSpace G) :
    Set (TopologicalSpace G) :=
  {σ | γ ≤ σ ∧ @IsTopologicalGroup G σ _ ∧ @T2Space G σ}

/-- `H` is an inj-key subgroup of `(G, γ)`: the restriction map `σ ↦ σ|_H`, defined on the coarser
Hausdorff group topologies `σ` of `(G, γ)`, is injective. -/
def IsInjKey {G : Type*} [Group G] (γ : TopologicalSpace G) (H : Subgroup G) : Prop :=
  ∀ σ₁ ∈ CoarserHausdorffGroupTopologies γ, ∀ σ₂ ∈ CoarserHausdorffGroupTopologies γ,
    TopologicalSpace.induced (fun h : H => (h : G)) σ₁ =
      TopologicalSpace.induced (fun h : H => (h : G)) σ₂ → σ₁ = σ₂

/-- `H` is a co-minimal subgroup of `(G, γ)`: every coarser Hausdorff group topology of `(G, γ)`
induces on `G/H` the same quotient topology as `γ`. -/
def IsCoMinimal {G : Type*} [Group G] (γ : TopologicalSpace G) (H : Subgroup G) : Prop :=
  ∀ σ ∈ CoarserHausdorffGroupTopologies γ,
    TopologicalSpace.coinduced (fun g : G => (g : G ⧸ H)) σ =
      TopologicalSpace.coinduced (fun g : G => (g : G ⧸ H)) γ

theorem main :
    (@IsTopologicalGroup AutQ0 tau0 _ ∧ @PolishSpace AutQ0 tau0) ∧
      ∀ a₀ : Q0, IsInjKey tau0 (stab a₀) ∧ ¬ IsCoMinimal tau0 (stab a₀) := by sorry

end OMA.S_arxiv_2410_17905_c2
