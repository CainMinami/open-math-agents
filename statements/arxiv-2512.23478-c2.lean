-- corrects: arxiv-2512.23478
import Mathlib

/-!
All limits of Bethe subspaces of a root system (Ilin and Rybnikov, Bethe subspaces and wonderful
models for toric arrangements), https://arxiv.org/abs/2512.23478
Credit: @Harry-Jing

What the source asks. For a finite root system `Φ` of rank `n` with torus `T = Hom(R, ℂˣ)`, `R` the
root lattice, every regular `C ∈ T` gives the `n`-dimensional Bethe subspace `Q(C)`, spanned by the
Bethe Hamiltonians `BH(C,h) = τ(h) - ∑_{α > 0} e^α(C) α(h) / (e^α(C) - 1) t_α`, in the degree one
part of the trigonometric holonomy Lie algebra. The paper says: `The main problem we address in the
present paper is to describe the closure of ψ(T^reg), i.e. we describe all possible limits of Bethe
Hamiltonians and the corresponding parameter space`, where `ψ(C) = Q(C)` is a map to a Grassmannian.
It closes with conjectures that extend the answer to Bethe subalgebras in Yangians and to quantum
cohomology of Springer resolutions.

What this edition states. It is a PARTIAL ANSWER: the paper's own result on its main problem, for
every finite reduced crystallographic root system, on the level of points. The closure of the set of
Bethe subspaces in the Grassmannian consists exactly of the direct sums `A(u) ⊕ G`, where `u` is a
point of the toric variety `Tbar` of the Weyl chambers, `A(u)` is spanned by the
`τ(h) - ∑_{α > 0} u_α α(h) / (u_α - 1) t_α` with `h` orthogonal to `Φ_u = {α | u_α = 1}`, and `G` is a
limit of Gaudin subspaces of the root system `Φ_u`. Moreover such a limit determines `Φ_u`, `G` and
all `u_α` with `α` outside the linear span of `Φ_u`.

Whose result: A. Ilin and L. Rybnikov, in the linked paper (section 5): the Corollary that describes
the subspaces `Q(x)` at all boundary points `x`, which with the extension in part 1 of Theorem A gives
the closure as a set, and the Proposition on the data that `Q(x)` determines. The proof in Lean is a
direct one by limits, without charts of the wonderful model.

What was wrong before: the earlier statement was only the auxiliary Lemma 3.5 on nested sets of
subspaces; no Bethe subspace, torus or limit occurred in it.

What is NOT covered: the closing conjectures (Yangians, quantum cohomology), which stay open; the
scheme structure of the wonderful model `X_Φ` (a point of `X_Φ` enters only as the pair `(u, G)`; by
Aguirre, Felder and Veselov the limits of Gaudin subspaces are the points of the De Concini and
Procesi model of `Φ_u`); full injectivity for the types A, B, C, D; the commutativity of the Bethe
subspaces (Toledano Laredo); the identification with the logarithmic tangent bundle.

Conventions. `M` is the dual of the Cartan subalgebra and contains the roots, `N` is the Cartan
subalgebra, `b` is a base and fixes the positive roots, `P.root' i h` is the number `α_i(h)`. `N`
carries its unique Hausdorff vector space topology. `Gr n E` is the Grassmannian with the quotient
topology from linearly independent `n`-tuples. `OnePoint ℂ` is the Riemann sphere. `Tbar` is the
closure of `T` in the product of spheres over all roots, which is the toric variety of the fan of
Weyl chambers. The first part of `main` says that the coordinates `Deg1` really are the span of the
generators in the Lie algebra given by generators and relations.
-/

namespace OMA.S_arxiv_2512_23478_c2

open Module

/-- The Grassmannian of `n`-dimensional subspaces of a complex vector space. -/
def Gr (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] : Type _ :=
  {L : Submodule ℂ E // finrank ℂ L = n}

/-- The subspace spanned by a linearly independent `n`-tuple, as a point of the Grassmannian. -/
def frameSpan (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    (v : {v : Fin n → E // LinearIndependent ℂ v}) : Gr n E :=
  ⟨Submodule.span ℂ (Set.range v.1), by simpa using finrank_span_eq_card v.2⟩

/-- The usual topology of the Grassmannian: the quotient topology from the linearly independent
`n`-tuples. -/
instance instTopGr (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :
    TopologicalSpace (Gr n E) :=
  TopologicalSpace.coinduced (frameSpan n E) inferInstance

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

section LieAlgebra

variable {P : RootPairing ι ℂ M N} (b : P.Base)

/-- The free generator `t_α` for the root with index `i`. -/
noncomputable def freeT (_b : P.Base) (i : ι) : FreeLieAlgebra ℂ (ι ⊕ N) :=
  FreeLieAlgebra.of ℂ (Sum.inl i)

/-- The free generator `τ(h)`. -/
noncomputable def freeTau (_b : P.Base) (h : N) : FreeLieAlgebra ℂ (ι ⊕ N) :=
  FreeLieAlgebra.of ℂ (Sum.inr h)

open scoped Classical in
/-- The element `δ(h) = τ(h) - 1/2 ∑_{α > 0} α(h) t_α`. -/
noncomputable def freeDelta (h : N) : FreeLieAlgebra ℂ (ι ⊕ N) :=
  freeTau b h - (1 / 2 : ℂ) • ∑ i : {i // b.IsPos i}, P.root' i h • freeT b i

/-- The defining relations of the trigonometric holonomy Lie algebra. In `rankTwo` the set `Ψ` runs
over the closed root subsystems of rank two. -/
inductive HolRel : FreeLieAlgebra ℂ (ι ⊕ N) → Prop
  | symm (i j : ι) (hij : P.root j = -P.root i) : HolRel (freeT b j - freeT b i)
  | rankTwo (Ψ : Finset ι) (hrefl : ∀ i ∈ Ψ, ∀ j ∈ Ψ, P.reflectionPerm i j ∈ Ψ)
      (hclosed : ∀ i ∈ Ψ, ∀ j ∈ Ψ, ∀ k, P.root k = P.root i + P.root j → k ∈ Ψ)
      (hrank : finrank ℂ (Submodule.span ℂ (P.root '' (Ψ : Set ι))) = 2)
      (i : ι) (hi : i ∈ Ψ) : HolRel ⁅freeT b i, ∑ j ∈ Ψ, freeT b j⁆
  | tauLinear (c₁ c₂ : ℂ) (h₁ h₂ : N) : HolRel
      (freeTau b (c₁ • h₁ + c₂ • h₂) - (c₁ • freeTau b h₁ + c₂ • freeTau b h₂))
  | tauComm (h₁ h₂ : N) : HolRel ⁅freeTau b h₁, freeTau b h₂⁆
  | deltaComm (i : ι) (h : N) (hi : P.root' i h = 0) : HolRel ⁅freeT b i, freeDelta b h⁆

/-- The trigonometric holonomy Lie algebra of the root system. -/
abbrev TrigHol : Type _ :=
  FreeLieAlgebra ℂ (ι ⊕ N) ⧸
    LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (ι ⊕ N)) {x | HolRel b x}

/-- The class in the trigonometric holonomy Lie algebra of an element of the free Lie algebra. -/
noncomputable def toHol (x : FreeLieAlgebra ℂ (ι ⊕ N)) : TrigHol b :=
  LieSubmodule.Quotient.mk x

/-- Coordinates on the degree one part of the trigonometric holonomy Lie algebra: the pair `(h, c)`
stands for `τ(h) + ∑_{α > 0} c_α t_α`. -/
abbrev Deg1 : Type _ := N × ({i // b.IsPos i} → ℂ)

open scoped Classical in
/-- The element `τ(h) + ∑_{α > 0} c_α t_α` with coordinates `(h, c)`. -/
noncomputable def gen (x : Deg1 b) : TrigHol b :=
  toHol b (freeTau b x.1) + ∑ i : {i // b.IsPos i}, x.2 i • toHol b (freeT b i)

end LieAlgebra

section Torus

variable (P : RootPairing ι ℂ M N)

/-- The torus `T = Hom(R, ℂˣ)`, with `R` the root lattice. -/
abbrev Torus : Type _ := Multiplicative (P.rootSpan ℤ) →* ℂˣ

/-- The value `e^α(C)` for the root `α` with index `i`. -/
noncomputable def ex (C : Torus P) (i : ι) : ℂ :=
  (C (Multiplicative.ofAdd (P.rootSpanMem ℤ i)) : ℂˣ)

/-- The regular elements of the torus: `e^α(C) ≠ 1` for every root `α`. -/
def IsRegular (C : Torus P) : Prop := ∀ i, ex P C i ≠ 1

/-- The toric variety of the fan of Weyl chambers, as the closure of the torus in the product of the
Riemann spheres over all roots, under the map `C ↦ (e^α(C))_α`. -/
def Tbar : Set (ι → OnePoint ℂ) :=
  closure (Set.range fun (C : Torus P) (i : ι) => ((ex P C i : ℂ) : OnePoint ℂ))

end Torus

section Subspaces

variable {P : RootPairing ι ℂ M N} (b : P.Base)

/-- The linear map `h ↦ τ(h) - ∑_{α > 0} c_α α(h) t_α` for given numbers `c_α`. -/
noncomputable def ham (c : ι → ℂ) : N →ₗ[ℂ] Deg1 b :=
  LinearMap.prod LinearMap.id (LinearMap.pi fun i : {i // b.IsPos i} => -(c i) • P.root' i)

/-- The Bethe subspace `Q(C)`: the span of all
`BH(C,h) = τ(h) - ∑_{α > 0} e^α(C) α(h) / (e^α(C) - 1) t_α`. -/
noncomputable def bethe (C : Torus P) : Submodule ℂ (Deg1 b) :=
  LinearMap.range (ham b fun i => ex P C i / (ex P C i - 1))

/-- The set `ψ(T^reg)` of all Bethe subspaces, in the Grassmannian of subspaces of dimension equal
to the rank. -/
def betheSet : Set (Gr (finrank ℂ N) (Deg1 b)) :=
  {L | ∃ C : Torus P, IsRegular P C ∧ L.1 = bethe b C}

/-- The function `u / (u - 1)` on the Riemann sphere, with value `1` at infinity. It is used only
away from `u = 1`. -/
noncomputable def frac (u : OnePoint ℂ) : ℂ := u.elim 1 fun z => z / (z - 1)

/-- The elements `h` of the Cartan subalgebra with `α(h) = 0` for all roots `α` with `u_α = 1`. -/
def perp (P : RootPairing ι ℂ M N) (u : ι → OnePoint ℂ) : Submodule ℂ N :=
  ⨅ i : ι, ⨅ _ : u i = ((1 : ℂ) : OnePoint ℂ), LinearMap.ker (P.root' i)

/-- The subspace `A(u)`: all `τ(h) - ∑_{α > 0} u_α α(h) / (u_α - 1) t_α` with `α(h) = 0` whenever
`u_α = 1`. The roots `α` with `u_α = 1` do not contribute to the sum. -/
noncomputable def regPart (u : ι → OnePoint ℂ) : Submodule ℂ (Deg1 b) :=
  (perp P u).map (ham b fun i => frac (u i))

open scoped Classical in
/-- The linear map `h ↦ ∑ α(h) / α(χ) t_α`, the sum over the positive roots `α` with `u_α = 1`. Its
values are the Gaudin Hamiltonians at `χ` of the root system `Φ_u = {α | u_α = 1}`. -/
noncomputable def gaudinMap (u : ι → OnePoint ℂ) (χ : N) : N →ₗ[ℂ] Deg1 b :=
  LinearMap.prod 0 (LinearMap.pi fun i : {i // b.IsPos i} =>
    if u i = ((1 : ℂ) : OnePoint ℂ) then (P.root' i χ)⁻¹ • P.root' i else 0)

/-- The set of all Gaudin subspaces of the root system `Φ_u = {α | u_α = 1}`, in the Grassmannian of
subspaces of dimension equal to the rank of `Φ_u`; the parameter `χ` is regular for `Φ_u`. -/
def gaudinSet (u : ι → OnePoint ℂ) :
    Set (Gr (finrank ℂ (Submodule.span ℂ (P.root '' {i | u i = ((1 : ℂ) : OnePoint ℂ)})))
      (Deg1 b)) :=
  {G | ∃ χ : N, (∀ i, u i = ((1 : ℂ) : OnePoint ℂ) → P.root' i χ ≠ 0) ∧
    G.1 = LinearMap.range (gaudinMap b u χ)}

end Subspaces

/-- For every finite reduced crystallographic root system with a base:
1. `(h, c) ↦ τ(h) + ∑ c_α t_α` identifies the coordinate space with the span of the generators in
   the trigonometric holonomy Lie algebra;
2. the closure of the set of Bethe subspaces consists exactly of the subspaces `A(u) + G`, with `u` a
   point of the toric variety and `G` a limit of Gaudin subspaces of `Φ_u`;
3. these sums are direct;
4. the limit determines `Φ_u`, `G`, and `u_α` for every root `α` outside the span of `Φ_u`. -/
theorem main : ∀ {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] [T2Space N]
    (P : RootPairing ι ℂ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base),
    (Function.Injective (gen b) ∧
      Set.range (gen b) = (Submodule.span ℂ
        (Set.range fun x : ι ⊕ N => toHol b (FreeLieAlgebra.of ℂ x)) : Set (TrigHol b))) ∧
    ((fun L : Gr (finrank ℂ N) (Deg1 b) => L.1) '' closure (betheSet b) =
      {L : Submodule ℂ (Deg1 b) | ∃ u ∈ Tbar P, ∃ G ∈ closure (gaudinSet b u),
        L = regPart b u ⊔ G.1}) ∧
    (∀ u ∈ Tbar P, ∀ G ∈ closure (gaudinSet b u), Disjoint (regPart b u) G.1) ∧
    (∀ u ∈ Tbar P, ∀ u' ∈ Tbar P, ∀ G ∈ closure (gaudinSet b u), ∀ G' ∈ closure (gaudinSet b u'),
      regPart b u ⊔ G.1 = regPart b u' ⊔ G'.1 →
        (∀ i, u i = ((1 : ℂ) : OnePoint ℂ) ↔ u' i = ((1 : ℂ) : OnePoint ℂ)) ∧
        G.1 = G'.1 ∧
        ∀ i, P.root i ∉ Submodule.span ℂ (P.root '' {j | u j = ((1 : ℂ) : OnePoint ℂ)}) →
          u i = u' i) := by sorry

end OMA.S_arxiv_2512_23478_c2
