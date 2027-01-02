-- corrects: arxiv-2309.15654
import Mathlib

/-!
# The resilience tractability conjecture holds for the query S(x), R(x,y), R(y,x), R(y,y)

Manuel Bodirsky, Žaneta Semanišinová, Carsten Lutz,
*The Complexity of Resilience Problems via Valued Constraint Satisfaction*,
https://arxiv.org/abs/2309.15654
Credit: @Harry-Jing

**What the source asks.** The paper attaches to a union of conjunctive queries `μ` and a set `σ` of
exogenous relations a valued structure `Γ(B, σ)`, where `B` is a dual of `μ`, and proves one
hardness condition and one tractability condition for its resilience problem. It conjectures that the
two conditions match (Conjecture 8.26, the resilience tractability conjecture): if the hardness
condition fails, then there is a dual `B` of `μ` whose automorphism group contains the automorphism
group of a finitely bounded homogeneous structure `A`, such that `Γ(B, σ)` has a fractional
polymorphism of arity at least `2` which is canonical and pseudo cyclic with respect to `Aut(A)`.

**What this edition states.** A partial answer: the conjecture for the one query that the paper
singles out and settles in Section 8.6, `μ = ∃ x y, S(x) ∧ R(x,y) ∧ R(y,x) ∧ R(y,y)`. The complexity
of its resilience problem had been stated as an open problem by Freire, Gatterbauer, Immerman and
Meliou, and deciding it is one of the results announced in the abstract. The theorem is
Proposition 8.29 of the paper (Bodirsky, Semanišinová, Lutz): the conclusion of the conjecture holds
for `μ`, with `A = B` and arity `2`, and it holds without using the hypothesis that the hardness
condition fails. One dual `B` and one fractional operation `ω` serve for every set `σ` of exogenous
relations. (The paper writes this out for `σ = ∅`; its Lemma 6.9 gives the same `ω` for every `σ`, since
making a relation exogenous replaces its cost function by the relation of its minimisers.)

**What is not covered.** The conjecture for general unions of conjunctive queries is open, and nothing is
claimed here about any other query (the paper also settles unions of queries that are homomorphically
equivalent to trees, and a few more examples). The consequence that the resilience problem of `μ` is solvable in polynomial time
(Theorem 7.19 and Proposition 8.20 of the paper) is not stated, since it needs a formal model of
computation.

**What the earlier statement got wrong.** It formalised Lemma 3.3 of the paper (the cost of an instance
is attained when the automorphism group is oligomorphic), an auxiliary lemma that says nothing about
duals, resilience, fractional polymorphisms or the conjecture.

**Conventions.** Structures, homomorphisms, embeddings, automorphisms, sentences, universal sentences and
homogeneity (`IsUltrahomogeneous`) are those of Mathlib's `FirstOrder.Language`. The cost functions
of `Γ(B, σ)` only take the values `0`, `1` and `∞`, so they are functions into `ℝ≥0∞`, and the
expected value in the definition of a fractional polymorphism is the Lebesgue integral `∫⁻`, which
always exists. An operation of arity `ℓ` on `C` is a function `(Fin ℓ → C) → C`. A fractional operation
`ω` is canonical (pseudo cyclic) when `ω`-almost every operation is, which is Definition 7.5 of the paper.
-/

open FirstOrder MeasureTheory
open FirstOrder.Language
open scoped ENNReal

namespace OMA.S_arxiv_2309_15654_c2

/-- A structure `B` is a dual of the sentence `μ` when a finite structure `A` has a homomorphism to `B`
if and only if `A` does not satisfy `μ` (Section 8.2 of the paper). -/
def IsDual {L : FirstOrder.Language.{0, 0}} (B : Type) [L.Structure B] (μ : L.Sentence) : Prop :=
  ∀ (A : Type) [L.Structure A] [Finite A], Nonempty (A →[L] B) ↔ ¬ A ⊨ μ

/-- A structure `B` is finitely bounded when a single universal first-order sentence `φ` describes its
age: a finite structure embeds into `B` if and only if it satisfies `φ`. -/
def FinitelyBounded (L : FirstOrder.Language.{0, 0}) (B : Type) [L.Structure B] : Prop :=
  ∃ φ : L.Sentence, BoundedFormula.IsUniversal φ ∧
    ∀ (A : Type) [L.Structure A] [Finite A], Nonempty (A ↪[L] B) ↔ A ⊨ φ

open Classical in
/-- The cost functions of the valued structure `Γ(B, σ)` (Definition 8.10 of the paper). A tuple in
the relation costs `0`; a tuple outside the relation costs `∞` when the relation symbol is exogenous
(a member of `σ`) and costs `1` otherwise. -/
noncomputable def cost {L : FirstOrder.Language.{0, 0}} {B : Type} [L.Structure B]
    (σ : Set (Σ n, L.Relations n)) {n : ℕ} (r : L.Relations n) (x : Fin n → B) : ℝ≥0∞ :=
  if Structure.RelMap r x then 0 else if (⟨n, r⟩ : Σ n, L.Relations n) ∈ σ then ∞ else 1

/-- The operations of arity `ℓ` on the set `C`. -/
def Op (C : Type) (ℓ : ℕ) : Type := (Fin ℓ → C) → C

/-- The topology of pointwise convergence on the set of operations, where `C` is discrete. -/
instance (C : Type) (ℓ : ℕ) : TopologicalSpace (Op C ℓ) :=
  @Pi.topologicalSpace (Fin ℓ → C) (fun _ => C) (fun _ => ⊥)

/-- The Borel sets of the topology of pointwise convergence. A fractional operation of arity `ℓ` on `C`
is a probability measure on this measurable space (Definition 6.1 of the paper). -/
instance (C : Type) (ℓ : ℕ) : MeasurableSpace (Op C ℓ) := borel (Op C ℓ)

/-- The operation `f` applied componentwise to the tuples `a 0, …, a (ℓ - 1)` of length `k`. -/
def Op.app {C : Type} {ℓ k : ℕ} (f : Op C ℓ) (a : Fin ℓ → Fin k → C) : Fin k → C :=
  fun i => f (fun j => a j i)

/-- The fractional operation `ω` improves the cost function `V` of arity `k`: for all `k`-tuples
`a 0, …, a (ℓ - 1)` the expected value of `V (f (a 0, …, a (ℓ - 1)))`, for `f` distributed according
to `ω`, is at most the average of `V (a 0), …, V (a (ℓ - 1))` (Definition 6.2 of the paper). -/
def Improves {C : Type} {ℓ k : ℕ} (ω : Measure (Op C ℓ)) (V : (Fin k → C) → ℝ≥0∞) : Prop :=
  ∀ a : Fin ℓ → Fin k → C, ∫⁻ f, V (f.app a) ∂ω ≤ (∑ j, V (a j)) / ℓ

/-- The automorphism group of a structure, as a set of permutations of its domain. -/
def Aut (L : FirstOrder.Language.{0, 0}) (B : Type) [L.Structure B] : Set (Equiv.Perm B) :=
  Set.range fun g : B ≃[L] B => g.toEquiv

/-- Two `k`-tuples lie in the same orbit of the permutation group `G`. -/
def SameOrbit {C : Type} (G : Set (Equiv.Perm C)) {k : ℕ} (s t : Fin k → C) : Prop :=
  ∃ g ∈ G, ∀ i, g (s i) = t i

/-- The closure of `G` in the space of all functions `C → C` with respect to the topology of pointwise
convergence, `C` being discrete: the functions that agree on every finite set with a member of `G`. -/
def groupClosure {C : Type} (G : Set (Equiv.Perm C)) : Set (C → C) :=
  {e | ∀ F : Finset C, ∃ g ∈ G, ∀ x ∈ F, g x = e x}

/-- The operation `f` is canonical with respect to `G`: for every `k`, the orbit of the `k`-tuple
`f (a 0, …, a (ℓ - 1))` only depends on the orbits of the `k`-tuples `a 0, …, a (ℓ - 1)`
(Definition 7.3 of the paper). -/
def Canonical {C : Type} {ℓ : ℕ} (G : Set (Equiv.Perm C)) (f : Op C ℓ) : Prop :=
  ∀ (k : ℕ) (a b : Fin ℓ → Fin k → C), (∀ j, SameOrbit G (a j) (b j)) →
    SameOrbit G (f.app a) (f.app b)

/-- The operation `f` is pseudo cyclic with respect to `G`: there are `e₁, e₂` in the closure of `G`
with `e₁ (f (x₁, x₂, …, x_ℓ)) = e₂ (f (x₂, …, x_ℓ, x₁))` for all arguments (Definition 7.2 of the
paper). The map `finRotate ℓ` is the cyclic shift `j ↦ j + 1` of the index set. -/
def PseudoCyclic {C : Type} {ℓ : ℕ} (G : Set (Equiv.Perm C)) (f : Op C ℓ) : Prop :=
  ∃ e₁ ∈ groupClosure G, ∃ e₂ ∈ groupClosure G,
    ∀ x : Fin ℓ → C, e₁ (f x) = e₂ (f (x ∘ finRotate ℓ))

/-- The relation symbols of the query: a unary symbol `S` and a binary symbol `R`. -/
inductive Sym : ℕ → Type
  | S : Sym 1
  | R : Sym 2

/-- The relational signature `τ = {S, R}`. -/
def τ : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Sym⟩

/-- The symbol `S` as a relation symbol of `τ`. -/
abbrev symS : τ.Relations 1 := Sym.S

/-- The symbol `R` as a relation symbol of `τ`. -/
abbrev symR : τ.Relations 2 := Sym.R

/-- The conjunctive query `∃ x y, S(x) ∧ R(x,y) ∧ R(y,x) ∧ R(y,y)`, a first-order sentence over `τ`.
The bound variable `x` is `&0` and the bound variable `y` is `&1`. -/
def query : τ.Sentence :=
  ∃' ∃' (symS.boundedFormula₁ (&0) ⊓ symR.boundedFormula₂ (&0) (&1) ⊓
    symR.boundedFormula₂ (&1) (&0) ⊓ symR.boundedFormula₂ (&1) (&1))

/-- There is a countable, finitely bounded and homogeneous dual `B` of the query, and a fractional
operation `ω` of arity `2` on `B`, such that `ω` is canonical and pseudo cyclic with respect to
`Aut(B)`, and such that for every set `σ` of exogenous relations `ω` is a fractional polymorphism of
the valued structure `Γ(B, σ)`. -/
theorem main :
    ∃ (B : Type) (_ : Countable B) (_ : τ.Structure B),
      IsDual B query ∧ τ.IsUltrahomogeneous B ∧ FinitelyBounded τ B ∧
      ∃ ω : Measure (Op B 2), IsProbabilityMeasure ω ∧
        (∀ᵐ f ∂ω, Canonical (Aut τ B) f) ∧
        (∀ᵐ f ∂ω, PseudoCyclic (Aut τ B) f) ∧
        ∀ (σ : Set (Σ n, τ.Relations n)) (n : ℕ) (r : τ.Relations n),
          Improves ω (cost σ r : (Fin n → B) → ℝ≥0∞) := by
  sorry

end OMA.S_arxiv_2309_15654_c2
