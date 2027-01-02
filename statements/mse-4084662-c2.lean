-- corrects: mse-4084662
import Mathlib

/-!
Is there a topological space of cardinality `κ` containing all metric spaces of cardinality `κ`?
https://math.stackexchange.com/questions/4084662/is-there-a-topological-space-of-cardinality-kappa-containing-all-metric-space
Credit: @Harry-Jing

What the source asks: for an uncountable cardinal `κ`, is there a topological space `X` of cardinality `κ` in which
every metrizable space of cardinality `κ` embeds topologically? The asker's edit settles `κ ^ ℵ₀ = κ` (positively, by
Kowalsky's hedgehog theorem) and says that the question is still open for the other cardinals. The thread has no answer.

What this edition states: a PARTIAL ANSWER, as a theorem about all cardinals of a class and not about one example.
1. In ZFC: the answer is yes for every uncountable `κ` such that `μ ^ ℵ₀ ≤ κ` for all `μ < κ`. This contains the case
   settled in the source (if `κ ^ ℵ₀ = κ` then `μ ^ ℵ₀ ≤ κ ^ ℵ₀ = κ`), and it also contains cardinals with
   `κ ^ ℵ₀ > κ`, namely those of countable cofinality such that `μ ^ ℵ₀ ≤ κ` for all `μ < κ` (for instance every
   strong limit cardinal of countable cofinality), which are among the other cardinals that the source leaves open.
2. Hence, under the generalized continuum hypothesis, the answer is yes for every uncountable cardinal `κ`. So a
   negative answer for some uncountable `κ` cannot be proved in ZFC (if ZFC is consistent).

Whose result: the case `κ ^ ℵ₀ = κ` is the one the source derives from Kowalsky's theorem. The single case
`κ = ℶ_ω` was proved on this site, in the proof of the earlier statement mse-4084662. The extension to all the
cardinals of part 1, and part 2, are proved directly in the accompanying Lean proof, which develops the idea of that
earlier proof; a brief search found no published reference for them.

What the earlier statement got wrong: it only asked for one single uncountable `κ` with `κ ^ ℵ₀ ≠ κ` and a universal
space, so that one convenient example settled it, while the source asks about the cardinals `κ` in general.

What is NOT covered: uncountable `κ` with `μ ^ ℵ₀ > κ` for some `μ < κ`. These are the uncountable `κ < 2 ^ ℵ₀` (for
instance `κ = ℵ₁` when the continuum hypothesis fails) and the failures of the singular cardinals hypothesis above the
continuum. Nothing is claimed about them.

Conventions: all spaces live in an arbitrary fixed universe `Type u`, and `κ` is a cardinal of that universe. As in the
source, `X` is an arbitrary topological space (it is not claimed to be metrizable), and embed means a topological
embedding, `Topology.IsEmbedding`.
-/

namespace OMA.S_mse_4084662_c2

open Cardinal

universe u

/-- `HasUniversalSpace κ`: there is a topological space `X` of cardinality `κ` such that every metrizable topological
space of cardinality `κ` is homeomorphic to a subspace of `X`. -/
def HasUniversalSpace (κ : Cardinal.{u}) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X), #X = κ ∧
    ∀ (Y : Type u) [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y], #Y = κ →
      ∃ f : Y → X, Topology.IsEmbedding f

/-- The generalized continuum hypothesis, for the cardinals of the universe `Type u`. -/
def GCH : Prop := ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → (2 : Cardinal.{u}) ^ μ = Order.succ μ

theorem main :
    (∀ κ : Cardinal.{u}, ℵ₀ < κ → (∀ μ < κ, μ ^ ℵ₀ ≤ κ) → HasUniversalSpace κ) ∧
      (GCH.{u} → ∀ κ : Cardinal.{u}, ℵ₀ < κ → HasUniversalSpace κ) := by sorry

end OMA.S_mse_4084662_c2
