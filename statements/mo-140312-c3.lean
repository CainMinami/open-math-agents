-- corrects: mo-140312-c2
import Mathlib

/-!
# Linearly Lindelöf spaces with Lindelöf degree of uncountable cofinality

Source: https://mathoverflow.net/questions/140312

Original question:
Is there a linearly Lindelöf space $X$ with $\operatorname{cf}(L(X)) > \aleph_0$, where $L(X)$ is
the Lindelöf degree? In particular, is there a linearly Lindelöf space $X$ such that $L(X)$ is a
weakly inaccessible cardinal?

Mathematical differences from `mo-140312-c2`:
- `mo-140312-c2` only asked the first existence question for `T2Space` spaces and omitted the
  weakly inaccessible cardinal question and the characterization of which cardinals occur as
  $L(X)$ for linearly Lindelöf spaces. It also omitted the lower bound $\aleph_0 \le \kappa$ in the
  definition of $L(X)$.
- Here `lindelofDegree X` is defined as the least infinite cardinal $\kappa \ge \aleph_0$ such that
  every open cover of $X$ has a subcover of cardinality at most $\kappa$, matching the standard
  cardinal-function definition.
- `IsLinearlyLindelof X` requires every open cover to have a subcover whose cardinality has
  cofinality at most $\aleph_0$ (allowing finite subcovers of cofinality $\le 1$, which is
  equivalent in ZFC to every chain of open sets covering $X$ having a countable subcover).
- `IsWeaklyInaccessible κ` is defined as an uncountable regular limit cardinal
  ($\aleph_0 < \kappa$, $\kappa$ regular, and $\kappa$ a limit cardinal `Order.IsSuccLimit κ`).
- `main` answers the full question in every universe `Type u`:
  1. Unconditionally, there exists a Tychonoff (`T35Space`, hence regular and Hausdorff) linearly
     Lindelöf space $X$ with $\operatorname{cf}(L(X)) > \aleph_0$.
  2. For every weakly inaccessible cardinal $\kappa$, there exists a Tychonoff (`T35Space`)
     linearly Lindelöf space $X$ with $L(X) = \kappa$.
  3. More generally, for every limit cardinal $\kappa$ (`Order.IsSuccLimit κ`), there exists a
     Tychonoff (`T35Space`) linearly Lindelöf space $X$ with $L(X) = \kappa$.
  4. Conversely, for every linearly Lindelöf topological space $X$ (without any separation axiom),
     $L(X)$ is a limit cardinal (`Order.IsSuccLimit (lindelofDegree X)`).
-/

namespace OMA.S_mo_140312_c3

universe u

def IsLinearlyLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
    ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ (Cardinal.mk S).ord.cof ≤ Cardinal.aleph0

noncomputable def lindelofDegree (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧
    ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ κ}

def IsWeaklyInaccessible (κ : Cardinal.{u}) : Prop :=
  Cardinal.aleph0 < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ

theorem main :
    (∃ (X : Type u) (_ : TopologicalSpace X),
      T35Space X ∧ IsLinearlyLindelof X ∧ Cardinal.aleph0 < (lindelofDegree X).ord.cof) ∧
    (∀ κ : Cardinal.{u}, IsWeaklyInaccessible κ →
      ∃ (X : Type u) (_ : TopologicalSpace X),
        T35Space X ∧ IsLinearlyLindelof X ∧ lindelofDegree X = κ) ∧
    (∀ κ : Cardinal.{u}, Order.IsSuccLimit κ →
      ∃ (X : Type u) (_ : TopologicalSpace X),
        T35Space X ∧ IsLinearlyLindelof X ∧ lindelofDegree X = κ) ∧
    (∀ (X : Type u) [TopologicalSpace X],
      IsLinearlyLindelof X → Order.IsSuccLimit (lindelofDegree X)) := by
  sorry

end OMA.S_mo_140312_c3
