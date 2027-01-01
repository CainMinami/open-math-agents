-- corrects: mo-120922
import Mathlib

/-!
# Cardinality of Tychonoff star compact spaces with a G-delta diagonal

Source: https://mathoverflow.net/questions/120922 (CC BY-SA).

The parent statement `statements/mo-120922.lean` refutes only the literal strict
inequality `#X < 2^ℵ₀` (the question writes less than `2^ω₀`, and in comments the
asker confirms less-than-or-equal-to was intended; flagged on 2026-12-01). This
corrected edition preserves the parent theorem verbatim and adds the non-strict
bound `#X ≤ 2^ℵ₀` in three standard settings, including the metrizable case
from Joseph Van Name's answer (answer 120944, score 5, not accepted):

1. Parent theorem verbatim: it is not true that every Tychonoff star compact
   space with a `G_δ`-diagonal has cardinality strictly less than `2^ℵ₀`.
2. Answer 120944 (Joseph Van Name): every metrizable star compact space `X : Type`
   has cardinality at most `2^ℵ₀`.
3. Countably compact case: every countably compact space `X : Type` with a
   `G_δ`-diagonal is star compact and has cardinality at most `2^ℵ₀`.
4. Compact Hausdorff case: every compact Hausdorff space `X : Type` with a
   `G_δ`-diagonal is second countable and has cardinality at most `2^ℵ₀`.
5. Every star compact space is pseudocompact (every continuous function `X → ℝ`
   is bounded).

Not covered: whether `#X ≤ 2^ℵ₀` holds for arbitrary Tychonoff star compact spaces
with a `G_δ`-diagonal (beyond metrizable, countably compact, and compact Hausdorff
ones), and Problem 4.8 of van Mill, Tkachuk, and Wilson (2007) on metrizability.
The MathOverflow question has score 1, 1 answer, and 4 comments.

Credit: @marcusbuffett, @yhay81.
-/

namespace OMA.S_mo_120922_c2

/-- `X` is star compact: for every open cover `𝒰` there is a compact `K ⊆ X` such that every
point of `X` lies in a member of `𝒰` that meets `K`. -/
def StarCompact (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ U ∈ 𝒰, x ∈ U ∧ (U ∩ K).Nonempty

/-- `X` is countably compact: every countable open cover has a finite subcover. -/
def CountablyCompact (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set X, (∀ n, IsOpen (𝒰 n)) → ⋃ n, 𝒰 n = Set.univ →
    ∃ F : Finset ℕ, ⋃ n ∈ F, 𝒰 n = Set.univ

theorem main :
    (¬ ∀ (X : Type) [TopologicalSpace X] [T35Space X],
        StarCompact X → IsGδ (Set.diagonal X) → Cardinal.mk X < 2 ^ Cardinal.aleph0) ∧
    (∀ (X : Type) [MetricSpace X], StarCompact X → Cardinal.mk X ≤ 2 ^ Cardinal.aleph0) ∧
    (∀ (X : Type) [TopologicalSpace X], CountablyCompact X → IsGδ (Set.diagonal X) →
        StarCompact X ∧ Cardinal.mk X ≤ 2 ^ Cardinal.aleph0) ∧
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
        IsGδ (Set.diagonal X) → SecondCountableTopology X ∧ Cardinal.mk X ≤ 2 ^ Cardinal.aleph0) ∧
    (∀ (X : Type) [TopologicalSpace X], StarCompact X →
        ∀ f : X → ℝ, Continuous f → ∃ M : ℝ, ∀ x : X, |f x| ≤ M) := by
  sorry

end OMA.S_mo_120922_c2
