import FormalConjectures.Wikipedia.conjecture_1_3_to_2_3

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R4

/-- Base case of the `1/3-2/3` conjecture for non-total posets of cardinality at most two. -/
def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·)) (hcard : Nat.card P ≤ 2)
    (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1 / 3) (2 / 3)

/-- The `1/3-2/3` conjecture for non-total posets of cardinality at least three. -/
def H2 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·)) (hcard : 3 ≤ Nat.card P)
    (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1 / 3) (2 / 3)

theorem main : H1 → H2 → type_of% @Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3 := by
  intro h1 h2 P _ _ not_total total_ext total_ext_def
  by_cases hc : Nat.card P ≤ 2
  · exact h1 P not_total hc total_ext total_ext_def
  · exact h2 P not_total (by omega) total_ext total_ext_def

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R4
