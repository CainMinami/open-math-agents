import OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R1

/-!
# Finite-prefix vs asymptotic-tail decomposition for the Lennon–Pittel reciprocal-moment bound

Refines `OMA.R_LennonPittel_lennon_pittel_conjecture_R1.H2` by proving unconditionally that any
sequence `I : ℕ → ℝ≥0∞` that is pointwise finite (`∀ n, I n < ∞`) and uniformly bounded by a
finite constant `C₁ ≠ ∞` from some threshold `N₀` onward is globally uniformly bounded by a finite
constant `C = max ((Finset.range N₀).sup I) C₁ ≠ ∞`.

Splits the uniform normalized reciprocal-moment bound into:
* `H1`: Pointwise finiteness of the normalized reciprocal moment for every fixed size `n : ℕ`.
* `H2`: Eventual uniform finiteness: existence of a threshold `N₀` and finite bound `C₁ ≠ ∞` valid
  for all `n ≥ N₀`.
-/

namespace OMA.R_LennonPittel_lennon_pittel_conjecture_R1_H2_R1

open MeasureTheory
open scoped ENNReal

private lemma exists_global_bound_of_finite_and_tail (I : ℕ → ℝ≥0∞)
    (hfin : ∀ n : ℕ, I n < ∞)
    (htail : ∃ (N₀ : ℕ) (C₁ : ℝ≥0∞), C₁ ≠ ∞ ∧ ∀ n : ℕ, N₀ ≤ n → I n ≤ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ, I n ≤ C := by
  obtain ⟨N₀, C₁, hC₁, hle⟩ := htail
  let C₀ : ℝ≥0∞ := (Finset.range N₀).sup I
  have hC₀_lt : C₀ < ∞ := (Finset.sup_lt_iff (by simp)).mpr fun n _ => hfin n
  have hC₀_ne : C₀ ≠ ∞ := ne_of_lt hC₀_lt
  refine ⟨max C₀ C₁, max_ne_top hC₀_ne hC₁, fun n => ?_⟩
  by_cases hn : n < N₀
  · exact le_trans (Finset.le_sup (f := I) (Finset.mem_range.mpr hn)) (le_max_left C₀ C₁)
  · exact le_trans (hle n (by omega)) (le_max_right C₀ C₁)

/-- Pointwise finiteness of the normalized reciprocal moment for every fixed size `n`. -/
def H1 : Prop :=
  ∀ n : ℕ,
    (∫⁻ p : StableMarriage.Profile n,
      ENNReal.ofReal (StableMarriage.expectedNumStableMatchings n /
        (StableMarriage.numStableMatchings p : ℝ)) ∂(StableMarriage.uniformProfile n).toMeasure) < ∞

/-- Eventual uniform normalized reciprocal-moment bound: valid for all `n ≥ N₀`. -/
def H2 : Prop :=
  ∃ (N₀ : ℕ) (C₁ : ℝ≥0∞), C₁ ≠ ∞ ∧ ∀ n : ℕ, N₀ ≤ n →
    (∫⁻ p : StableMarriage.Profile n,
      ENNReal.ofReal (StableMarriage.expectedNumStableMatchings n /
        (StableMarriage.numStableMatchings p : ℝ)) ∂(StableMarriage.uniformProfile n).toMeasure) ≤ C₁

theorem main : H1 → H2 → OMA.R_LennonPittel_lennon_pittel_conjecture_R1.H2 := by
  intro h1 h2
  exact exists_global_bound_of_finite_and_tail _ h1 h2

end OMA.R_LennonPittel_lennon_pittel_conjecture_R1_H2_R1
