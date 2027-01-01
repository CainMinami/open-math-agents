import OMAStatements.S_oeis_a376992
import Mathlib

open Filter Topology

/-!
# From logarithmic prime mass to the ratio of consecutive decimal minima

H1 concerns a single weighted sum. H2 extracts an element in each fixed
relative interval from positive square-root growth. H3 passes from these
intervals to actual minima, including the possibility of early empty decades.
-/

namespace OMA.R_oeis_a376992_R2


def H1 : Prop :=
  let P := fun p : ℕ => p.Prime ∧ (∃ j : ℕ, p = j ^ 2 + (j + 1) ^ 2)
  ∃ C : ℝ, 0 < C ∧ Tendsto (fun x : ℝ =>
    (∑ p ∈ Finset.Icc 1 ⌊x⌋₊, @ite ℝ (P p) (Classical.propDecidable _) (Real.log p) 0)
      / Real.sqrt x) atTop (𝓝 C)

def H2 : Prop :=
  ∀ P : ℕ → Prop, ∀ C : ℝ, 0 < C →
    Tendsto (fun x : ℝ =>
      (∑ p ∈ Finset.Icc 1 ⌊x⌋₊, @ite ℝ (P p) (Classical.propDecidable _) (Real.log p) 0)
        / Real.sqrt x) atTop (𝓝 C) →
    ∀ c : ℝ, 1 < c → ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, P p ∧ x < p ∧ (p : ℝ) ≤ c*x

def H3 : Prop :=
  ∀ P : ℕ → Prop, (∀ c : ℝ, 1 < c →
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, P p ∧ x < p ∧ (p : ℝ) ≤ c*x) →
    let b := fun n : ℕ => sInf {p : ℕ | P p ∧ (Nat.digits 10 p).length = n}
    Tendsto (fun n : ℕ => (b (n+1) : ℝ) / b n) atTop (𝓝 10)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a376992.main := by
  rintro ⟨C, pos, lim⟩ grow digits
  let P := fun p : ℕ => p.Prime ∧ (∃ j : ℕ, p = j ^ 2 + (j + 1) ^ 2)
  have eq (n : ℕ) : OMA.S_oeis_a376992.a n =
      sInf {p : ℕ | P p ∧ (Nat.digits 10 p).length = n} := by
    unfold OMA.S_oeis_a376992.a
    unfold P
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    tauto
  simp_rw [eq]
  exact digits P (grow P C pos lim)

end OMA.R_oeis_a376992_R2
