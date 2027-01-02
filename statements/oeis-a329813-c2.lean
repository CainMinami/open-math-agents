-- corrects: oeis-a329813
import Mathlib

/-!
Andres Cicuttin's conjecture in https://oeis.org/A329813.
The strict order gives distinctness for the unit seed. The scaling law
determines the limits even on the exceptional loci where they coincide.
-/
namespace OMA.S_oeis_a329813_c2

open Filter Topology

def recurrence (b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, b (n+2) = ((n : ℝ)+2) * b (n+1) / b n

noncomputable def scale (x y : ℝ) : ℕ → ℝ
  | 1 => y
  | 2 => y/x
  | 3 => 1/x
  | 4 => 1/y
  | 5 => x/y
  | _ => x

theorem main :
    ∃ c : ℕ → ℝ,
      (0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 6 ∧ c 6 < c 3 ∧ c 3 < c 5 ∧ c 5 < c 4) ∧
      ∀ b : ℕ → ℝ, b 0 ≠ 0 → b 1 ≠ 0 → recurrence b →
      ∀ i : ℕ, 1 ≤ i → i ≤ 6 →
        Tendsto (fun n : ℕ => b (6*n+i) / ((6*n+i : ℕ) : ℝ))
          atTop (𝓝 (c i * scale (b 0) (b 1) i)) := by sorry

end OMA.S_oeis_a329813_c2
