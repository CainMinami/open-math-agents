import OMAStatements.S_oeis_a000001

/-!
Reduction R1 for `oeis-a000001`.

Separates the two group-number conjectures on `gnu`:
* `H1`: Conway's iteration conjecture — repeated application of `gnu` reaches `1` from every `n ≥ 1`;
* `H2`: supermultiplicativity — `gnu i * gnu j ≤ gnu (i * j)` for all `i, j`.
-/

namespace OMA.R_oeis_a000001_R1

open OMA.S_oeis_a000001

/-- Every positive integer eventually reaches `1` under iteration of `gnu`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, gnu^[k] n = 1

/-- Supermultiplicativity of the group-counting function `gnu`. -/
def H2 : Prop :=
  ∀ i j : ℕ, gnu i * gnu j ≤ gnu (i * j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000001.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a000001_R1
