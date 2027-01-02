import OMAReductions.R_oeis_a267861_c2_R1

-- Reduction oeis-a267861-c2.R1.H2.R1 of step oeis-a267861-c2.R1.H2.

/-!
The tail `20000 < n` of the parent hypothesis bundles three independent claims: existence of a
representation, the exceptional list for unique representations, and the quartic representation.
They are separated here: `H1` is existence, `H2` says no `n > 20000` has exactly one representation
(every listed exception is at most `2175`), and `H3` is the quartic claim.
-/

namespace OMA.R_oeis_a267861_c2_R1_H2_R1

open OMA.S_oeis_a267861_c2

/-- Every `n > 20000` has a representation. -/
def H1 : Prop := ∀ n : ℕ, 20000 < n → ∃ r, Represents n r

/-- No `n > 20000` has a unique representation. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → ¬ ∃! r, Represents n r

/-- Every `n > 20000` is a value of the quartic form. -/
def H3 : Prop := ∀ n : ℕ, 20000 < n → ∃ u v w x y z : ℕ, n = quartic u v w x y z

theorem main : H1 → H2 → H3 → OMA.R_oeis_a267861_c2_R1.H2 := by
  intro h1 h2 h3 n hn
  refine ⟨fun _ => ⟨h1 n hn, fun hu => absurd hu (h2 n hn)⟩, fun _ _ => h3 n hn⟩

end OMA.R_oeis_a267861_c2_R1_H2_R1
