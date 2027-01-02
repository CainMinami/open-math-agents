-- corrects: mo-483088
import Mathlib

/-!
# Explicit leftmost-branch uniformization for closed sections in Baire space

Source: https://mathoverflow.net/questions/483088
Credit: @yhay81

The parent statement `mo-483088` defined the deterministic least-digit recursion `advance`,
but its `theorem main` only asserted the existential `∃ f : I → SeqN, ...` without mentioning
`advance` or any canonical selector property, allowing a 3-line proof via `Classical.choose`
that never used closedness or `advance`.

This corrected edition builds the explicit leftmost-branch selector `leftmostBranch P` by
iterating `advance` and states that for every family `A : I → SeqN → Prop` of closed sections
in Baire space `ℕ → ℕ` (closedness expressed by finite-prefix approximation),
`f r := leftmostBranch (A r)` satisfies:
1. `A (rank x) (f (rank x))` whenever `A (rank x)` is nonempty, and
2. `f r` is lexicographically least in `A r`: for every `y` with `A r y` and every `n`,
   if `∀ i < n, y i = f r i`, then `f r n ≤ y n`.

Not covered: non-closed sections under determinacy (AD) or definable uniformization without
classical logic.
-/

namespace OMA.S_mo_483088_c2

/-- Baire space `ℕ → ℕ`. -/
abbrev SeqN := ℕ → ℕ

/-- The length-`n` prefix of `s` extends to a member of `P`. -/
def ExtendsTo (P : SeqN → Prop) (s : SeqN) (n : ℕ) : Prop :=
  ∃ y, P y ∧ ∀ i < n, y i = s i

/-- One step of the deterministic least-digit recursion at coordinate `n`. -/
noncomputable def advance (P : SeqN → Prop) (n : ℕ) (s : SeqN) : SeqN := by
  classical
  let Q := fun d : ℕ => ExtendsTo P (Function.update s n d) (n + 1)
  exact Function.update s n (if h : ∃ d, Q d then Nat.find h else 0)

/-- The `n`-th approximation obtained by iterating `advance` from the zero sequence. -/
noncomputable def stage (P : SeqN → Prop) : ℕ → SeqN
  | 0 => fun _ => 0
  | n + 1 => advance P n (stage P n)

/-- The explicit leftmost-branch selector on `P`. -/
noncomputable def leftmostBranch (P : SeqN → Prop) : SeqN :=
  fun n => stage P (n + 1) n

/-- For any family of closed sections `A : I → SeqN → Prop`, the explicit selector
`r ↦ leftmostBranch (A r)` selects the lexicographically least element of every nonempty
section `A r`. -/
theorem main :
    ∀ (I : Type) (rank : SeqN → I) (A : I → SeqN → Prop),
      (∀ r y, (∀ n, ExtendsTo (A r) y n) → A r y) →
      (∀ x, (∃ y, A (rank x) y) → A (rank x) (leftmostBranch (A (rank x)))) ∧
      (∀ r y n, A r y → (∀ i < n, y i = leftmostBranch (A r) i) →
        leftmostBranch (A r) n ≤ y n) := by
  sorry

end OMA.S_mo_483088_c2
