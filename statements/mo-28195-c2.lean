-- corrects: mo-28195
import Mathlib

/-!
MathOverflow 28195.  The reciprocal of the maximum size is the minimum
probability that two independent draws coincide or violate the distance bound.
For fixed L,p the two estimates give the sharp exponent min L p in M.
-/
namespace OMA.S_mo_28195_c2

abbrev Word (M : ℕ) := List (Fin M)

variable {M : ℕ}

/-- Replace an optional letter by an optional letter at a cut.
Taking both absent allows padding a shorter edit script. -/
inductive Within : ℕ → Word M → Word M → Prop
  | zero (x) : Within 0 x x
  | step {n x} (u v : Word M) (a b : Option (Fin M))
      (h : Within n x (u ++ a.toList ++ v)) :
      Within (n+1) x (u ++ b.toList ++ v)

def Good (p : ℕ) (s : Finset (Word M)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Within p x y

noncomputable def penalty (p : ℕ) (x y : Word M) : ℝ := by
  classical
  exact if x ≠ y ∧ Within p x y ∧ Within p y x then 0 else 1

noncomputable def energy (p : ℕ) (s : Finset (Word M)) (w : Word M → ℝ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, w x * w y * penalty p x y

def words (M L : ℕ) : Finset (Word M) :=
  Finset.univ.image (List.ofFn : (Fin L → Fin M) → Word M)

def values (M L p : ℕ) : Set ℝ :=
  {r | ∃ w : Word M → ℝ, (∀ x ∈ words M L, 0 ≤ w x) ∧
    (∑ x ∈ words M L, w x) = 1 ∧ energy p (words M L) w = r}

theorem main : ∀ M L p : ℕ, 0 < M →
    ∃ n : ℕ, IsGreatest {k | ∃ s ⊆ words M L, Good p s ∧ s.card = k} n ∧
      IsLeast (values M L p) (1 / (n : ℝ)) ∧
      M ^ min L p ≤ n ∧ n ≤ min (M ^ L) ((2 * (M + 1) * (L + p + 1)) ^ p) := by sorry

end OMA.S_mo_28195_c2
