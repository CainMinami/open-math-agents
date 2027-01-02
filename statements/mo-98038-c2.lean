-- corrects: mo-98038
import Mathlib

/-!
MathOverflow 98038, Benjamin Steinberg. Sample a uniform subset S of the
full transformation monoid (independent fair coins). Allow any enlargement,
for instance adding the two-step transitions, or simply keeping S.
Each original sample has equal weight even when enlargements coincide.
Words are nonempty. We average the minimum length over synchronizing
samples only, since a failed sample has no finite reset length.
For N = n + 3 states the bounds give convergence to one for both statistics.
-/
namespace OMA.S_mo_98038_c2

abbrev X (n : ℕ) := Fin (n + 3)
abbrev T (n : ℕ) := X n → X n
abbrev Sample (n : ℕ) := Finset (T n)

variable {n : ℕ}

def twoStep (s : Sample n) : Sample n :=
  s ∪ (s ×ˢ s).image (fun p => p.2 ∘ p.1)

def run (w : List (T n)) : T n := w.foldl (fun f g => g ∘ f) id

def reset (s : Sample n) (w : List (T n)) : Prop :=
  0 < w.length ∧ (∀ g ∈ w, g ∈ s) ∧ ∀ x, run w x = run w 0

def sync (s : Sample n) : Prop := ∃ w, reset s w

noncomputable def shortest (s : Sample n) : ℕ :=
  sInf {k | ∃ w, reset s w ∧ w.length = k}

noncomputable def successes (A : Sample n → Sample n) : Finset (Sample n) :=
  open Classical in Finset.univ.filter fun s => sync (A s)

noncomputable def probability (A : Sample n → Sample n) : ℝ :=
  ((successes A).card : ℝ) / Fintype.card (Sample n)

noncomputable def meanLength (A : Sample n → Sample n) : ℝ :=
  (∑ s ∈ successes A, (shortest (A s) : ℝ)) / (successes A).card

theorem main : ∀ (n : ℕ), 5 ≤ n →
    (∀ s : Sample n, s ⊆ twoStep s) ∧
    ∀ A : Sample n → Sample n, (∀ s, s ⊆ A s) →
      1 - 1 / (2 : ℝ) ^ (n + 3) ≤ probability A ∧ probability A ≤ 1 ∧
      1 ≤ meanLength A ∧ meanLength A ≤ 1 + 4 / (2 : ℝ) ^ (n + 3) := by
  sorry

end OMA.S_mo_98038_c2
