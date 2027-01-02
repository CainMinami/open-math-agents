-- corrects: mo-361276-c2
import Mathlib

/-!
https://mathoverflow.net/questions/361276

On every ray `[c, ∞)` with `c > 1`, classify the bijective solutions for
every positive iteration count. The inverse is the limit of explicit
integral iterates. Exactly one ray endpoint for each iteration count can
admit a power law, as determined by the exponent equation below.
The inverse integral iteration on `[3, ∞)` comes from `mo-361276-c2`.
-/

namespace OMA.S_mo_361276_c3

open scoped Topology

def Solution (c : ℝ) (n : ℕ) (f g : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, c ≤ x → c ≤ f x ∧ g (f x) = x) ∧
  (∀ x : ℝ, c ≤ x → c ≤ g x ∧ f (g x) = x) ∧
  (∀ x : ℝ, c ≤ x → HasDerivWithinAt f (g^[n] x) (Set.Ici c) x)

noncomputable def step (c : ℝ) (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  c + ∫ t in c..x, (g^[n+1] (max c t))⁻¹

noncomputable def approx (c : ℝ) (n k : ℕ) : ℝ → ℝ :=
  (step c n)^[k+1] (fun _ => c)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃! c : ℝ, 1 < c ∧ c - 1 = (c⁻¹)^n) ∧
    (∀ (c : ℝ) (n : ℕ), 1 < c → 1 ≤ n →
      ∃ f g : ℝ → ℝ, Solution c n f g ∧
        (∀ x : ℝ, c ≤ x →
          Filter.Tendsto (fun k => approx c n k x) Filter.atTop (𝓝 (g x))) ∧
        (∀ F G : ℝ → ℝ, Solution c n F G →
          ∀ x : ℝ, c ≤ x → F x = f x ∧ G x = g x) ∧
        (∀ a b : ℝ, (∀ x : ℝ, c ≤ x → f x = a * x ^ b) ↔
          c - 1 = (c⁻¹)^n ∧ a = c / c ^ c ∧ b = c)) := by
  sorry

end OMA.S_mo_361276_c3
