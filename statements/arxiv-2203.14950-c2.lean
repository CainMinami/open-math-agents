-- corrects: arxiv-2203.14950
import Mathlib

/-!
On the Montgomery-Vaughan weighted generalization of Hilbert's inequality,
https://arxiv.org/abs/2203.14950 (Wijit Yangjit).

Question: what is the smallest `C` such that
`|∑_{r ≠ s} w_r conj(w_s) / (λ_r - λ_s)| ≤ C ∑_r |w_r|² / δ_r` for all distinct reals `λ_r` and complex `w_r`, where
`δ_r = min_{s ≠ r} |λ_r - λ_s|`? The conjectured value is `π`. "The problem of determining the optimal
constant remains open."

Partial answer: `main` proves that (1) no constant below `π` works, and (2) if all `λ_r` lie in one arithmetic
progression of difference `h > 0`, the left side is at most `π ∑_r |w_r|² / h`; for consecutive terms, where
`δ_r = h` for every `r`, this is the conjectured inequality. (3) Together: for equally spaced `λ_r` the least
constant is exactly `π`. Whether `π` works for arbitrary `λ_r` stays open. These are standard facts going back to
Hilbert and Schur.

Model: finite sums over `Fin n`; `δ` is any positive family with `δ_r ≤ |λ_r - λ_s|` for `s ≠ r`, which is equivalent
to using the minimum.

The parent stated only structural facts on an auxiliary family of inequalities.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2203_14950_c2

/-- The form `∑_{r ≠ s} w_r conj(w_s) / (λ_r - λ_s)`. -/
noncomputable def hilbertForm {n : ℕ} (lam : Fin n → ℝ) (w : Fin n → ℂ) : ℂ :=
  ∑ r, ∑ s, if r = s then 0 else w r * (starRingEnd ℂ) (w s) / ((lam r - lam s : ℝ) : ℂ)

/-- `C` is admissible in the Montgomery-Vaughan weighted Hilbert inequality. -/
def Admissible (C : ℝ) : Prop :=
  ∀ (n : ℕ) (lam δ : Fin n → ℝ), Function.Injective lam → (∀ r, 0 < δ r) →
    (∀ r s, r ≠ s → δ r ≤ |lam r - lam s|) → ∀ w : Fin n → ℂ,
      ‖hilbertForm lam w‖ ≤ C * ∑ r, ‖w r‖ ^ 2 / δ r

/-- `C` is admissible for all finite equally spaced sequences `a, a + h, a + 2h, ...`. -/
def AdmissibleEquallySpaced (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a h : ℝ), 0 < h → ∀ w : Fin n → ℂ,
    ‖hilbertForm (fun r => a + h * (r : ℕ)) w‖ ≤ C * ∑ r, ‖w r‖ ^ 2 / h

theorem main :
    (∀ C : ℝ, Admissible C → Real.pi ≤ C) ∧
    (∀ (n : ℕ) (a h : ℝ) (k : Fin n → ℤ), 0 < h → Function.Injective k → ∀ w : Fin n → ℂ,
      ‖hilbertForm (fun r => a + h * (k r : ℝ)) w‖ ≤ Real.pi * ∑ r, ‖w r‖ ^ 2 / h) ∧
    IsLeast {C : ℝ | AdmissibleEquallySpaced C} Real.pi := by sorry

end OMA.S_arxiv_2203_14950_c2
