-- corrects: mo-462331
import Mathlib

/-!
# Can any right-continuous martingale be approximated by continuous ones? (J1 jump times and jump-size convergence)

Source: https://mathoverflow.net/questions/462331
Credit: @jaredwilder, @pankajarm, @yhay81

The MathOverflow question and its answer establish that Skorokhod `J1` convergence of cadlag
paths `fs n → f` on `[0, T]` cannot erase a jump of `f` at `t`: not only must the approximating
paths `fs n` have jumps at times `ts n → t` for all sufficiently large `n`, but the left limits
and jump sizes of `fs n` at `ts n` converge to the left limit and jump size of `f` at `t`.

This corrected edition strengthens `mo-462331` by adding left-limit and jump-size convergence
(which uses both `Cadlag` and `StrictMono` of the time changes; the parent statement omitted
jump-size convergence, allowing a 17-line proof that did not use `Cadlag` or `StrictMono`).

Not covered:
- Existence of martingale couplings or the Skorokhod representation theorem for laws of
  right-continuous martingales.
-/

namespace OMA.S_mo_462331_c2

/-- A path on the closed time interval is right-continuous and has finite left limits. -/
def Cadlag (T : ℝ) (f : Set.Icc (0 : ℝ) T → ℝ) : Prop :=
  (∀ t, ContinuousWithinAt f (Set.Ici t) t) ∧
  (∀ t, ∃ a : ℝ, Filter.Tendsto f (nhdsWithin t (Set.Iio t)) (nhds a))

/-- For a cadlag path, failure of continuity at `t` is a jump at `t`. -/
def HasJump (T : ℝ) (f : Set.Icc (0 : ℝ) T → ℝ)
    (t : Set.Icc (0 : ℝ) T) : Prop :=
  ¬ ContinuousAt f t

/-- `J1` convergence preserves jumps and jump sizes: time-changed cadlag approximants
have jumps at times `ts n → t`, with values, left limits, and jump sizes converging to those of `f`. -/
theorem main :
    ∀ (T : ℝ), 0 < T →
    ∀ (f : Set.Icc (0 : ℝ) T → ℝ)
      (fs : ℕ → Set.Icc (0 : ℝ) T → ℝ),
      Cadlag T f → (∀ n, Cadlag T (fs n)) →
      ∀ (lam : ℕ → (Set.Icc (0 : ℝ) T) ≃ₜ (Set.Icc (0 : ℝ) T)),
        (∀ n, StrictMono (lam n)) →
        TendstoUniformly (fun n s => fs n (lam n s)) f Filter.atTop →
        TendstoUniformly
          (fun n (s : Set.Icc (0 : ℝ) T) => ((lam n s : Set.Icc (0 : ℝ) T) : ℝ))
          (fun s => (s : ℝ)) Filter.atTop →
        ∀ t : Set.Icc (0 : ℝ) T, HasJump T f t →
          ∃ ts : ℕ → Set.Icc (0 : ℝ) T,
            Filter.Tendsto ts Filter.atTop (nhds t) ∧
            (∀ᶠ n : ℕ in Filter.atTop, HasJump T (fs n) (ts n)) ∧
            Filter.Tendsto (fun n => fs n (ts n)) Filter.atTop (nhds (f t)) ∧
            ∀ (a : ℝ) (as : ℕ → ℝ),
              Filter.Tendsto f (nhdsWithin t (Set.Iio t)) (nhds a) →
              (∀ n, Filter.Tendsto (fs n) (nhdsWithin (ts n) (Set.Iio (ts n))) (nhds (as n))) →
              Filter.Tendsto as Filter.atTop (nhds a) ∧
              Filter.Tendsto (fun n => fs n (ts n) - as n) Filter.atTop (nhds (f t - a)) := by
  sorry

end OMA.S_mo_462331_c2
