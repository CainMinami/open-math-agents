-- corrects: mo-146864
import Mathlib

/-!
"Contraction mapping principle", https://mathoverflow.net/questions/146864
Credit: @pankajarm
The question asks for applications of a fixed point fact for a complete Hausdorff space whose topology is given by a
family of semi-metrics. `main` proves (1) the fact itself, for a nonempty space, with completeness and continuity only
assumed for sequences, and (2) one application: for continuous `g` and `K`, with `K t s u` Lipschitz in `u` uniformly
for `t, s` in each bounded interval `[0, T]` (the constant may grow with `T`), the nonlinear Volterra equation
`x t = g t + ∫ s in 0..t, K t s (x s)` has a continuous solution on `[0, ∞)`, and it is unique on `[0, ∞)`.
The proof of (2) applies (1) to the continuous functions on `[0, ∞)` with the weighted sup distances on `[0, n]`.
Semi-metrics are read as pseudometrics. This is a partial answer: the question is open-ended, and only this one
application is given; the theorem on Volterra equations is classical. In it one can take `γ = α` in the hypothesis of
the fact, so it does not show a case where `γ ≠ α` is needed.
-/

namespace OMA.S_mo_146864_c2

/-- `d` is a pseudometric on `X` (a semi-metric in the words of the question). -/
def IsSemimetric {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)

/-- The sequence `u` converges to `x` for every member of the family. -/
def Converges {X A : Type} (d : A → X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  ∀ α, Filter.Tendsto (fun n => d α (u n) x) Filter.atTop (nhds 0)

/-- The sequence `u` is Cauchy for every member of the family. -/
def IsCauchy {X A : Type} (d : A → X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ α, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, d α (u m) (u n) < ε

/-- `x` is a continuous solution on `[0, ∞)` of the Volterra equation with data `g`, `K`. -/
def IsVolterraSolution (g : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ ∀ t, 0 ≤ t → x t = g t + ∫ s in (0 : ℝ)..t, K t s (x s)

theorem main :
    (∀ (X A : Type) (d : A → X → X → ℝ) (f : X → X), Nonempty X →
      (∀ α, IsSemimetric (d α)) →
      (∀ x y, x ≠ y → ∃ α, d α x y ≠ 0) →
      (∀ u : ℕ → X, IsCauchy d u → ∃ x, Converges d u x) →
      (∀ (u : ℕ → X) (x : X), Converges d u x → Converges d (fun n => f (u n)) (f x)) →
      (∀ α, ∃ γ, ∃ c > 0, ∀ x y, d γ (f x) (f y) ≤ d γ x y - c * d α x y) →
      ∃! x, f x = x) ∧
    (∀ (g : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ), Continuous g →
      Continuous (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) →
      (∀ T : ℝ, ∃ L : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ u v : ℝ,
        |K t s u - K t s v| ≤ L * |u - v|) →
      ∃ x, IsVolterraSolution g K x ∧
        ∀ y, IsVolterraSolution g K y → Set.EqOn y x (Set.Ici 0)) := by sorry

end OMA.S_mo_146864_c2
