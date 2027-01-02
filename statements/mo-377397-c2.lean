-- corrects: mo-377397
import Mathlib

/-!
Explicit bound for sum of Kloosterman sums, https://mathoverflow.net/questions/377397
Credit: @pankajarm
Background result: an explicit partial-summation estimate for the question's "f(C/n) instead of the Bessel
function" form. For any weight f : ℕ → ℝ that is nonnegative and antitone, if the partial sums
U(x) = Σ_{1≤n≤x} S(a,b;n)/n satisfy |U(x)| ≤ M x^θ for integers x ≥ 1 (M ≥ 0, θ real), then for 1 ≤ N ≤ L,
|Σ_{n=N}^{L} S(a,b;n)/n · f(n)| ≤ M (L^θ f(L) + (N-1)^θ f(N) + Σ_{N≤n<L} n^θ (f(n) - f(n+1))).
Not covered: the infinite sum of the question (only finite L here), any bound on U(x) itself (the Sarnak-Tsimerman /
Linnik-Selberg problem), and the Bessel-specific constants (f(n) = I_1(4π√|ab|/n) is antitone for n ≥ 1, and f(0),
which plays no role in the sum, can be set to f(1); this is not proved here).
-/

namespace OMA.S_mo_377397_c2

/-- `e(x/c)` for `x ∈ ℤ/c`. -/
noncomputable def exponential (c : ℕ) (x : ZMod c) : ℂ :=
  Complex.exp (((2 * Real.pi * (x.val : ℝ) / (c : ℝ)) : ℂ) * Complex.I)

/-- The Kloosterman sum `S(a, b; c) = Σ_{u ∈ (ℤ/c)ˣ} e((a u + b u⁻¹)/c)`. -/
noncomputable def kloosterman (a b : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  ∑ u : (ZMod c)ˣ,
    exponential c ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * (u⁻¹ : (ZMod c)ˣ))

/-- `S(a, b; c) / c`, and `0` at `c = 0`. -/
noncomputable def normalizedSum (a b : ℤ) (c : ℕ) : ℂ :=
  if h : c = 0 then 0 else
    letI : NeZero c := ⟨h⟩
    kloosterman a b c / (c : ℂ)

/-- `U(x) = Σ_{1 ≤ c ≤ x} S(a, b; c) / c`. -/
noncomputable def partialSum (a b : ℤ) (x : ℕ) : ℂ :=
  ∑ c ∈ Finset.Icc 1 x, normalizedSum a b c

theorem main : ∀ (a b : ℤ) (f : ℕ → ℝ) (M θ : ℝ), Antitone f → (∀ n, 0 ≤ f n) → 0 ≤ M →
    (∀ x : ℕ, 1 ≤ x → ‖partialSum a b x‖ ≤ M * (x : ℝ) ^ θ) →
    ∀ N L : ℕ, 1 ≤ N → N ≤ L →
      ‖∑ n ∈ Finset.Icc N L, normalizedSum a b n * (f n : ℂ)‖ ≤
        M * ((L : ℝ) ^ θ * f L + ((N : ℝ) - 1) ^ θ * f N +
          ∑ n ∈ Finset.Ico N L, (n : ℝ) ^ θ * (f n - f (n + 1))) := by sorry

end OMA.S_mo_377397_c2
