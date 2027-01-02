-- corrects: mo-296529
import Mathlib

/-!
Algebraicity of jump-number series in characteristic 2, https://mathoverflow.net/questions/296529
Credit: @pankajarm
Background result for the question's example, over L = 𝔽₂. For any set T of odd numbers, let D(T) be 0 together
with all 2^a t (t ∈ T) and J(T) = ∑_{n ∈ D(T)} x^n; then J(T) + J(T)² = ∑_{t ∈ T} x^t. For T = {1 + 4b : b a sum
of distinct powers of 4} (the Nicolas–Serre description quoted in the question) this gives (J + J²)³ (1 + x⁴) = x³,
the asker's claim. The recursion itself, the Nicolas–Serre result and a decision procedure are not covered.
-/

namespace OMA.S_mo_296529_c2

/-- Sums of distinct powers of `4`: all base-`4` digits are `0` or `1`. -/
def B : Set ℕ := {b | ∀ d ∈ Nat.digits 4 b, d ≤ 1}

/-- `0` together with all `2 ^ a * t`, `t ∈ T`. -/
def D (T : Set ℕ) : Set ℕ := {n | n = 0 ∨ ∃ a : ℕ, ∃ t ∈ T, n = 2 ^ a * t}

open Classical in
/-- The series `∑_{n ∈ A} x ^ n` over `𝔽₂`. -/
noncomputable def ser (A : Set ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if n ∈ A then 1 else 0

/-- The odd jump numbers of the example: `1 + 4 b` with `b ∈ B`. -/
def T₀ : Set ℕ := {n | ∃ b ∈ B, n = 1 + 4 * b}

theorem main :
    (∀ T : Set ℕ, (∀ t ∈ T, Odd t) → ser (D T) + ser (D T) ^ 2 = ser T) ∧
    (ser (D T₀) + ser (D T₀) ^ 2) ^ 3 * (1 + PowerSeries.X ^ 4) = PowerSeries.X ^ 3 := by sorry

end OMA.S_mo_296529_c2
