-- corrects: oeis-a185943
import Mathlib

/-!
https://oeis.org/A185943
We include the full column formula alongside Mathar's two conjectured
specializations. At distance t below diagonal k the ballot factor is
choose(2t+k-1,t) - choose(2t+k-1,t-1), equivalently
k/(t+k) times choose(2t+k-1,t) for k positive.
-/
namespace OMA.S_oeis_a185943_c2

open PowerSeries

noncomputable def catGF : PowerSeries ℚ := mk fun i => (catalan i : ℚ)

noncomputable def R (n k : ℕ) : ℚ :=
  coeff n (((1 : PowerSeries ℚ) - X)⁻¹ ^ 2 * (X * catGF) ^ k)

def A014140 (n : ℕ) : ℕ := ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), catalan k

def A014138 (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, catalan (k + 1)

def A014143 (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), A014138 (j + 1)

def ballot (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | t + 1 => (Nat.choose (2*t+k+1) (t+1) : ℚ) - Nat.choose (2*t+k+1) t

theorem main :
    (∀ n k : ℕ, R (n+k) k =
      ∑ t ∈ Finset.range (n+1), ((n-t+1 : ℕ) : ℚ) * ballot k t) ∧
    (∀ n : ℕ, 1 ≤ n → R n 1 = (A014140 (n - 1) : ℚ)) ∧
    (∀ n : ℕ, 2 ≤ n → R n 2 = (A014143 (n - 2) : ℚ)) := by sorry

end OMA.S_oeis_a185943_c2
