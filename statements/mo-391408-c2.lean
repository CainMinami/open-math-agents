-- corrects: mo-391408
import Mathlib

/-!
Estimates for ∑ μ(n)μ(m) over n ≠ m ≤ N in a progression a mod q, https://mathoverflow.net/questions/391408
Credit: @pankajarm

Partial answer; S is the set of n in [1, N] with n ≡ a mod q and the sum runs over ordered pairs n ≠ m of S. `main` proves:
(1) if d² divides both q and a for some d ≥ 2, every term vanishes and the sum is 0; (2) the sum is twice the sum over pairs
n < m; (3) for every q ≥ 1, N and a it lies between -(⌊N/q⌋ + 1) and (⌊N/q⌋ + 1)², since S has at most ⌊N/q⌋ + 1 elements.
The real estimates (Siegel–Walfisz for ∑ μ(n) when q ≤ (log N)^A, and the count of squarefree n in the progression,
the two terms in Will Sawin's comment) are not covered.
-/

namespace OMA.S_mo_391408_c2

open scoped ArithmeticFunction.Moebius

/-- The integers `1 ≤ n ≤ N` with `n ≡ a (mod q)`. -/
def progression (N q a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n % q = a % q)

/-- `∑_{n, m ∈ S, n ≠ m} μ(n) μ(m)`. -/
def offDiagonal (S : Finset ℕ) : ℤ :=
  ∑ n ∈ S, ∑ m ∈ S.erase n, μ n * μ m

theorem main : ∀ N q a : ℕ, 0 < q →
    (∀ d : ℕ, 2 ≤ d → d ^ 2 ∣ q → d ^ 2 ∣ a → offDiagonal (progression N q a) = 0) ∧
    offDiagonal (progression N q a) =
      2 * ∑ n ∈ progression N q a, ∑ m ∈ (progression N q a).filter (n < ·), μ n * μ m ∧
    -((N / q + 1 : ℕ) : ℤ) ≤ offDiagonal (progression N q a) ∧
    offDiagonal (progression N q a) ≤ ((N / q + 1 : ℕ) : ℤ) ^ 2 := by sorry

end OMA.S_mo_391408_c2
