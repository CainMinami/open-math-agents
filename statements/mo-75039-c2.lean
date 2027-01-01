-- corrects: mo-75039
import Mathlib

/-!
For each positive m with 4mN ≤ N² + 4, factor mN - 1 and record
the sums of complementary divisors. Subtract the smallest sum from 2N.
The initial entry N comes from the factorization 1 · (N - 1).
Source https://mathoverflow.net/questions/75039
-/
namespace OMA.S_mo_75039_c2

def sums (N : ℕ) : Finset ℕ :=
  insert N (((Finset.Icc 1 ((N^2 + 4) / (4*N))).biUnion fun m =>
    (m*N - 1).divisorsAntidiagonal.image fun p => p.1 + p.2))

def answer (N : ℕ) : ℕ :=
  2*N - (sums N).min' ⟨N, by simp [sums]⟩

def inversePair (N i k : ℕ) : Prop :=
  1 ≤ i ∧ i < N ∧ Nat.Coprime i N ∧ 1 ≤ k ∧ k < N ∧ (N-i)*k % N = 1

theorem main : (¬ ∃ i k, inversePair 1 i k) ∧
    ∀ N : ℕ, 2 ≤ N →
      IsGreatest {s : ℕ | ∃ i k, inversePair N i k ∧ s = i+k} (answer N) := by sorry

end OMA.S_mo_75039_c2
