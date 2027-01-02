-- corrects: mo-447278
import Mathlib

/-!
MathOverflow 447278. A history records insertion of successive maxima.
At k descents, insertion at the end or in a descent preserves the count
(k+1 slots). The other n-k slots create a descent. Slots in each class
are numbered from left to right. Each completed history has a color
indexed by a block of size n.choose k in the common row period.
-/
namespace OMA.S_mo_447278_c2

def eulerian : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => 1 * eulerian n 0
  | n + 1, k + 1 => (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k

/-- [n,k] = lcm_(j=0..n) C(n,j) / C(n,k). -/
def bracket (n k : ℕ) : ℕ := ((Finset.range (n + 1)).lcm fun j => n.choose j) / n.choose k

/-- The triangle T(n,k) = [n,k] <n,k>. -/
def T (n k : ℕ) : ℕ := bracket n k * eulerian n k

def History : ℕ → ℕ → Type
  | 0, 0 => Unit
  | 0, _ + 1 => Empty
  | n + 1, 0 => History n 0
  | n + 1, k + 1 =>
      (History n (k + 1) × Fin (k + 2)) ⊕ (History n k × Fin (n - k))

theorem main : (∀ n : ℕ,
    bernoulli' n = ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (T n k : ℤ) : ℤ) : ℚ) /
      (((Finset.range (n + 1)).lcm fun k => k + 1 : ℕ) : ℚ)) ∧
    (∀ n k : ℕ, k ≤ n → T n k = Nat.card (Fin (bracket n k) × History n k)) := by
  sorry

end OMA.S_mo_447278_c2
