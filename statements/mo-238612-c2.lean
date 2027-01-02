-- corrects: mo-238612
import Mathlib

/-!
Daniel, MathOverflow 238612, https://mathoverflow.net/questions/238612

Use multisets of events of length at most B(n), with B(0)=1 and
B(n+1)=2 B(n)^2. At each point count the missed occurrences.
For threshold t the point contributes one unit for each level
0 ≤ j < t at which it misses at most j occurrences. Thus the test
uses only cardinalities and the parameters. At t=1 it is exactly
the intersection bound (including the empty intersection).
-/

namespace OMA.S_mo_238612_c2

def bound : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * bound n ^ 2

def misses {n k : ℕ} (A : Fin k → Finset (Fin n)) (w : Fin k → ℕ) (x : Fin n) : ℕ :=
  ∑ i, if x ∈ A i then 0 else w i

theorem main :
    ∀ (n k : ℕ) (A : Fin k → Finset (Fin n)) (ρ : ℝ) (ε : Fin k → ℝ),
    0 ≤ ρ → (∀ i, 0 ≤ ε i ∧ ε i ≤ 1) →
    ((∃ p : Fin n → ℝ, (∀ x, 0 ≤ p x ∧ p x ≤ ρ) ∧ ∑ x, p x = 1 ∧
        ∀ i, 1 - ε i ≤ ∑ x ∈ A i, p x) ↔
      ∀ (w : Fin k → ℕ) (t : ℕ), (∑ i, w i) ≤ bound n → t ≤ bound n →
        (t : ℝ) ≤ (∑ i, (w i : ℝ) * ε i) +
          ρ * ∑ x, ((t - misses A w x : ℕ) : ℝ)) := by sorry

end OMA.S_mo_238612_c2
