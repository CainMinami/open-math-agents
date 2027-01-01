-- corrects: oeis-a004001-c2
import Mathlib

/-!
Hofstadter–Conway sequence, https://oeis.org/A004001.
This adds the claim that the final k entries through index 2^k all equal 2^(k-1).
The recursive definition and the equality criterion are from oeis-a004001-c2.
Index zero is unused. The bounds on positive entries justify both recursive lookups.
-/
namespace OMA.S_oeis_a004001_c3

def entry (n : ℕ) : {v : ℕ // v ≤ n ∧ (0 < n → 0 < v)} :=
  match n with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨1, by omega⟩
  | m + 3 =>
    let b := entry (m + 2)
    have hb := b.property
    let x := entry b.val
    let y := entry (m + 3 - b.val)
    ⟨x.val + y.val, by
      have hx := x.property
      have hy := y.property
      omega⟩
termination_by n
decreasing_by
  · omega
  · change b.val < m + 3
    omega
  · change m + 3 - b.val < m + 3
    omega
  all_goals omega

def a (n : ℕ) : ℕ := (entry n).val

def IsPowTwo (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k

theorem main :
    (∀ n ≥ 1, a n * 2 = n ↔ IsPowTwo n) ∧
    (∀ k ≥ 1, ∀ n, 2 ^ k - (k - 1) ≤ n → n ≤ 2 ^ k →
      a n = 2 ^ (k - 1)) := by sorry

end OMA.S_oeis_a004001_c3
