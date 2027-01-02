-- corrects: oeis-a004001
import Mathlib

/-!
Hofstadter–Conway sequence, https://oeis.org/A004001.
Daniel Forgues' first conjecture (2019). Index zero is unused.
The bounds on each positive entry justify both recursive lookups.
-/
namespace OMA.S_oeis_a004001_c2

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

theorem main : ∀ n ≥ 1, a n * 2 = n ↔ IsPowTwo n := by sorry

end OMA.S_oeis_a004001_c2
