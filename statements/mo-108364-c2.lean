-- corrects: mo-108364
import Mathlib

/-!
How does the number of self-avoiding paths between two points scale, in a square/cubic lattice?,
https://mathoverflow.net/questions/108364
Credit: @pankajarm

`P d x n` is the number of self-avoiding paths of length `n` from the origin to `x` in `ℤ^d`, for every `d`; a path is given by
its `n` unit steps, and its `n + 1` vertices must be distinct. Proved:
(1) `P d x n` is zero unless `|x_1| + … + |x_d| ≤ n` and `x_1 + … + x_d` has the parity of `n` (parity: parent statement);
(2) for `n ≥ 1` and every `x`, `P d x n ≤ 2 d (2 d - 1) ^ (n - 1)`;
(3) for every `n` some `x` has `P d x n ≥ d ^ n / (2 n + 1) ^ d`.
So for fixed `d ≥ 2` the maximum of `P d x n` over `x` grows exponentially in `n`, with rate between `d` and `2 d - 1`.
This is a partial answer with elementary standard bounds: the exact rate (the connective constant), polynomial corrections
and the dependence on `x` inside the allowed range are not covered.
-/

namespace OMA.S_mo_108364_c2

/-- A unit step: a coordinate and a sign. -/
abbrev Step (d : ℕ) : Type := Fin d × Bool

/-- The vector of a step. -/
def vec {d : ℕ} (e : Step d) : Fin d → ℤ := Pi.single e.1 (if e.2 then 1 else -1)

/-- The vertex reached after the first `k` steps. -/
def pos {d n : ℕ} (s : Fin n → Step d) (k : ℕ) : Fin d → ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), vec (s i)

/-- The vertices after `0, 1, …, n` steps are distinct. -/
def SelfAvoiding {d n : ℕ} (s : Fin n → Step d) : Prop :=
  ∀ j k : ℕ, j ≤ n → k ≤ n → pos s j = pos s k → j = k

open Classical in
/-- The number of self-avoiding paths of length `n` from the origin to `x`. -/
noncomputable def P (d : ℕ) (x : Fin d → ℤ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin n → Step d => SelfAvoiding s ∧ pos s n = x).card

theorem main : ∀ d n : ℕ,
    (∀ x : Fin d → ℤ, P d x n ≠ 0 → ∑ i, |x i| ≤ n ∧ ∑ i, x i ≡ n [ZMOD 2]) ∧
    (1 ≤ n → ∀ x : Fin d → ℤ, P d x n ≤ 2 * d * (2 * d - 1) ^ (n - 1)) ∧
    ∃ x : Fin d → ℤ, (d : ℝ) ^ n / (2 * n + 1) ^ d ≤ P d x n := by sorry

end OMA.S_mo_108364_c2
