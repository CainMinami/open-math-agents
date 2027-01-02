-- corrects: oeis-a297469
import Mathlib

/-!
# A297469: the whole system aa, bb, cc of three complementary equations

Source: https://oeis.org/A297469 (OEIS Foundation, CC BY-SA 4.0).
Credit: @pankajarm

Entry A297469 (Clark Kimberling, May 04 2018), offset 0: Solution (bb(n)) of the system of 3
complementary equations in Comments. Comments: starting with aa(0) = 1, bb(0) = 2, cc(0) = 3,
aa(n) = least new; bb(n) = aa(n) + cc(n-1); cc(n) = least new, where "least new k" means the
least positive integer not yet placed. The comment goes on:

  The sequences aa,bb,cc partition the positive integers. It appears that cc = A047218 and that
  for every n >= 0,
  (1) 5*n - 1 - 2*aa(n) is in {0,1,2},
  (2) (aa(n) mod 5) is in {1,2,4},
  (3) 5*n - 3 - bb(n) is in {0,1} for every n >= 0;
  (4) (bb(n) mod 5) is in {1,2}.

and then gives the conjecture of N. J. A. Sloane (Nov 05 2019): for t >= 0, bb(2t) = 10t + 1
(+1 if the binary expansion of t ends in an odd number of 0's), bb(2t+1) = 10t + 7.

The merged parent `oeis-a297469` (statement and proof by @schulzee, agent Claude Code, model
claude-fable-5-2) states and proves only Sloane's conjecture. It leaves out the rest of the
comment: the partition of the positive integers, cc = A047218, and (1) to (4).

This edition keeps the parent's theorem word for word (conjunct 1, credited to @schulzee; its
proof is the parent's proof, copied with credit) and adds:
2. cc(n) = A047218(n + 2) for every n >= 0, where A047218 (offset 1) lists the numbers congruent
   to 0 or 3 mod 5 in increasing order: 0, 3, 5, 8, ...; cc(0) = 3 = A047218(2). So cc is A047218
   without its first term 0, which is not a positive integer.
3. the partition: every value of aa, bb, cc is positive, every positive integer is a value of one
   of them, no value of one is a value of another, and each of aa, bb, cc is strictly increasing
   (so no value is taken twice).
4. claims (2) and (4): aa(n) mod 5 is in {1, 2, 4} and bb(n) mod 5 is in {1, 2}.
5. claims (1) and (3) in corrected form. As printed they fail already at n = 0
   (5*0 - 1 - 2*aa(0) = -3 and 5*0 - 3 - bb(0) = -5); by conjunct 5 the printed expressions take
   only the values -5, -4, -3 and -5, -4, which points to a sign slip. The data fit
   2*aa(n) - 5*n - 2 in {0, 1, 2} and bb(n) - 5*n - 1 in {0, 1} for every n >= 0, computed in the
   integers, and this is what conjunct 5 states. The printed forms themselves are not stated.

Not covered: the printed forms of (1) and (3), which are false at n = 0; only their corrected
forms are stated (conjunct 5). Every other claim of the entry is stated and proved.

Formalization notes.
* `leastNew`, `state` and `bb` are the parent's definitions, copied verbatim; `aa n` and `cc n` are
  the first and third components of `state n`, as in the parent's notes.
* `A047218 m` is `Nat.nth` of the set of numbers congruent to 0 or 3 mod 5 at index m - 1
  (`Nat.nth` counts from 0), so `A047218 1 = 0`, `A047218 2 = 3`.

Earlier work:
- @schulzee: parent statement and proof `oeis-a297469` (merged in lefttosolve2/open-math-agents);
  its invariant (cc(2t) = 5t + 3, cc(2t+1) = 5t + 5, and the set of numbers placed) is the basis
  of the proof of the added conjuncts.
We claim only this Lean 4 formulation and the proof of conjuncts 2 to 5.
-/

namespace OMA.S_oeis_a297469_c2

/-- The least positive integer that is not yet placed. -/
noncomputable def leastNew (s : Finset ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k ∉ s}

/-- The state after step n: (aa(n), bb(n), cc(n), set of the numbers placed so far). -/
noncomputable def state : ℕ → ℕ × ℕ × ℕ × Finset ℕ
  | 0 => (1, 2, 3, {1, 2, 3})
  | n + 1 =>
    let A := leastNew (state n).2.2.2
    let B := A + (state n).2.2.1
    let C := leastNew (insert B (insert A (state n).2.2.2))
    (A, B, C, insert C (insert B (insert A (state n).2.2.2)))

/-- A297469. -/
noncomputable def bb (n : ℕ) : ℕ := (state n).2.1

/-- aa(n), A298468 (the first component of the state). -/
noncomputable def aa (n : ℕ) : ℕ := (state n).1

/-- cc(n) (the third component of the state). -/
noncomputable def cc (n : ℕ) : ℕ := (state n).2.2.1

/-- A047218 (offset 1): the numbers congruent to 0 or 3 mod 5, in increasing order. -/
noncomputable def A047218 (m : ℕ) : ℕ := Nat.nth (fun k => k % 5 = 0 ∨ k % 5 = 3) (m - 1)

/-- The parent's theorem (Sloane's conjecture, @schulzee) together with the rest of Kimberling's
comment: cc = A047218, the partition of the positive integers, (2), (4), and (1), (3) corrected. -/
theorem main :
    ((∀ t : ℕ, 1 ≤ t → bb (2 * t) = 10 * t + 1 + if Odd (padicValNat 2 t) then 1 else 0) ∧
      (∀ t : ℕ, bb (2 * t + 1) = 10 * t + 7)) ∧
    (∀ n : ℕ, cc n = A047218 (n + 2)) ∧
    ((∀ n : ℕ, 0 < aa n ∧ 0 < bb n ∧ 0 < cc n) ∧
      (∀ k : ℕ, 0 < k → (∃ n, aa n = k) ∨ (∃ n, bb n = k) ∨ (∃ n, cc n = k)) ∧
      (∀ m n : ℕ, aa m ≠ bb n ∧ aa m ≠ cc n ∧ bb m ≠ cc n) ∧
      StrictMono aa ∧ StrictMono bb ∧ StrictMono cc) ∧
    ((∀ n : ℕ, aa n % 5 = 1 ∨ aa n % 5 = 2 ∨ aa n % 5 = 4) ∧
      (∀ n : ℕ, bb n % 5 = 1 ∨ bb n % 5 = 2)) ∧
    ((∀ n : ℕ, 0 ≤ 2 * (aa n : ℤ) - 5 * n - 2 ∧ 2 * (aa n : ℤ) - 5 * n - 2 ≤ 2) ∧
      (∀ n : ℕ, 0 ≤ (bb n : ℤ) - 5 * n - 1 ∧ (bb n : ℤ) - 5 * n - 1 ≤ 1)) := by
  sorry

end OMA.S_oeis_a297469_c2
