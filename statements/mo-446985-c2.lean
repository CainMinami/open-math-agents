-- corrects: mo-446985
import Mathlib

/-!
Making perpetual motion machine from candy-sharing cats, https://mathoverflow.net/questions/446985
Credit: @pankajarm
Positions are `0, ..., M-1` clockwise and the cat at position `i` has number `ord i + 1`. A run of length `T` has
states `s 0, ..., s T`, and `i t` is the position of the cat that shares at time `t`, as in the question's rules.
This is a partial answer; whether the size of a perpetual machine (PMM) is bounded is not settled. Proved for `M ≥ 2`
cats and `N` candies:
(1) if some cat never shares during a run, the run has length at most `M² N`;
(2) in every PMM no cat ever holds more candies than its number, every cat shares again within `M² N` sharings, and
`N ≤ M (M + 1) / 2`. So for each `M` only finitely many machines have to be searched;
(3) a machine with more than `M (M + 1) / 2` candies stops after at most `M² N` sharings (a comment by Per Alexandersson
asked about many candies);
(4) the question's 4-PMM, with cats 3, 1, 2, 4 and candies 1, 0, 0, 4, is a PMM in this model.
The proof of (1) uses a weight that grows at each sharing: the clockwise distance from the cat that does not share.
-/

namespace OMA.S_mo_446985_c2

/-- Number of clockwise steps from position `i` to position `j`. -/
def steps {M : ℕ} (i j : Fin M) : ℕ := if (i : ℕ) ≤ j then j - i else j + M - i

/-- The cat at `i`, with number `n`, gives one candy to each of the next `min n (M - 1)` cats clockwise. -/
def share {M : ℕ} (ord : Equiv.Perm (Fin M)) (c : Fin M → ℕ) (i : Fin M) : Fin M → ℕ := fun j =>
  if j = i then c i - min ((ord i : ℕ) + 1) (M - 1)
  else if steps i j ≤ (ord i : ℕ) + 1 then c j + 1 else c j

/-- Cat `i` holds exactly its number of candies and has the smallest number among such cats. -/
def IsSharer {M : ℕ} (ord : Equiv.Perm (Fin M)) (c : Fin M → ℕ) (i : Fin M) : Prop :=
  c i = (ord i : ℕ) + 1 ∧ ∀ j, c j = (ord j : ℕ) + 1 → ord i ≤ ord j

def IsRun {M : ℕ} (ord : Equiv.Perm (Fin M)) (s : ℕ → Fin M → ℕ) (i : ℕ → Fin M) (T : ℕ) : Prop :=
  ∀ t < T, IsSharer ord (s t) (i t) ∧ s (t + 1) = share ord (s t) (i t)

/-- A perpetual machine: the run has every length. -/
def IsPMM {M : ℕ} (ord : Equiv.Perm (Fin M)) (s : ℕ → Fin M → ℕ) (i : ℕ → Fin M) : Prop := ∀ T, IsRun ord s i T

theorem main :
    (∀ M : ℕ, 2 ≤ M → ∀ (ord : Equiv.Perm (Fin M)) (s : ℕ → Fin M → ℕ) (i : ℕ → Fin M),
      (∀ (T : ℕ) (k : Fin M), IsRun ord s i T → (∀ t < T, i t ≠ k) → T ≤ M ^ 2 * ∑ j, s 0 j) ∧
      (IsPMM ord s i → (∀ t k, s t k ≤ (ord k : ℕ) + 1) ∧
        (∀ t k, ∃ u, t ≤ u ∧ u ≤ t + M ^ 2 * ∑ j, s 0 j ∧ i u = k) ∧ ∑ j, s 0 j ≤ M * (M + 1) / 2) ∧
      (∀ T : ℕ, IsRun ord s i T → M * (M + 1) / 2 < ∑ j, s 0 j → T ≤ M ^ 2 * ∑ j, s 0 j)) ∧
    (∃ (ord : Equiv.Perm (Fin 4)) (s : ℕ → Fin 4 → ℕ) (i : ℕ → Fin 4),
      (fun j => (ord j : ℕ) + 1) = ![3, 1, 2, 4] ∧ s 0 = ![1, 0, 0, 4] ∧ IsPMM ord s i) := by sorry

end OMA.S_mo_446985_c2
