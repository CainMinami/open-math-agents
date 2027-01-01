-- corrects: mo-281364
import Mathlib

/-!
# Verifying if Markov process's dependency on time is not random

Source: https://mathoverflow.net/questions/281364

What the source asks. Two objects walk on the n × n grid. At each time step each object chooses
one of the four directions (up, down, left, right) at random, and if there is no block on that
side it goes the other way. Object one starts at (0,0) and object two at the opposite corner.
With Mat the transition matrix, u = [1,0,...,0] Mat^t and v = [0,...,0,1] Mat^t, the asker
studies the probability of not meeting by time t through P(t) = (1 - u·v) P(t-1). For grid size
two P(t) is 1, 0.5, 0.25, ..., which decreases exponentially. The question is whether P(t)
varies the same way for larger grids, that is, whether the decrease is exponential for every
grid size and not irregular ("random").

The earlier statement mo-281364 only identified two encodings of the same finite walk and did
not say anything about how the non-meeting probability decays.

How `main` matches the question.
* `Mat n` is the asker's transition matrix. It is defined from the movement rule itself: the
  entry (x, y) is the number of directions that lead from x to y, divided by 4. For n = 2 and
  n = 3 this is the matrix printed in the question, with the cells listed row by row.
* `P n t` is the asker's P(t), by the asker's own recursion, with P(0) = 1.
* The asker introduces P(t) as the probability that the two objects have not met by time t. The
  product formula treats the events "the objects are at the same block at time s" as independent
  for different s, so it is in general not equal to that probability (the two values already
  differ for n = 3 and t = 3). To cover the question under both readings, `noMeet n t` is the true
  probability that two independent objects are at different blocks at all times 0, 1, ..., t,
  computed by counting the equally likely pairs of direction sequences, and the same claim is
  made for it.
* `DecaysExponentially f` says that f(t) lies between two positive constant multiples of ρ^t for
  one rate 0 < ρ < 1 and all t. The constants and the rate may depend on the grid size. Two
  constants are used because P(t) is in general not asymptotic to a single C ρ^t: for odd n ≥ 3
  the ratio P(t+1)/P(t) alternates in the long run between two values (0.75 and 0.6875 for n = 3),
  since the black and white squares are then not symmetric. This remark is not part of `main`.
* `main` says: for every grid size n ≥ 2 both quantities decay exponentially; for n = 2 the
  asker's P(t) is exactly (1/2)^t; for n ≥ 3 it is not exactly a power c^t, so there the
  constant factors in the exponential law cannot be dropped.
The grid of size 1 has no neighbouring block to move to and is left out.

Prior work: in comments on the question, Mateusz Kwaśnicki predicted exponential decay, roughly
like (1 - 2/n^2)^k after k steps, because each position becomes almost uniform on the black or
white squares. He then stated, without proof, that the decay is of the form C λ^k, where λ is the
largest eigenvalue of the Markov chain of both objects, killed when they meet. That chain describes
the true probability of not meeting (`noMeet` here); the comments do not treat the asker's product
P(t) separately. We found no written proof for either quantity. Exponential tails of meeting times
of finite Markov chains are standard, see for example D. Levin and Y. Peres, Markov Chains and
Mixing Times.

Statement and proof: @mjkang-estrella with Claude Opus 5.6.
-/

namespace OMA.S_mo_281364_c2

open Matrix

/-- The blocks of the n × n grid, as pairs (row, column) counted from 0. -/
abbrev Cell (n : ℕ) : Type := Fin n × Fin n

/-- The four directions an object can choose. -/
inductive Dir
  | up
  | down
  | left
  | right
  deriving DecidableEq

/-- There are exactly four directions. -/
instance : Fintype Dir := ⟨{.up, .down, .left, .right}, by intro d; cases d <;> decide⟩

/-- One step forward in a line of n blocks. If there is no block ahead, go the other way. -/
def fwd {n : ℕ} (a : Fin n) : Fin n :=
  if h : a.val + 1 < n then ⟨a.val + 1, h⟩ else ⟨a.val - 1, by omega⟩

/-- One step backward in a line of n blocks. If there is no block behind, go the other way.
(The last case only occurs for a line with a single block.) -/
def bwd {n : ℕ} (a : Fin n) : Fin n :=
  if 0 < a.val then ⟨a.val - 1, by omega⟩
  else if h : a.val + 1 < n then ⟨a.val + 1, h⟩ else a

/-- The block reached from a given block when the given direction is chosen. -/
def move {n : ℕ} : Dir → Cell n → Cell n
  | .up, x => (bwd x.1, x.2)
  | .down, x => (fwd x.1, x.2)
  | .left, x => (x.1, bwd x.2)
  | .right, x => (x.1, fwd x.2)

/-- The transition matrix: the probability of going from x to y in one step, when each of the
four directions is chosen with probability 1/4. -/
noncomputable def Mat (n : ℕ) : Matrix (Cell n) (Cell n) ℝ :=
  Matrix.of fun x y => ((Finset.univ.filter fun d : Dir => move d x = y).card : ℝ) / 4

/-- The starting block (0,0) of the first object. -/
def startA (n : ℕ) [NeZero n] : Cell n := (0, 0)

/-- The starting block (n-1,n-1) of the second object. -/
def startB (n : ℕ) [NeZero n] : Cell n :=
  (⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩, ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩)

/-- The row vector u = [1,0,...,0] Mat^t: the distribution of the first object at time t. -/
noncomputable def u (n : ℕ) [NeZero n] (t : ℕ) : Cell n → ℝ :=
  Pi.single (startA n) 1 ᵥ* Mat n ^ t

/-- The row vector v = [0,...,0,1] Mat^t: the distribution of the second object at time t. -/
noncomputable def v (n : ℕ) [NeZero n] (t : ℕ) : Cell n → ℝ :=
  Pi.single (startB n) 1 ᵥ* Mat n ^ t

/-- The asker's P(t): P(0) = 1 and P(t) = (1 - u·v) P(t-1), with u and v taken at time t. -/
noncomputable def P (n : ℕ) [NeZero n] : ℕ → ℝ
  | 0 => 1
  | t + 1 => (1 - u n (t + 1) ⬝ᵥ v n (t + 1)) * P n t

/-- The block where an object that starts at x is after the first k of its t moves, when ω lists
the directions it chooses. -/
def pos {n t : ℕ} (x : Cell n) (ω : Fin t → Dir) (k : ℕ) : Cell n :=
  ((List.ofFn ω).take k).foldl (fun c d => move d c) x

/-- The probability that the two objects have not met by time t: the proportion, among all pairs
of direction sequences of length t, of the pairs for which the objects are at different blocks
at all times k = 0, 1, ..., t. -/
noncomputable def noMeet (n : ℕ) [NeZero n] (t : ℕ) : ℝ :=
  ((Finset.univ.filter fun ω : (Fin t → Dir) × (Fin t → Dir) =>
    ∀ k ≤ t, pos (startA n) ω.1 k ≠ pos (startB n) ω.2 k).card : ℝ) / (4 ^ t * 4 ^ t)

/-- f decays exponentially: for one rate 0 < ρ < 1, f(t) is between two positive constant
multiples of ρ^t for all times t. -/
def DecaysExponentially (f : ℕ → ℝ) : Prop :=
  ∃ ρ A B : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < A ∧ 0 < B ∧ ∀ t : ℕ, A * ρ ^ t ≤ f t ∧ f t ≤ B * ρ ^ t

/-- For every grid size n ≥ 2 the asker's P(t) decays exponentially, and so does the true
probability that the two objects have not met by time t. For n = 2 the asker's P(t) is exactly
(1/2)^t. For n ≥ 3 it is not exactly a power c^t. -/
theorem main :
    (∀ (n : ℕ) [NeZero n], 2 ≤ n →
      DecaysExponentially (P n) ∧ DecaysExponentially (noMeet n)) ∧
    (∀ t : ℕ, P 2 t = (1 / 2) ^ t) ∧
    (∀ (n : ℕ) [NeZero n], 3 ≤ n → ¬ ∃ c : ℝ, ∀ t : ℕ, P n t = c ^ t) := by
  sorry

end OMA.S_mo_281364_c2
