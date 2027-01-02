-- corrects: mse-298217
import Mathlib

/-!
What turmite runs the longest before becoming predictable?
https://math.stackexchange.com/questions/298217
Credit: @Harry-Jing

What the source asks. Ed Pegg asks which 2-colour turmite runs longest, from the blank plane, before its behaviour
becomes predictable; he counts as predictable: traps, highways, spirals, wedges, and sequences (like the binary
counter). He recalls the one-state case, `Langton's Ant, the champion 2-color 1-state turmite, develops a highway
after 10,000 steps`, and asks whether a certain 2-state turmite (9.533 trillion steps) is the 2-state champion.

What this edition states: a PARTIAL ANSWER (kind B), the complete one-state case that the source singles out. Among
all 64 one-state 2-colour turmites, Langton's ant and its mirror image are the champions, with the exact step:
* their run is periodic from step N on exactly when N is at least 9977, and from there on it is a highway: every 104
  steps the ant has the same heading and has moved by two cells in each coordinate;
* each of the other 62 turmites is predictable much earlier: either its run is periodic from step 23 on (at the
  latest), or it is never periodic but is one of the sequences of the source, known in closed form from step 0: a
  double binary counter on two columns, or a zigzag that fills two columns, or one column, at a quadratic rate.

Whose result. The champion claim is the one recalled in the question; the highway of Langton's ant is a well-known
computer observation. The exact values and the classification of the other 62 rules were worked out for this edition.

What the earlier statement got wrong. It only checked three snapshots (steps 50, 100, 200) of one 2-state turmite, and
said nothing about long-run behaviour. Here everything is about the whole infinite run.

NOT covered: the 2-state question itself. Nothing is said here about 2-state turmites, nor about the 9.533 trillion
step record; whether that record is the true maximum is not claimed.

Conventions. The plane is blank (colour false), the turmite starts at (0,0) facing north, and the first step is step 0.
One step: read the colour of the current cell, write, turn, move one cell forward. A turn is a number of clockwise
quarter turns (0 none, 1 right, 2 back, 3 left; the source writes 1, 2, 4, 8). Periodic means that the sequence of
executed instructions (state, colour read) is periodic; this covers the traps and the highways, since a periodic
sequence of instructions moves the turmite by a fixed rigid motion per period.
-/

namespace OMA.S_mse_298217_c2

/-- A 2-colour turmite with set of states `σ`: to the current state and the colour read it assigns the colour to
write, the turn (number of clockwise quarter turns) and the next state. -/
abbrev Turmite (σ : Type) := σ → Bool → Bool × Fin 4 × σ

/-- A full configuration: place, heading (0 north, 1 east, 2 south, 3 west) and state of the turmite, and the colour
of every cell of the plane. -/
structure Config (σ : Type) where
  /-- the current cell -/
  pos : ℤ × ℤ
  /-- the heading -/
  dir : Fin 4
  /-- the internal state -/
  state : σ
  /-- the colouring of the plane, `true` is painted -/
  ink : ℤ × ℤ → Bool

/-- The unit vector of a heading. -/
def vec : Fin 4 → ℤ × ℤ := ![(0, 1), (1, 0), (0, -1), (-1, 0)]

/-- One step: read, write, turn, move one cell forward in the new heading. -/
def step {σ : Type} (r : Turmite σ) (C : Config σ) : Config σ :=
  let a := r C.state (C.ink C.pos)
  { pos := C.pos + vec (C.dir + a.2.1)
    dir := C.dir + a.2.1
    state := a.2.2
    ink := Function.update C.ink C.pos a.1 }

/-- The configuration after `n` steps, from the blank plane, at the origin, facing north, in state `s₀`. -/
def run {σ : Type} (r : Turmite σ) (s₀ : σ) (n : ℕ) : Config σ :=
  (step r)^[n] ⟨(0, 0), 0, s₀, fun _ => false⟩

/-- The instruction executed at step `n`: the state and the colour read. -/
def instruction {σ : Type} (r : Turmite σ) (s₀ : σ) (n : ℕ) : σ × Bool :=
  ((run r s₀ n).state, (run r s₀ n).ink (run r s₀ n).pos)

/-- From step `N` on, the executed instructions are periodic: the turmite is in a trap or on a highway. -/
def PeriodicFrom {σ : Type} (r : Turmite σ) (s₀ : σ) (N : ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → instruction r s₀ (n + p) = instruction r s₀ n

/-- The left-right mirror image of a turmite. -/
def mirror {σ : Type} (r : Turmite σ) : Turmite σ :=
  fun s c => ((r s c).1, -(r s c).2.1, (r s c).2.2)

/-- Langton's ant: on a blank cell paint it and turn right, on a painted cell erase it and turn left. -/
def langton : Turmite Unit := fun _ c => if c then (false, 3, ()) else (true, 1, ())

/-- The run is a double binary counter on the two columns `0` and `side`: for every `k`, after `4 (k + v₂(k!))` steps
the turmite is back at the origin facing north, and in both columns the rows `0, 1, 2, ...` and the rows
`-1, -2, -3, ...` both show the binary digits of `k`, lowest digit first. -/
def DoubleCounter (r : Turmite Unit) (side : ℤ) : Prop :=
  ∀ k : ℕ, run r () (4 * (k + padicValNat 2 k.factorial)) =
    ⟨(0, 0), 0, (), fun c => decide (c.1 = 0 ∨ c.1 = side) &&
      k.testBit (if 0 ≤ c.2 then c.2 else -1 - c.2).toNat⟩

/-- The run is a zigzag on the two columns `0` and `side`: for every `k`, after `2 k (k + 1)` steps the turmite is back
at the origin facing north, and exactly the rows `-k, ..., k - 1` of both columns are painted. -/
def TwoColumnZigzag (r : Turmite Unit) (side : ℤ) : Prop :=
  ∀ k : ℕ, run r () (2 * k * (k + 1)) =
    ⟨(0, 0), 0, (), fun c => decide ((c.1 = 0 ∨ c.1 = side) ∧ -(k : ℤ) ≤ c.2 ∧ c.2 < k)⟩

/-- The run is a zigzag on column `0`: for every `k`, after `2 k ^ 2` steps the turmite is back at the origin facing
north, and exactly the rows `-k, ..., k - 1` of this column are painted. -/
def OneColumnZigzag (r : Turmite Unit) : Prop :=
  ∀ k : ℕ, run r () (2 * k ^ 2) =
    ⟨(0, 0), 0, (), fun c => decide (c.1 = 0 ∧ -(k : ℤ) ≤ c.2 ∧ c.2 < k)⟩

/-- The one-state case: Langton's ant and its mirror image become periodic exactly at step 9977, with a highway of
period 104; every other one-state turmite is periodic from step 23 on, or is never periodic and has one of the three
closed forms above from step 0 on. -/
theorem main :
    ((∀ N : ℕ, PeriodicFrom langton () N ↔ 9977 ≤ N) ∧
      ∀ n : ℕ, 9977 ≤ n →
        (run langton () (n + 104)).pos = (run langton () n).pos + (-2, -2) ∧
        (run langton () (n + 104)).dir = (run langton () n).dir) ∧
    ((∀ N : ℕ, PeriodicFrom (mirror langton) () N ↔ 9977 ≤ N) ∧
      ∀ n : ℕ, 9977 ≤ n →
        (run (mirror langton) () (n + 104)).pos = (run (mirror langton) () n).pos + (2, -2) ∧
        (run (mirror langton) () (n + 104)).dir = (run (mirror langton) () n).dir) ∧
    ∀ r : Turmite Unit, r ≠ langton → r ≠ mirror langton →
      PeriodicFrom r () 23 ∨
      ((∀ N : ℕ, ¬ PeriodicFrom r () N) ∧
        (DoubleCounter r 1 ∨ DoubleCounter r (-1) ∨ TwoColumnZigzag r 1 ∨ TwoColumnZigzag r (-1) ∨
          OneColumnZigzag r)) := by sorry

end OMA.S_mse_298217_c2
