-- corrects: mo-81674
import Mathlib

namespace OMA.S_mo_81674_c2

abbrev Square (n : ℕ) := Fin n × Fin n
abbrev Board (n : ℕ) := Finset (Square n)
abbrev Point := ℚ × ℚ

/-- y = m x + b, or x = m y + b when swap is true. -/
abbrev Line (K : Type) := Bool × K × K

def realLine (l : Line ℚ) : Line ℝ := (l.1, l.2.1, l.2.2)

def squares (n : ℕ) := (List.finRange n).product (List.finRange n)

def corners {n : ℕ} (s : Square n) : List Point :=
  let x : ℚ := s.1.val
  let y : ℚ := s.2.val
  [(x,y), (x+1,y), (x,y+1), (x+1,y+1)]

def vertices (n : ℕ) := (squares n).flatMap corners

def u (d : Bool) (p : Point) := if d then p.2 else p.1
def v (d : Bool) (p : Point) := if d then p.1 else p.2

def level {K : Type} [Field K] (d : Bool) (m : K) (p : Point) : K :=
  (v d p : K) - m * (u d p : K)

/-- Exactly the squares whose interiors meet the line. An affine function
has both signs in the open square iff it has both signs among the vertices. -/
def hit (n : ℕ) {K : Type} [Field K] [LinearOrder K] (l : Line K) : Board n :=
  Finset.univ.filter fun s =>
    ((corners s).any fun p => decide (level l.1 l.2.1 p < l.2.2)) &&
    ((corners s).any fun p => decide (l.2.2 < level l.1 l.2.1 p))

def legal {n : ℕ} (r h : Board n) : Bool := decide (h ≠ ∅) && decide (h ⊆ r)

/-- Include boundary values, bounded gaps and both unbounded intervals. -/
def samples (raw : List ℚ) : List ℚ :=
  let xs := raw.dedup
  ((0 :: xs) ++ xs.map (· - 1) ++ xs.map (· + 1) ++
    (xs.product xs).map (fun (p : ℚ × ℚ) => (p.1 + p.2) / 2)).dedup

def slope (d : Bool) (p q : Point) :=
  (v d p - v d q) / (u d p - u d q)

def lines (n : ℕ) : List (Line ℚ) :=
  let pts := vertices n
  [false, true].flatMap fun d =>
    (samples ((pts.product pts).map fun z => slope d z.1 z.2)).flatMap fun m =>
      (samples (pts.map (level d m))).map fun b => (d,m,b)

structure Entry (n : ℕ) where
  line : Line ℚ
  mask : Board n
  valid : mask = hit n line

/-- Keep one actual line per distinct cut pattern. -/
def compress (n : ℕ) (ls : List (Line ℚ)) : List (Entry n) :=
  ls.foldr (fun l acc =>
    let h := hit n l
    if acc.any (fun k => h == k.mask) then acc else ⟨l,h,rfl⟩ :: acc) []

def menu (n : ℕ) := (compress n (lines n)).map Entry.line

abbrev Move (n : ℕ) := Square n × Line ℚ

def search {n : ℕ} (opts : List (Line ℚ)) : ℕ → Board n → Board n → Option (Move n)
  | 0, _, _ => none
  | k+1, r, h => ((squares n).product opts).find? fun z =>
      decide (z.1 ∈ r) && decide (z.1 ∈ h) &&
      legal (r.erase z.1) (hit n z.2) &&
      (search opts k (r.erase z.1) (hit n z.2)).isNone

def reply {n : ℕ} (r h : Board n) := search (menu n) r.card r h

def opening (n : ℕ) :=
  let opts := menu n
  let grid : Board n := Finset.univ
  opts.find? fun l =>
    legal grid (hit n l) && (search opts grid.card grid (hit n l)).isNone

def aliceWins (n : ℕ) := (opening n).isSome

/-- On the designated player's turns the algorithm must supply the move.
On the opponent's turns every legal real line must be covered. -/
inductive Forces {n : ℕ} : Bool → Board n → Board n → Prop
  | move {r h s l} :
      reply r h = some (s,l) → s ∈ r → s ∈ h →
      legal (r.erase s) (hit n (realLine l)) →
      Forces false (r.erase s) (hit n (realLine l)) → Forces true r h
  | allMoves {r h} :
      (∀ s ∈ r, s ∈ h → ∀ l : Line ℝ, legal (r.erase s) (hit n l) →
        Forces true (r.erase s) (hit n l)) → Forces false r h

theorem main : ∀ n : ℕ,
    if aliceWins n then
      ∃ l, opening n = some l ∧ legal Finset.univ (hit n (realLine l)) ∧
        Forces false Finset.univ (hit n (realLine l))
    else
      ∀ l : Line ℝ, legal Finset.univ (hit n l) → Forces true Finset.univ (hit n l) := by
  sorry

end OMA.S_mo_81674_c2
