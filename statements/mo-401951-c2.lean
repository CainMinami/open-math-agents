-- corrects: mo-401951
import Mathlib

/-!
MathOverflow 401951. We use the Lascoux–Schützenberger charge definition
of Kostka–Foulkes. The charge algorithm follows the parent edition.
The insertion tableau is encoded by Greene invariants on letter intervals
(Stanley, Enumerative Combinatorics II, Appendix A1.1). Prefix intervals
already recover the successive subtableau shapes, hence the entire tableau.
Knuth moves remain equivalences under restriction to any letter interval,
so the other intervals give the same equivalence relation.
-/
namespace OMA.S_mo_401951_c2
open Equiv
variable {n : ℕ}

abbrev Fiber (w : Fin n → Fin n) (b : Fin n) := {i // w i = b}

/-- Rows of the row-canonical filling, padded with zero lengths.
Labels and row indices start at zero. The permutation lists the canonical
labels left to right in each row, from bottom to top. -/
structure Shape (n : ℕ) where
  row : Fin n → Fin n
  sorted : Monotone row
  lengths : Antitone (fun b => Fintype.card (Fiber row b))
  word : Perm (Fin n)
  reading : ∀ a b, word.symm a < word.symm b ↔
    row b < row a ∨ (row a = row b ∧ a < b)

def col (s : Shape n) (i : Fin n) :=
  ((Finset.univ.filter fun j => j < s.word i ∧ s.row j = s.row (s.word i))).card

def across (s : Shape n) (i j : Fin n) :=
  s.row (s.word i) = s.row (s.word j) ∧ i < j

def down (s : Shape n) (i j : Fin n) :=
  s.row (s.word i) < s.row (s.word j) ∧ col s i = col s j

def standard (s : Shape n) (p : Perm (Fin n)) :=
  ∀ i j, across s i j ∨ down s i j → p i < p j

def semi (s : Shape n) (w : Fin n → Fin n) :=
  (∀ i j, across s i j → w i ≤ w j) ∧ (∀ i j, down s i j → w i < w j)

def content (m : Shape n) (w : Fin n → Fin n) :=
  ∀ b, Fintype.card (Fiber w b) = Fintype.card (Fiber m.row b)

/-- Right weak order by inclusion of inversions of the inverse. -/
def weak (p q : Perm (Fin n)) :=
  ∀ a b, a < b → q.symm a < q.symm b → p.symm a < p.symm b

/-- The k-th Greene invariant on [a,b] is at least d. -/
def greene (p : Perm (Fin n)) (a b : Fin n) (k d : ℕ) :=
  ∃ S : Finset (Fin n), S ⊆ Finset.Icc a b ∧ d ≤ S.card ∧
    ∃ color : Fin n → ℕ, (∀ i ∈ S, color i < k) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → color i = color j → p.symm i < p.symm j

def sameP (p q : Perm (Fin n)) :=
  ∀ a b k d, greene p a b k d ↔ greene q a b k d

def below (p q : Perm (Fin n)) :=
  ∃ x y, sameP p x ∧ sameP q y ∧ weak x y

def interval (s m : Shape n) (p : Perm (Fin n)) :=
  standard s p ∧ below (Equiv.refl _) p ∧ below p m.word

/-- One charge subword: scan left, taking the next consecutive label;
wrap to the right if necessary. A wrap before label j contributes the
number of positions from j through the last label in this pass. -/
def takePass (w : List ℕ) (height : ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, _, _ => ([],0)
  | fuel+1, cursor, letter =>
    let hits := (List.range w.length).filter (fun i => w[i]! == letter)
    let before := hits.filter (fun i => i < cursor)
    match hits.getLast? with
    | none => ([],0)
    | some last =>
      let pos := before.getLast?.getD last
      let tail := takePass w height fuel pos (letter+1)
      (pos::tail.1, tail.2 + if before.isEmpty then height+1-letter else 0)

def chargeAux : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | fuel+1, w =>
    let h := w.foldl max 0
    let pass := takePass w h h w.length 1
    let rest := ((List.range w.length).filter (fun i => !(pass.1.contains i))).map (fun i => w[i]!)
    pass.2 + chargeAux fuel rest

def charge (w : List ℕ) := chargeAux w.length w

noncomputable def weight (w : Fin n → Fin n) : Polynomial ℕ :=
  Polynomial.X ^ charge (List.ofFn fun i => (w i).val + 1)

open scoped Classical in
noncomputable def kostkaFoulkes (s m : Shape n) : Polynomial ℕ :=
  ∑ w : {w // content m w ∧ semi s w}, weight w.val

open scoped Classical in
theorem main : ∀ (n : ℕ) (s m : Shape n),
    kostkaFoulkes s m =
      ∑ p : {p // interval s m p}, weight (m.row ∘ p.val) := by sorry
end OMA.S_mo_401951_c2
