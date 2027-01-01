-- corrects: mo-251568
import Mathlib

/-!
# Finite approximation of generalized sign rank

For each candidate dimension, enumerate bounded integer row vectors.
Each column can then be tested independently. The bound n + m + 1
allows simultaneous discretization of all directions in dimension two.
The output is exact through rank two. Its approximation factor is at most
max(1, cap/3), and also at most any uniform row or column support bound.
The search is exponential and makes no efficiency claim.
-/

namespace OMA.S_mo_251568_c2

open SignType

abbrev Pattern (n m : ℕ) := Fin n → Fin m → SignType

variable {n m : ℕ}

def realizes (s : Pattern n m) (X : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ i j, sign (X i j) = s i j

noncomputable def signRank (s : Pattern n m) : ℕ :=
  sInf {r | ∃ X, realizes s X ∧ X.rank = r}

abbrev Coord (b : ℕ) := Fin (2*b+1)

def decode {b : ℕ} (x : Coord b) : ℤ := (x.val : ℤ) - b

def intSign (x : ℤ) : SignType := if 0 < x then 1 else if x < 0 then -1 else 0

def fits (s : Pattern n m) (k : ℕ) : Bool :=
  decide (∃ u : Fin n → Fin k → Coord (n + m + 1),
    ∀ j : Fin m, ∃ v : Fin k → Coord (n + m + 1),
      ∀ i, intSign (∑ a, decode (u i a) * decode (v a)) = s i j)

def active (s : Pattern n m) : ℕ :=
  (Finset.univ.filter fun i => ∃ j, s i j ≠ 0).card

def cap (s : Pattern n m) : ℕ :=
  min (active s) (active (fun j i => s i j))

def approxRank (s : Pattern n m) : ℕ :=
  (insert (cap s) ((Finset.range (cap s)).filter (fun k => fits s k))).min'
    (Finset.insert_nonempty _ _)

theorem main : ∀ (n m : ℕ) (s : Pattern n m),
    signRank s ≤ approxRank s ∧
    (signRank s ≤ 2 → approxRank s = signRank s) ∧
    3 * approxRank s ≤ max 3 (cap s) * signRank s ∧
    (∀ d : ℕ, ((∀ j, (Finset.univ.filter fun i => s i j ≠ 0).card ≤ d) ∨
      (∀ i, (Finset.univ.filter fun j => s i j ≠ 0).card ≤ d)) →
      approxRank s ≤ d * signRank s) := by sorry

end OMA.S_mo_251568_c2
