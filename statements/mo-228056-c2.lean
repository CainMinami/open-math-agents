-- corrects: mo-228056
import Mathlib

/-!
# Boolean quadratic feasibility with integer coefficients

Source https://mathoverflow.net/questions/228056 (monomial linearization by joro).

Use the dense normal form on the Boolean cube. Move constants to the right,
combine the two orders of each cross term, and put linear terms on the
diagonal since xᵢ² = xᵢ. There are d = n(n+1)/2 possible monomials.

We give complexity bounds by explicit reductions. After testing full column
rank, use 2d+1 parallel integer matrix rank queries and a Boolean formula
with 7n²+1 nodes. Each (m+1) by (d+1) query matrix only copies input
entries and bits. Thus the standard polynomial bit-time algorithm for
rational rank of integer matrices
(e.g. fraction-free elimination) suffices. No search for a basis is required
in the reduction. The unpinned query also handles zero variables.

For unrestricted rank, even a star of cross terms encodes SUBSET SUM for
any positive number of rows. The construction copies weights, zeros and the
target, so for any polynomial padding this gives NP-hardness. The Boolean
witness is checked by dense sums with the partial-sum bound below. We use
the standard complexity of rank and SUBSET SUM as external facts. The
theorem formalizes the reductions and size bounds.
-/

namespace OMA.S_mo_228056_c2

abbrev Col (n : ℕ) := Sym2 (Fin n)
abbrev Data (n m : ℕ) := Matrix (Fin m) (Col n) ℤ

def bit (v : Bool) : ℤ := if v then 1 else 0

variable {n m : ℕ}

def mon (x : Fin n → Bool) : Col n → ℤ :=
  Sym2.lift ⟨fun i j => bit (x i) * bit (x j), fun _ _ => mul_comm _ _⟩

def Feasible (A : Data n m) (b : Fin m → ℤ) : Prop :=
  ∃ x : Fin n → Bool, ∀ r, ∑ k, A r k * mon x k = b r

def rational {R C : Type} (A : Matrix R C ℤ) : Matrix R C ℚ :=
  A.map fun a => (a : ℚ)

abbrev Query (n : ℕ) := Option (Col n × Bool)

def pinRow (q : Query n) (k : Col n) : ℤ :=
  match q with
  | none => 0
  | some (j, _) => if k = j then 1 else 0

def pinValue (q : Query n) : ℤ :=
  match q with
  | none => 0
  | some (_, v) => bit v

/-- Append the RHS as a column and one optional coordinate constraint as a row. -/
def probe (A : Data n m) (b : Fin m → ℤ) (q : Query n) :
    Matrix (Option (Fin m)) (Option (Col n)) ℤ :=
  Matrix.of fun r c => match r, c with
    | some i, some k => A i k
    | some i, none => b i
    | none, some k => pinRow q k
    | none, none => pinValue q

noncomputable def answer (A : Data n m) (b : Fin m → ℤ) (q : Query n) : Bool :=
  decide ((rational (probe A b q)).rank < Fintype.card (Option (Col n)))

inductive Test (n : ℕ) where
  | ask (q : Query n)
  | both (a b : Test n)
  | branch (cond yes no : Test n)

def Test.eval (read : Query n → Bool) : Test n → Bool
  | .ask q => read q
  | .both a b => a.eval read && b.eval read
  | .branch c a b => if c.eval read then a.eval read else b.eval read

def Test.nodes : Test n → ℕ
  | .ask _ => 1
  | .both a b => a.nodes + b.nodes + 1
  | .branch c a b => c.nodes + a.nodes + b.nodes + 1

/-- A diagonal entry is one exactly when its one-pin succeeds.
Check each product against the corresponding pin, including the diagonals. -/
def checks : List (Fin n × Fin n) → Test n
  | [] => .ask none
  | (i, j) :: tail =>
    .both (.branch (.both (.ask (some (s(i,i), true))) (.ask (some (s(j,j), true))))
        (.ask (some (s(i,j), true))) (.ask (some (s(i,j), false)))) (checks tail)

def algorithm (n : ℕ) : Test n :=
  checks ((List.finRange n).product (List.finRange n))

def SubsetSum (w : Fin n → ℕ) (t : ℕ) : Prop :=
  ∃ x : Fin n → Bool, ∑ i, (w i : ℤ) * bit (x i) = (t : ℤ)

/-- The extra variable multiplies all selected weights. -/
def starMatrix (m : ℕ) (w : Fin n → ℕ) : Data (n+1) m :=
  Matrix.of fun _ k => ∑ i, if s((0 : Fin (n+1)), i.succ) = k then (w i : ℤ) else 0

theorem main :
    (∀ n : ℕ, Fintype.card (Col n) = n * (n + 1) / 2 ∧
      Fintype.card (Query n) = n * (n + 1) + 1 ∧
      (algorithm n).nodes = 7 * n^2 + 1) ∧
    (∀ (n m : ℕ) (A : Data n m) (b : Fin m → ℤ),
      (∀ q r c, probe A b q r c = 0 ∨ probe A b q r c = 1 ∨
        (∃ i, probe A b q r c = b i) ∨ ∃ i j, probe A b q r c = A i j) ∧
      ((rational A).rank = Fintype.card (Col n) →
        n * (n + 1) / 2 ≤ m ∧ (Feasible A b ↔ (algorithm n).eval (answer A b) = true)) ∧
      (∀ B : ℤ, 0 ≤ B → (∀ r k, |A r k| ≤ B) →
        ∀ (x : Fin n → Bool) (r : Fin m) (S : Finset (Col n)),
          |∑ k ∈ S, A r k * mon x k| ≤ (n * (n + 1) / 2 : ℕ) * B)) ∧
    (∀ (n m : ℕ) (w : Fin n → ℕ) (t : ℕ), 0 < m →
      (SubsetSum w t ↔ Feasible (starMatrix m w) (fun _ => (t : ℤ))) ∧
      (rational (starMatrix m w)).rank ≤ 1 ∧
      ∀ r k, starMatrix m w r k = 0 ∨ ∃ i, starMatrix m w r k = (w i : ℤ)) := by sorry

end OMA.S_mo_228056_c2
