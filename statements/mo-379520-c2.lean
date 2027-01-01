-- corrects: mo-379520
import Mathlib

namespace OMA.S_mo_379520_c2

/-!
MathOverflow 379520. Undirected simple adjacency lists with an input size
header M = twice the number of edges, and an index of nonisolated vertices.
Isolated vertices are allowed. The dense regime uses the explicit threshold
M² > n (M + n²), in particular covering positive edge density for large n.

Unit-cost RAM loop counts, with polynomial-size words. Finsets describe
unordered array traversals. The image operation inserts endpoint pairs into
an initially empty direct-address table (one probe per emitted pair).
These are abstract algorithm costs, independent of Lean's Finset implementation.
-/
structure Graph (n : ℕ) where
  nbr : Fin n → Finset (Fin n)
  active : Finset (Fin n)
  M : ℕ
  symm : ∀ {x y}, x ∈ nbr y → y ∈ nbr x
  loopless : ∀ x, x ∉ nbr x
  index_ok : ∀ x, x ∈ active ↔ (nbr x).Nonempty
  size_ok : M = ∑ x ∈ active, (nbr x).card

variable {n : ℕ} (G : Graph n)

def C4 : Prop :=
  ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    a ∈ G.nbr b ∧ c ∈ G.nbr b ∧ c ∈ G.nbr d ∧ a ∈ G.nbr d

def upper (b : Fin n) := (G.nbr b).filter fun a => (G.nbr b).card ≤ (G.nbr a).card

abbrev Path2 (n : ℕ) := Σ _ : Fin n, Σ _ : Fin n, Fin n

def ends (p : Path2 n) := (p.2.1, p.2.2)

def paths (S : Finset (Fin n)) (L R : Fin n → Finset (Fin n)) : Finset (Path2 n) :=
  S.sigma fun b => (L b).sigma fun a => (R b).erase a

/-- Number of inner iterations, computable from list lengths before expansion. -/
def scans := ∑ b ∈ G.active, (upper G b).card * (G.nbr b).card

/-- Return the decision and work. Charge the header, the two passes over
active rows and adjacency entries, and the inner scan (including skipped
diagonals). Each inner iteration performs at most one table insertion. -/
def run : Bool × ℕ :=
  if G.M ^ 2 > n * (G.M + n ^ 2) then (true, 1)
  else
    let w := scans G
    let prep := 1 + 2 * (G.active.card + G.M)
    if w ^ 3 > 64 * (G.M + 1) ^ 4 then (true, prep)
    else
      let P := paths G.active (upper G) G.nbr
      (decide ((P.image ends).card < P.card), prep + w)

/-- Cubing or squaring removes fractional exponents from the time bounds. -/
theorem main : ∀ (n : ℕ) (G : Graph n),
    ((run G).1 = true ↔ C4 G) ∧
    (run G).2 ^ 3 ≤ 729 * (G.M + 1) ^ 4 ∧
    (G.M ^ 2 > n * (G.M + n ^ 2) → (run G).2 ^ 2 ≤ (n + 1) ^ 3) := by sorry

end OMA.S_mo_379520_c2
