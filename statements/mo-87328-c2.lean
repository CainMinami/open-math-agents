-- corrects: mo-87328
import Mathlib

/-!
Bijective proof for bialgebra identity of LR coefficients, https://mathoverflow.net/questions/87328
Credit: @Harry-Jing

What the source asks. The Littlewood-Richardson coefficients c^nu_{lam,mu} are the structure constants of
the product of Schur functions and also of the coproduct Delta of the ring of symmetric functions. Expanding
Delta(s_kappa s_lam) = Delta(s_kappa) Delta(s_lam) gives, for all partitions kappa, lam, mu, nu,

  sum_rho c^rho_{kappa,lam} c^rho_{mu,nu}
    = sum_{s1,s2,s3,s4} c^kappa_{s1,s2} c^lam_{s3,s4} c^mu_{s1,s3} c^nu_{s2,s4},

and the post asks for a bijection behind this identity.

What this edition states. It is the identity of the question itself, for all four partitions, in the
bijective form that is asked for: every coefficient is the set of Littlewood-Richardson tableaux that it
counts, a product is a Cartesian product, a sum is a disjoint union, and the theorem says that the two
resulting sets are finite and that there is a bijection between them.

What was wrong before. The display in the post has misprinted indices on the right-hand side (it reads
c^kappa_{s1,s2} c^lam_{s2,s3} c^mu_{s3,s4} c^nu_{s4,s1}, which is not the expansion of the bialgebra law and
is false already for one-row partitions); the earlier statement copied the misprint and was refuted for that
reason only. Here the right-hand side is the one that the bialgebra law, stated in the sentence just before the
display, really gives.

Whose result. The identity is classical and is derived in the post from the bialgebra law; the post has no
answer, and the proof supplied with this edition is our own.

What is NOT covered. The theorem asserts that a bijection exists for all kappa, lam, mu, nu; as both sets are
finite, this is equivalent to the displayed identity of numbers. Whether a bijection is explicit, natural or given
by a simple rule (jeu de taquin, pictures, hives), which is what the post would like best, is not a formal property,
and nothing of the kind is claimed.

Conventions. Partitions are Mathlib's Young diagrams; rows, columns and entries are numbered from 0. The
tableaux counted by c^nu_{lam,mu} have shape nu/lam and content mu. As in Mathlib's semistandard tableaux, the
filling is a function on all pairs (row, column) that is 0 outside the shape. The reverse reading word runs through the
rows from top to bottom, each row from right to left.
-/

namespace OMA.S_mo_87328_c2

/-- The cells of the skew shape `nu / lam`, as pairs (row, column). -/
def skewCells (lam nu : YoungDiagram) : Finset (ℕ × ℕ) := nu.cells \ lam.cells

/-- The cells of `nu / lam` that have been read, in the reverse reading order (rows from top to bottom, each
row from right to left), once the reading has gone through all rows above row `i` and through row `i` down to
column `j` included. -/
def readUpTo (lam nu : YoungDiagram) (i j : ℕ) : Finset (ℕ × ℕ) :=
  {c ∈ skewCells lam nu | c.1 < i ∨ (c.1 = i ∧ j ≤ c.2)}

/-- Littlewood-Richardson tableaux of shape `nu / lam` and content `mu`; their number is the
Littlewood-Richardson coefficient `c^nu_{lam,mu}`. -/
structure LR (lam mu nu : YoungDiagram) where
  /-- The shape `nu / lam` makes sense. -/
  sub : lam ≤ nu
  /-- The entry in row `i` and column `j`. -/
  entry : ℕ → ℕ → ℕ
  /-- The filling is 0 outside the shape (so that it carries no information there). -/
  zeros : ∀ i j, (i, j) ∉ skewCells lam nu → entry i j = 0
  /-- Rows increase weakly. -/
  row_weak : ∀ i j₁ j₂, j₁ < j₂ → (i, j₁) ∈ skewCells lam nu → (i, j₂) ∈ skewCells lam nu →
    entry i j₁ ≤ entry i j₂
  /-- Columns increase strictly. -/
  col_strict : ∀ i₁ i₂ j, i₁ < i₂ → (i₁, j) ∈ skewCells lam nu → (i₂, j) ∈ skewCells lam nu →
    entry i₁ j < entry i₂ j
  /-- The entry `k` occurs as often as the length of row `k` of `mu`. -/
  content : ∀ k, (Finset.card {c ∈ skewCells lam nu | entry c.1 c.2 = k}) = mu.rowLen k
  /-- The reverse reading word is a ballot sequence: at every moment of the reading, `k` has been seen at least
  as often as `k + 1`. -/
  ballot : ∀ i j k, (Finset.card {c ∈ readUpTo lam nu i j | entry c.1 c.2 = k + 1}) ≤
    Finset.card {c ∈ readUpTo lam nu i j | entry c.1 c.2 = k}

/-- The set counted by `sum_rho c^rho_{kap,lam} c^rho_{mu,nu}`. -/
abbrev ProductSide (kap lam mu nu : YoungDiagram) : Type :=
  Σ rho : YoungDiagram, LR kap lam rho × LR mu nu rho

/-- The set counted by `sum c^kap_{s1,s2} c^lam_{s3,s4} c^mu_{s1,s3} c^nu_{s2,s4}`, the sum being over all
quadruples `(s1, s2, s3, s4)` of partitions. -/
abbrev CoproductSide (kap lam mu nu : YoungDiagram) : Type :=
  Σ s : YoungDiagram × YoungDiagram × YoungDiagram × YoungDiagram,
    LR s.1 s.2.1 kap × LR s.2.2.1 s.2.2.2 lam × LR s.1 s.2.2.1 mu × LR s.2.1 s.2.2.2 nu

/-- For all partitions, the two sides of the bialgebra identity for Littlewood-Richardson coefficients are
finite sets of (tuples of) Littlewood-Richardson tableaux, and there is a bijection between them. -/
theorem main : ∀ kap lam mu nu : YoungDiagram,
    Finite (ProductSide kap lam mu nu) ∧ Finite (CoproductSide kap lam mu nu) ∧
      Nonempty (ProductSide kap lam mu nu ≃ CoproductSide kap lam mu nu) := by sorry

end OMA.S_mo_87328_c2
