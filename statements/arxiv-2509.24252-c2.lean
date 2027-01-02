-- corrects: arxiv-2509.24252
import Mathlib

/-!
Representation Theoretic Bases for the Delta-Springer Module, https://arxiv.org/abs/2509.24252
(Raymond Chou, Mitsuki Hanada)
Credit: @Harry-Jing

What the source asks. The paper looks for higher Specht bases of the Delta-Springer modules R_{n,lambda,s} and of their
special case, the Garsia-Procesi modules R_mu. Two explicit candidates exist: the authors' own set (their Conjecture E,
proved by them for two-row lambda, s the number of rows) and the older set C'_mu of Gillespie and Rhoades, which those
authors conjectured to descend to a higher Specht basis of R_mu for every partition mu (Conjecture 3.6 of
https://arxiv.org/abs/2005.02110). In the section `Connection to Gillespie-Rhoades Bases` the source writes:
`A natural question to ask is whether this other set C'_mu also forms a higher Specht basis of R_mu. We answer this
question using an example`, and concludes that C'_mu does not form a basis of R_mu in general.

What this edition states (a partial answer, kind B: a question which the source poses and settles). The Gillespie-Rhoades
conjecture is false. In detail: (1) it is not true that for every partition mu the set C'_mu of semistandard higher
Specht polynomials F_T^S (S semistandard of content mu, T standard of the same shape) descends to a basis of
R_mu = Q[x_1,...,x_n]/I_mu, I_mu the Tanisaki ideal; (2) it fails for mu = (2,2,2,2,2); (3) the reason is the one given
in the source: there is a semistandard S of shape (4,4,1,1) and content (2,2,2,2,2) such that F_T^S is the zero
polynomial for every standard T of that shape.

Whose result. The counterexample is due to Chou and Hanada (the source, last section). The definitions of C'_mu, of
the cocharge word and of F_T^S are those of Gillespie and Rhoades (Section 3 of arXiv 2005.02110), to which the
source refers.

What the earlier statement got wrong. It stated only an elementary lemma on the descent order (compatibility with
restriction to a subset and its complement), which says nothing about bases of these modules.

What is NOT covered. The authors' own Conjecture E for R_{n,lambda,s} (open in general), their theorem for two-row
lambda, and their descent basis and Frobenius character theorems are not stated here.

Conventions. Partitions are Mathlib Young diagrams; a cell is (row, column), both counted from 0, row 0 being the
longest row. The source draws row 0 at the bottom, so its reading word (rows from top to bottom) lists the row of
largest index first and row 0 last. Semistandard tableaux are those of Mathlib, with entries 1, 2, 3, ... inside the
shape. The variables x_1, ..., x_n are indexed by `Fin n`, so a standard tableau is a bijection from the cells to
`Fin n` that increases along rows and columns. Positions in a word are counted from 0. Descends to a basis is read in
the weakest way (the set of residue classes is linearly independent and spans), so the negation is the strongest one: the
stronger readings (distinct pairs (S,T) give distinct classes, or the basis is moreover compatible with the decomposition
into irreducible representations of the symmetric group) fail as well.
-/

namespace OMA.S_arxiv_2509_24252_c2

open MvPolynomial

/-- The semistandard tableau `S` has content `mu`: its entries are positive, and the letter `i + 1` occurs exactly
`mu_{i+1}` times (the length of the row of `mu` with index `i`). In particular the shape has as many cells as `mu`. -/
def HasContent {lam : YoungDiagram} (S : SemistandardYoungTableau lam) (mu : YoungDiagram) : Prop :=
  (∀ c ∈ lam.cells, 1 ≤ S c.1 c.2) ∧
    ∀ i : ℕ, (lam.cells.filter (fun c => S c.1 c.2 = i + 1)).card = mu.rowLen i

/-- A standard Young tableau with `n` cells, of shape `lam`: a bijection from the cells to `Fin n` (the value `m`
stands for the entry `m + 1`) which increases along the rows and along the columns. -/
structure StandardTableau (n : ℕ) (lam : YoungDiagram) where
  /-- The filling. -/
  toEquiv : {c : ℕ × ℕ // c ∈ lam.cells} ≃ Fin n
  /-- Entries increase along each row. -/
  row_lt : ∀ c d : {c : ℕ × ℕ // c ∈ lam.cells}, c.1.1 = d.1.1 → c.1.2 < d.1.2 → toEquiv c < toEquiv d
  /-- Entries increase along each column, away from the longest row. -/
  col_lt : ∀ c d : {c : ℕ × ℕ // c ∈ lam.cells}, c.1.2 = d.1.2 → c.1.1 < d.1.1 → toEquiv c < toEquiv d

/-- The cells of `lam` in reading order: the row of largest index first, row 0 last, each row from left to right. -/
def readingCells (lam : YoungDiagram) : List (ℕ × ℕ) :=
  (List.range (lam.colLen 0)).reverse.flatMap fun i => (List.range (lam.rowLen i)).map fun j => (i, j)

/-- The reading word of a semistandard tableau. -/
def readingWord {lam : YoungDiagram} (S : SemistandardYoungTableau lam) : List ℕ :=
  (readingCells lam).map fun c => S c.1 c.2

/-- The cyclically previous letter `k` before position `p` in the word `w`, among the positions in the increasing list
`A`: the rightmost position in `A` to the left of `p` that carries the letter `k`, if there is one, and otherwise the
rightmost position in `A` that carries the letter `k`. -/
def cprev (w A : List ℕ) (k p : ℕ) : Option ℕ :=
  ((A.filter fun q => w.getD q 0 = k ∧ q < p).getLast?).or (A.filter fun q => w.getD q 0 = k).getLast?

/-- The rest of a standard subword of `w` (among the positions in `A`) from the letter `k` at position `p` on, as a list
of pairs (position, cocharge label), where `c` is the label of position `p`. The next letter `k + 1` is the cyclically
previous one; its label is `c + 1` if it stands to the left of position `p`, and `c` if it stands to the right. The
first argument bounds the number of steps. -/
def standardSubwordFrom (w A : List ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | f + 1, k, p, c =>
    (p, c) :: match cprev w A (k + 1) p with
      | none => []
      | some q => standardSubwordFrom w A f (k + 1) q (if q < p then c + 1 else c)

/-- The standard subword decomposition of `w` restricted to the positions in `A`, as a list of pairs (position, cocharge
label): the first standard subword starts at the rightmost letter 1, which gets the label 0; it is removed, and the
procedure is repeated. The first natural number bounds the number of subwords. -/
def standardSubwords (w : List ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | f + 1, A =>
    match (A.filter fun q => w.getD q 0 = 1).getLast? with
      | none => []
      | some p =>
        standardSubwordFrom w A w.length 1 p 0 ++
          standardSubwords w f
            (A.filter fun q => q ∉ (standardSubwordFrom w A w.length 1 p 0).map Prod.fst)

/-- The cocharge word of a word `w` of partition content: entry `q` is the cocharge label of position `q`. -/
def cochargeWord (w : List ℕ) : List ℕ :=
  (List.range w.length).map fun q => ((standardSubwords w w.length (List.range w.length)).lookup q).getD 0

/-- The cocharge tableau of `S`: the cocharge label of the letter of the reading word that comes from the cell `c`. -/
def cochargeLabel {lam : YoungDiagram} (S : SemistandardYoungTableau lam) (c : ℕ × ℕ) : ℕ :=
  (cochargeWord (readingWord S)).getD ((readingCells lam).idxOf c) 0

/-- The row group `R(T)`: the permutations that preserve each row of `T`. -/
def rowGroup {n : ℕ} {lam : YoungDiagram} (T : StandardTableau n lam) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun g => ∀ m, (T.toEquiv.symm (g m)).1.1 = (T.toEquiv.symm m).1.1

/-- The column group `C(T)`: the permutations that preserve each column of `T`. -/
def colGroup {n : ℕ} {lam : YoungDiagram} (T : StandardTableau n lam) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun g => ∀ m, (T.toEquiv.symm (g m)).1.2 = (T.toEquiv.symm m).1.2

/-- The monomial `x_T^S`: the product over the cells `c` of the variable with index `T(c)` to the power the cocharge
label of `S` at `c`. -/
noncomputable def monomialTS {n : ℕ} {lam : YoungDiagram} (S : SemistandardYoungTableau lam)
    (T : StandardTableau n lam) : MvPolynomial (Fin n) ℚ :=
  ∏ c : {c : ℕ × ℕ // c ∈ lam.cells}, X (T.toEquiv c) ^ cochargeLabel S c.1

/-- The semistandard higher Specht polynomial `F_T^S`: the Young symmetrizer of `T`, the sum over `b` in `C(T)` and `a` in
`R(T)` of `sign(b) b a`, applied to `x_T^S`; a permutation `g` acts by sending `x_i` to `x_{g(i)}`. -/
noncomputable def higherSpecht {n : ℕ} {lam : YoungDiagram} (S : SemistandardYoungTableau lam)
    (T : StandardTableau n lam) : MvPolynomial (Fin n) ℚ :=
  ∑ b ∈ colGroup T, ∑ a ∈ rowGroup T, ((Equiv.Perm.sign b : ℤ) : ℚ) • rename (b * a) (monomialTS S T)

/-- The partial elementary symmetric polynomial `e_d(U)` in the variables with index in `U`. -/
noncomputable def partialEsymm {n : ℕ} (U : Finset (Fin n)) (d : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∑ A ∈ U.powersetCard d, ∏ i ∈ A, X i

/-- The Tanisaki ideal `I_mu` in `n = |mu|` variables, generated by the `e_d(U)` with
`d > |U| - (mu'_n + mu'_{n-1} + ... + mu'_{n-|U|+1})`, where `mu'` is the transpose of `mu` padded with zeros (the
number `mu'_{i+1}` is the length of the column of `mu` with index `i`). -/
noncomputable def tanisakiIdeal (mu : YoungDiagram) : Ideal (MvPolynomial (Fin mu.card) ℚ) :=
  Ideal.span {f | ∃ (U : Finset (Fin mu.card)) (d : ℕ),
    U.card < d + ∑ i ∈ Finset.Ico (mu.card - U.card) mu.card, mu.colLen i ∧ f = partialEsymm U d}

/-- The Gillespie-Rhoades set `C'_mu` of all `F_T^S` with `S` semistandard of content `mu` and `T` standard of the same
shape as `S`, over all shapes. -/
def gillespieRhoadesSet (mu : YoungDiagram) : Set (MvPolynomial (Fin mu.card) ℚ) :=
  {f | ∃ (lam : YoungDiagram) (S : SemistandardYoungTableau lam) (T : StandardTableau mu.card lam),
    HasContent S mu ∧ f = higherSpecht S T}

/-- The set `C'_mu` descends to a basis of the Garsia-Procesi module `R_mu`, the quotient of the polynomial ring by the
Tanisaki ideal: the set of residue classes is linearly independent over the rationals and spans `R_mu`. -/
def DescendsToBasis (mu : YoungDiagram) : Prop :=
  LinearIndepOn ℚ id (Ideal.Quotient.mk (tanisakiIdeal mu) '' gillespieRhoadesSet mu) ∧
    Submodule.span ℚ (Ideal.Quotient.mk (tanisakiIdeal mu) '' gillespieRhoadesSet mu) = ⊤

/-- The partition (2,2,2,2,2) of 10. -/
def mu22222 : YoungDiagram := YoungDiagram.ofRowLens [2, 2, 2, 2, 2] (by decide)

/-- The partition (4,4,1,1) of 10. -/
def lam4411 : YoungDiagram := YoungDiagram.ofRowLens [4, 4, 1, 1] (by decide)

theorem main :
    (¬ ∀ mu : YoungDiagram, DescendsToBasis mu) ∧
      ¬ DescendsToBasis mu22222 ∧
      ∃ S : SemistandardYoungTableau lam4411, HasContent S mu22222 ∧
        ∀ T : StandardTableau mu22222.card lam4411, higherSpecht S T = 0 := by sorry

end OMA.S_arxiv_2509_24252_c2
