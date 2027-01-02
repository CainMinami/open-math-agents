-- corrects: arxiv-2610.31655
import Mathlib

/-!
Plabic promotions beyond cluster: quantum cluster structures and the dual canonical basis,
https://arxiv.org/abs/2610.31655
Credit: @Harry-Jing

What the source asks. J.-R. Li, M. Oren Perlstein and R. J. Tessler conjecture that (1) every promotion map defined by a
solvable dominant plabic tangle lifts to a quantum cluster quasi-homomorphism, and (2) the lifts can be chosen to send
dual canonical basis elements to dual canonical basis elements, up to frozen Laurent monomials.

What this edition states: a PARTIAL ANSWER, namely conjecture (1) for the family of unary star promotions, for every
`m ≥ 3` and every `n ≥ m + 1`. This is part (a) of the theorem on explicit rational promotions in Section 3 of the paper
(the theorem announced in its introduction as the verification of the first conjecture for the known families); it is the
result of the authors of the paper. The classical statement behind it is Theorem 8.1 of Even-Zohar, Parisi,
Sherman-Bennett, Tessler and Williams, https://arxiv.org/abs/2508.02891, and the criterion used for the lift is due to
Chang, Huang and Li.

In words. Let `D' = {1, 3, 4, …, n}`. Take the quantum rectangles seed of the Grassmannian `Gr(m, D')` and the quantum
rectangles seed of `Gr(m, n)` whose first grid column is frozen in addition, each in the skew field of fractions of its
quantum torus. Both are quantum seeds (`Bᵀ Λ = (2 I | 0)`), and their mutable positions are matched by `(r,c) ↦ (r,c+1)`.
First, the integer matrix `unaryCol` is the exponent matrix of classical unary star promotion: substituting the promoted
vectors in the minor at any position of the source seed gives the Laurent monomial in the minors of the target seed with
these exponents. Secondly, there is a homomorphism `Ψ` with `Ψ(X^a) = Z^(M a)` on all based monomials, `M` being that
matrix; it maps the quantum cluster algebra of the source seed into the quantum cluster algebra of the target seed; and it
satisfies the defining conditions of a quantum cluster quasi-homomorphism on the initial seeds and on every pair of seeds
obtained from them by the same sequence of mutations.

What is NOT covered: conjecture (1) for general solvable dominant tangles and for the other families treated in the paper
(BCFW product, spurion, chain-tree, forest, and the terminal presentation of unary promotion); conjecture (2), on the dual
canonical basis, in any case. The tangle that defines unary star promotion does not appear: the promotion is given by the
explicit substitution of vectors of the cited definition. The identification of the cluster algebra of the rectangles seed
with the quantum Grassmannian (Grabowski and Launois) is not used or proved: seeds are given by their data, as in the
paper, the commutation exponents being those of the weak separation rule for quantum minors.

What was wrong before: the earlier statement was an auxiliary commutation relation between numerators and structural
minors, equation (A.8) of the paper, with the relations between minors as hypotheses; it mentioned no cluster structure
and no promotion map, so it addressed neither conjecture.

Conventions. The coefficient ring `k` is any commutative ring with a unit `v`, in the role of `q^(1/2)`; the paper has
`k = ℂ[q^(±1/2)]` and `v = q^(1/2)`, and `v = 1` gives the classical quasi-homomorphism. The size is `n = m + 1 + L` with
`L ≥ 0`, so the source seed has `L` grid columns and the target seed has `L + 1`; for `L = 0` the source seed is the corner
alone. Grid positions are stored from `0` and read from `1`. The matrix `M` is the one of the appendix of the paper.
Vectors `z_i` are indexed by all natural numbers; only `1 ≤ i ≤ n` matter.
-/

namespace OMA.S_arxiv_2610_31655_c2

/-- The pairing `aᵀ Λ b` of two integer exponent vectors under a commutation matrix `Λ`. -/
def form {I : Type*} [Fintype I] (Λ : Matrix I I ℤ) (a b : I → ℤ) : ℤ :=
  a ⬝ᵥ (Λ.mulVec b)

/-- The column with index `i` of an (extended) exchange matrix, as an exponent vector. -/
def col {I : Type*} (B : Matrix I I ℤ) (i : I) : I → ℤ := fun j => B j i

/-- `X` is a based toric frame with commutation matrix `Λ` in the skew field `F`, over the coefficient ring `k`, where
the unit `v` of `k` is `q^(1/2)`: the map `a ↦ X^a` is the family of based Laurent monomials
`X^a = q^(-(1/2) ∑_{i<j} a_i a_j Λ_ij) X_1^(a_1) ⋯ X_s^(a_s)` of a quantum torus inside `F`, and `F` is the skew field of
fractions of that torus. -/
structure IsToricFrame {k : Type*} [CommRing k] (v : kˣ) {I : Type*} [Fintype I]
    (Λ : Matrix I I ℤ) {F : Type*} [DivisionRing F] [Algebra k F] (X : (I → ℤ) → F) : Prop where
  /-- The trivial monomial is `1`. -/
  map_zero : X 0 = 1
  /-- The multiplication rule `X^a X^b = q^(aᵀ Λ b / 2) X^(a+b)`. -/
  map_mul : ∀ a b, X a * X b = (v ^ form Λ a b) • X (a + b)
  /-- The monomials are linearly independent over the coefficient ring: they form a basis of the torus. -/
  indep : LinearIndependent k X
  /-- The skew field `F` is generated by the coefficients and the monomials. -/
  generates : Subfield.closure (Set.range (algebraMap k F) ∪ Set.range X) = ⊤

/-- A quantum seed in `F`, with positions `I`: the frame `a ↦ X^a` (the cluster variable at `i` is `X^(e_i)`), the
exchange matrix (only its columns at mutable positions are used) and the commutation matrix. Which positions are
mutable is recorded separately, by a predicate on `I`. -/
structure Seed (I F : Type*) where
  /-- The based monomials of the seed. -/
  frame : (I → ℤ) → F
  /-- The exchange matrix `B`. -/
  exch : Matrix I I ℤ
  /-- The commutation matrix `Λ`. -/
  comm : Matrix I I ℤ

/-- The exponent vector `-e_i + [b_i]_+`. -/
def expPos {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (i : I) : I → ℤ :=
  fun j => (if j = i then -1 else 0) + max (B j i) 0

/-- The exponent vector `-e_i + [-b_i]_+`. -/
def expNeg {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (i : I) : I → ℤ :=
  fun j => (if j = i then -1 else 0) + max (-B j i) 0

/-- The matrix `E_i(B)` through which commutation matrices are transported by mutation: the identity matrix, except that
column `i` is `-1` at `i` and `[-b_{pi}]_+` at the other positions `p`. -/
def mutMat {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (i : I) : Matrix I I ℤ :=
  fun p j => if j = i then (if p = i then -1 else max (-B p i) 0) else (if p = j then 1 else 0)

/-- Mutation of the exchange matrix in direction `i`. -/
def mutExch {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (i : I) : Matrix I I ℤ :=
  fun p j => if p = i ∨ j = i then -B p j
    else B p j + max (B p i) 0 * max (B i j) 0 - max (-B p i) 0 * max (-B i j) 0

/-- Quantum seed mutation in direction `i` (Berenstein and Zelevinsky). The new variable is
`X_i' = X^(-e_i+[b_i]_+) + X^(-e_i+[-b_i]_+)`, the other variables are kept, the commutation matrix becomes
`Λ' = E_i(B)ᵀ Λ E_i(B)`, and the new based monomial with exponent `a` is
`q^(-Λ'(a', a_i e_i)/2) X^(a') (X_i')^(a_i)`, where `a'` is `a` with its entry at `i` replaced by `0`. -/
def Seed.mutate {k : Type*} [CommRing k] (v : kˣ) {I : Type*} [Fintype I] [DecidableEq I]
    {F : Type*} [DivisionRing F] [Algebra k F] (S : Seed I F) (i : I) : Seed I F where
  frame := fun a =>
    (v ^ (-form ((mutMat S.exch i).transpose * S.comm * mutMat S.exch i)
        (Function.update a i 0) (Pi.single i (a i)))) •
      (S.frame (Function.update a i 0) *
        (S.frame (expPos S.exch i) + S.frame (expNeg S.exch i)) ^ (a i))
  exch := mutExch S.exch i
  comm := (mutMat S.exch i).transpose * S.comm * mutMat S.exch i

/-- The seed obtained by mutating successively in the directions listed in `w`. -/
def Seed.mutates {k : Type*} [CommRing k] (v : kˣ) {I : Type*} [Fintype I] [DecidableEq I]
    {F : Type*} [DivisionRing F] [Algebra k F] (S : Seed I F) (w : List I) : Seed I F :=
  w.foldl (fun T i => T.mutate v i) S

/-- The quantum cluster algebra of a seed: the `k`-subalgebra of `F` generated by all variables of all seeds obtained by
iterated mutation at mutable positions, and by the inverses of the frozen variables. -/
def clusterAlgebra {k : Type*} [CommRing k] (v : kˣ) {I : Type*} [Fintype I] [DecidableEq I]
    {F : Type*} [DivisionRing F] [Algebra k F] (isMut : I → Prop) (S : Seed I F) :
    Subalgebra k F :=
  Algebra.adjoin k
    ({x | ∃ w : List I, (∀ i ∈ w, isMut i) ∧ ∃ i, x = (S.mutates v w).frame (Pi.single i 1)} ∪
      {x | ∃ i, ¬ isMut i ∧ x = S.frame (-Pi.single i 1)})

/-- Compatibility `Bᵀ Λ = (2 I | 0)` of an exchange matrix with a commutation matrix: the condition that makes the data a
quantum seed. -/
def IsCompatible {I : Type*} [Fintype I] [DecidableEq I] (isMut : I → Prop)
    (B Λ : Matrix I I ℤ) : Prop :=
  ∀ i, isMut i → ∀ j, (B.transpose * Λ) i j = if i = j then 2 else 0

/-- The defining conditions of a quantum cluster quasi-homomorphism `Ψ`, read on the seed `S` of the source and the seed
`T` of the target, with mutable positions matched by `σ`. A frozen exponent vector is one that vanishes at all mutable
positions of the target. -/
structure IsQuasiAt {k : Type*} [CommRing k] {I J F F' : Type*} [DecidableEq I] [DecidableEq J]
    [DivisionRing F] [Algebra k F] [DivisionRing F'] [Algebra k F']
    (mutI : I → Prop) (mutJ : J → Prop) (σ : I → J) (S : Seed I F) (T : Seed J F')
    (Ψ : F →ₐ[k] F') : Prop where
  /-- The principal exchange matrices agree. -/
  principal : ∀ i j, mutI i → mutI j → T.exch (σ i) (σ j) = S.exch i j
  /-- A mutable variable goes to its matched variable times a frozen Laurent monomial, the product being based. -/
  mutable_var : ∀ i, mutI i → ∃ h : J → ℤ, (∀ j, mutJ j → h j = 0) ∧
    Ψ (S.frame (Pi.single i 1)) = T.frame (Pi.single (σ i) 1 + h)
  /-- A frozen variable goes to a based frozen Laurent monomial. -/
  frozen_var : ∀ i, ¬ mutI i → ∃ h : J → ℤ, (∀ j, mutJ j → h j = 0) ∧
    Ψ (S.frame (Pi.single i 1)) = T.frame h
  /-- The based exchange monomials `X^(b_i)` are preserved. -/
  exchange : ∀ i, mutI i → Ψ (S.frame (col S.exch i)) = T.frame (col T.exch (σ i))

/-- The positions of a rectangles seed with `m` rows and `L` columns: the corner (`none`), which has coordinates
`(0,0)`, and the grid positions, where `some (r, c)` has coordinates `(r+1, c+1)`. For `L = 0` only the corner is left. -/
abbrev Pos (m L : ℕ) : Type := Option (Fin m × Fin L)

/-- The row of a position, from `1` to `m` on the grid, and `0` for the corner. -/
def Pos.row {m L : ℕ} : Pos m L → ℕ
  | none => 0
  | some p => p.1.val + 1

/-- The column of a position, from `1` to `L` on the grid, and `0` for the corner. -/
def Pos.column {m L : ℕ} : Pos m L → ℕ
  | none => 0
  | some p => p.2.val + 1

/-- The column set `R_{r,c} = {d_1, …, d_(m-r)} ∪ {d_(m-r+c+1), …, d_(m+c)}` of the quantum minor at position `(r,c)` of
the rectangles seed on the ordered alphabet `d_1 < d_2 < ⋯`; the corner has `R_{0,0} = {d_1, …, d_m}`. -/
def rectLabel (d : ℕ → ℕ) (m r c : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (m - r) ∪ Finset.Icc (m - r + c + 1) (m + c)).image d

/-- The exponent `λ(I, J)` in the rule `Δ_I Δ_J = q^(λ(I,J)) Δ_J Δ_I` for weakly separated column sets. If `J \ I` splits
into a part `J₋` below and a part `J₊` above `I \ J`, it is `|J₊| - |J₋|`; otherwise `I \ J` splits into `I₋` below and
`I₊` above `J \ I`, and it is `|I₋| - |I₊|`. -/
def weakSep (I J : Finset ℕ) : ℤ :=
  if ∀ j ∈ J \ I, (∀ i ∈ I \ J, i < j) ∨ (∀ i ∈ I \ J, j < i) then
    (((J \ I).filter fun j => ∀ i ∈ I \ J, i < j).card : ℤ) -
      ((J \ I).filter fun j => ∀ i ∈ I \ J, j < i).card
  else
    (((I \ J).filter fun i => ∀ j ∈ J \ I, i < j).card : ℤ) -
      ((I \ J).filter fun i => ∀ j ∈ J \ I, j < i).card

/-- The commutation matrix of the rectangles seed on the alphabet `d`. -/
def rectComm (d : ℕ → ℕ) (m L : ℕ) : Matrix (Pos m L) (Pos m L) ℤ := fun p q =>
  weakSep (rectLabel d m p.row p.column) (rectLabel d m q.row q.column)

/-- The arrows of the rectangles quiver: `(r,c) → (r,c+1)`, `(r,c) → (r+1,c)`, `(r+1,c+1) → (r,c)` between grid positions,
and corner `→ (1,1)`. -/
def rectArrow {m L : ℕ} (p q : Pos m L) : Prop :=
  (1 ≤ p.row ∧ q.row = p.row ∧ q.column = p.column + 1) ∨
  (1 ≤ p.row ∧ q.row = p.row + 1 ∧ q.column = p.column) ∨
  (1 ≤ q.row ∧ p.row = q.row + 1 ∧ p.column = q.column + 1) ∨
  (p.row = 0 ∧ q.row = 1 ∧ q.column = 1)

/-- Having an arrow is decidable. -/
instance {m L : ℕ} (p q : Pos m L) : Decidable (rectArrow p q) := by
  unfold rectArrow; infer_instance

/-- The exchange matrix of the rectangles seed: the number of arrows `p → q` minus the number of arrows `q → p`. -/
def rectExch (m L : ℕ) : Matrix (Pos m L) (Pos m L) ℤ := fun p q =>
  (if rectArrow p q then 1 else 0) - (if rectArrow q p then 1 else 0)

/-- The increasing enumeration `1, 3, 4, 5, …` of the source alphabet `D' = {1, 3, 4, …, n}`. -/
def srcLabel (i : ℕ) : ℕ := if i ≤ 1 then i else i + 1

/-- Mutable positions of the source seed: all but the corner, the bottom row and the rightmost column. -/
def srcMut {m L : ℕ} (p : Pos m L) : Prop :=
  1 ≤ p.row ∧ p.row + 1 ≤ m ∧ p.column + 1 ≤ L

/-- Mutable positions of the partially frozen target seed: all but the corner, the bottom row, the rightmost column and
the first grid column, which is frozen in addition. -/
def tgtMut {m L : ℕ} (p : Pos m L) : Prop :=
  1 ≤ p.row ∧ p.row + 1 ≤ m ∧ p.column + 1 ≤ L ∧ 2 ≤ p.column

/-- The matching of positions, `(r,c) ↦ (r,c+1)`: same row, same largest label. (Its value at the corner plays no role.) -/
def shift {m L : ℕ} : Pos m L → Pos m (L + 1)
  | none => none
  | some p => some (p.1, p.2.succ)

/-- The position `(m-1, 1)` of the target seed, which carries `A = Δ_{1,3,4,…,m+1}`. -/
def posA (m L : ℕ) (hm : 3 ≤ m) : Pos m (L + 1) := some (⟨m - 2, by omega⟩, 0)

/-- The exponent vectors of unary star promotion: the corner variable goes to `A`; the variable at `(r,c)` goes to the
target variable at `(r,c+1)`, times `A / D_r` when `r ≤ m-2`, where `D_r = Δ_{[m+1] ∖ {m+1-r}}` is the target variable at
position `(r,1)`. -/
def unaryCol (m L : ℕ) (hm : 3 ≤ m) : Pos m L → (Pos m (L + 1) → ℤ)
  | none => Pi.single (posA m L hm) 1
  | some p => Pi.single (some (p.1, p.2.succ)) 1 +
      if p.1.val + 1 ≤ m - 2 then
        Pi.single (posA m L hm) 1 - Pi.single (some (p.1, 0)) 1
      else 0

/-- The exponent matrix of unary star promotion, applied to an exponent vector of the source seed. -/
def unaryExp (m L : ℕ) (hm : 3 ≤ m) (a : Pos m L → ℤ) : Pos m (L + 1) → ℤ :=
  ∑ p, a p • unaryCol m L hm p

/-- The maximal minor of the vectors `z_1, z_2, …` of `K^m` on a set `I` of `m` labels, taken in increasing order. -/
noncomputable def minor {K : Type*} [Field K] {m : ℕ} (z : ℕ → Fin m → K) (I : Finset ℕ) : K :=
  if h : I.card = m then Matrix.det (fun a b : Fin m => z (I.orderEmbOfFin h b) a) else 0

/-- Classical unary star promotion of vectors: for `3 ≤ j ≤ m` the vector `z_j` is replaced by
`((1∧2∧⋯∧j-1) ∩ (j∧j+1∧⋯∧m+1)) / Δ_{[m+1] ∖ j}`, that is, by
`∑_{i=j}^{m+1} (-1)^(i-j) (Δ_{[m+1] ∖ i} / Δ_{[m+1] ∖ j}) z_i`, and the other vectors are kept. -/
noncomputable def starPromote {K : Type*} [Field K] {m : ℕ} (z : ℕ → Fin m → K) (j : ℕ) :
    Fin m → K :=
  if 3 ≤ j ∧ j ≤ m then
    ∑ i ∈ Finset.Icc j (m + 1),
      ((-1) ^ (i - j) * (minor z ((Finset.Icc 1 (m + 1)).erase i) /
        minor z ((Finset.Icc 1 (m + 1)).erase j))) • z i
  else z j

theorem main : ∀ {k : Type*} [CommRing k] (v : kˣ) (m L : ℕ) (hm : 3 ≤ m)
    {F F' : Type*} [DivisionRing F] [Algebra k F] [DivisionRing F'] [Algebra k F']
    (X : (Pos m L → ℤ) → F) (hX : IsToricFrame v (rectComm srcLabel m L) X)
    (Z : (Pos m (L + 1) → ℤ) → F') (hZ : IsToricFrame v (rectComm id m (L + 1)) Z),
    IsCompatible srcMut (rectExch m L) (rectComm srcLabel m L) ∧
    IsCompatible tgtMut (rectExch m (L + 1)) (rectComm id m (L + 1)) ∧
    Set.BijOn (shift (m := m) (L := L)) {p | srcMut p} {p | tgtMut p} ∧
    (∀ {K : Type} [Field K] (z : ℕ → Fin m → K),
      (∀ j, 3 ≤ j → j ≤ m → minor z ((Finset.Icc 1 (m + 1)).erase j) ≠ 0) →
      ∀ p : Pos m L, minor (starPromote z) (rectLabel srcLabel m p.row p.column) =
        ∏ q, minor z (rectLabel id m q.row q.column) ^ unaryCol m L hm p q) ∧
    ∃ Ψ : F →ₐ[k] F',
      (∀ a, Ψ (X a) = Z (unaryExp m L hm a)) ∧
      clusterAlgebra v srcMut ⟨X, rectExch m L, rectComm srcLabel m L⟩ ≤
        (clusterAlgebra v tgtMut ⟨Z, rectExch m (L + 1), rectComm id m (L + 1)⟩).comap Ψ ∧
      ∀ w : List (Pos m L), (∀ p ∈ w, srcMut p) →
        IsQuasiAt srcMut tgtMut shift
          (Seed.mutates v ⟨X, rectExch m L, rectComm srcLabel m L⟩ w)
          (Seed.mutates v ⟨Z, rectExch m (L + 1), rectComm id m (L + 1)⟩ (w.map shift)) Ψ := by sorry

end OMA.S_arxiv_2610_31655_c2
