-- corrects: mo-421544
import Mathlib

/-!
Why can't $L_\beta$ contain a real coding a well-ordering of order-type $\beta$, when $\beta$ is a gap ordinal?
https://mathoverflow.net/questions/421544
Credit: @Harry-Jing

The source asks for a proof of Lemma 2.4 of Marek and Srebrny (Gaps in the constructible universe, 1973): if $\beta$
is a gap ordinal, that is $(L_{\beta+1} \setminus L_\beta) \cap \mathcal P(\omega) = \emptyset$, and
$X \in L_\beta \cap \mathcal P(\omega)$ codes a well-ordering through a fixed pairing bijection, then the order type of
that well-ordering is less than $\beta$; in particular it is not $\beta$.

This edition states that lemma itself, in full generality, for the genuine constructible hierarchy inside Mathlib's
universe of sets `ZFSet`: every ordinal $\beta$, every real $X$ in $L_\beta$. It is the question itself, not a part of
it. The result is due to Marek and Srebrny; the thread (comments of Andreas Blass and Noah Schweber, and the answer
https://mathoverflow.net/a/470327) explains the idea: code $L_\beta$ by a real that is definable over $L_\beta$, then
diagonalize.

The earlier statement replaced the constructible hierarchy by an arbitrary structure and took the coding of $L_\beta$
by a real (the very step that the question asks about) as an assumption. Here nothing of the kind is assumed.

Conventions. $L_0 = \emptyset$, $L_{\alpha+1}$ is the family of all subsets of $L_\alpha$ that are first-order definable
with parameters over $(L_\alpha, \in)$ (Mathlib's `Set.Definable₁`), and $L_\lambda$ is the union of the earlier levels
at limits. Natural numbers are the von Neumann numerals, $\omega$ is `ZFSet.omega`, and the pairing bijection
$J : \omega \times \omega \to \omega$ is Mathlib's `Nat.pair`. A real $X$ codes the relation
$\{(m, n) : J(m, n) \in X\}$ on its field; only pairs with $m \neq n$ are looked at, so that both usual conventions for
a well-ordering (strict, or reflexive) are covered, and the field may be all of the natural numbers, as in the source,
or a proper subset.

Not covered: the existence of gap ordinals, and the other results of the paper.
-/

namespace OMA.S_mo_421544_c2

open FirstOrder

/-- The only symbol of the language of set theory: one binary relation symbol, for membership. -/
inductive MemSymbol : ℕ → Type
  | mem : MemSymbol 2

/-- The first-order language of set theory: no function symbols, one binary relation symbol. -/
def setLanguage : Language := ⟨fun _ => Empty, MemSymbol⟩

/-- Every family `M` of sets is a structure `(M, ∈)` for the language of set theory, with the true membership. -/
instance memStructure (M : Set ZFSet.{0}) : setLanguage.Structure M where
  funMap := fun f _ => nomatch f
  RelMap := fun r v => match r, v with
    | MemSymbol.mem, v => (v 0 : ZFSet.{0}) ∈ (v 1 : ZFSet.{0})

/-- `Def(M)`: all sets `x` whose elements form a subset of `M` that is first-order definable over `(M, ∈)` with
parameters from `M`. -/
def definablePowerset (M : Set ZFSet.{0}) : Set ZFSet.{0} :=
  {x | ∃ S : Set M, (Set.univ : Set M).Definable₁ setLanguage S ∧
    ∀ z : ZFSet.{0}, z ∈ x ↔ ∃ h : z ∈ M, (⟨z, h⟩ : M) ∈ S}

/-- The constructible hierarchy: `L_0 = ∅`, `L_{α+1} = Def(L_α)`, and unions at limit ordinals. -/
noncomputable def constructibleLevel (α : Ordinal.{0}) : Set ZFSet.{0} :=
  Ordinal.limitRecOn α ∅ (fun _ M => definablePowerset M) (fun o _ M => ⋃ γ : Set.Iio o, M γ.1 γ.2)

/-- `β` is a gap ordinal: no new set of natural numbers appears in `L_{β+1}`, i.e. `(L_{β+1} \ L_β) ∩ P(ω) = ∅`. -/
def IsGapOrdinal (β : Ordinal.{0}) : Prop :=
  (constructibleLevel (β + 1) \ constructibleLevel β) ∩ {x | x ⊆ ZFSet.omega} = ∅

/-- The von Neumann numeral of `n`: `0 = ∅` and `n + 1 = n ∪ {n}`. -/
def numeral : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (numeral n) (numeral n)

/-- The field of the relation coded by a real `X` through the pairing bijection `Nat.pair`. -/
def codedField (X : ZFSet.{0}) : Set ℕ :=
  {n | ∃ m, numeral (Nat.pair m n) ∈ X ∨ numeral (Nat.pair n m) ∈ X}

/-- The (strict part of the) relation coded by a real `X`, on its field. -/
def codedRel (X : ZFSet.{0}) (m n : codedField X) : Prop :=
  m ≠ n ∧ numeral (Nat.pair m n) ∈ X

/-- Lemma 2.4 of Marek and Srebrny: if `β` is a gap ordinal and `X ∈ L_β ∩ P(ω)` codes a well-ordering, then the order
type of that well-ordering is less than `β`. -/
theorem main : ∀ β : Ordinal.{0}, IsGapOrdinal β →
    ∀ X ∈ constructibleLevel β, X ⊆ ZFSet.omega →
      ∀ _ : IsWellOrder (codedField X) (codedRel X), Ordinal.type (codedRel X) < β := by sorry

end OMA.S_mo_421544_c2
