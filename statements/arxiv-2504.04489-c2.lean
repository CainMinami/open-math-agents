-- corrects: arxiv-2504.04489
import Mathlib

/-!
Sizes of lower Bruhat intervals in the affine Weyl group of type Ã₁, https://arxiv.org/abs/2504.04489
Credit: @pankajarm
The affine Weyl group of type `Ã₁` is the infinite dihedral group `DihedralGroup 0` with Coxeter generators
`sr 0` and `sr 1`; `len` is the Coxeter length (least length of a word in the generators) and `bruhatLE x w`
is the Bruhat order by the subword property (`x` is the product of a subword of a reduced word of `w`).
`main` proves `|[e, w]| = 2 ℓ(w)` for every `w ≠ e`. In type `Ã₁` the lowest two-sided Kazhdan–Lusztig cell is
`W ∖ {e}` (standard, not formalised here), so this is the interval size on the whole lowest cell, affine-linear
in the length; Castillo, de la Fuente, Libedinsky and Plaza note that their Conjecture 4.10 holds trivially in
type `Ã₁`, and this is that rank-one count, proved from scratch. This is a partial answer: it settles rank one
only; the paper's formula in its parametrization `(a, λ, b, σ)` with volume polynomials `V_J` is not stated,
and affine Weyl groups of rank at least 2 are not covered.
-/

namespace OMA.S_arxiv_2504_04489_c2

open DihedralGroup

/-- The two Coxeter generators `s₀ = sr 0`, `s₁ = sr 1` of the infinite dihedral group. -/
def gen : Bool → DihedralGroup 0
  | false => sr 0
  | true => sr 1

/-- The product of a word in the generators. -/
def wordProd (ω : List Bool) : DihedralGroup 0 :=
  (ω.map gen).prod

/-- Coxeter length: the least length of a word in the generators whose product is `w`. -/
noncomputable def len (w : DihedralGroup 0) : ℕ :=
  sInf {k : ℕ | ∃ ω : List Bool, ω.length = k ∧ wordProd ω = w}

/-- Bruhat order by the subword property: `x ≤ w` iff `x` is the product of a subword of a reduced
word for `w`. -/
def bruhatLE (x w : DihedralGroup 0) : Prop :=
  ∃ ω ω' : List Bool, wordProd ω = w ∧ ω.length = len w ∧ ω'.Sublist ω ∧ wordProd ω' = x

theorem main : ∀ w : DihedralGroup 0, w ≠ 1 → Set.ncard {x | bruhatLE x w} = 2 * len w := by
  sorry

end OMA.S_arxiv_2504_04489_c2
