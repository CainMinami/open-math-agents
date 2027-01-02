-- corrects: arxiv-1803.02492
import Mathlib

/-!
# Half-disk quadrilateral bijection and counting in `P_{2n+2}` (Proposition 4.11, Corollary 4.12)

Source: Melissa Sherman-Bennett, *Combinatorics of `X`-variables in finite type cluster
algebras*, https://arxiv.org/abs/1803.02492, Definition 4.10 (`\label{defn:halfdisk}`),
Proposition 4.11 (unlabeled, Section 4), Corollary 4.12 (unlabeled, Section 4), and the
type-`C_n` column of Proposition 4.7 (`\label{quadnumber}`).

Credit: @yhay81 (corrected edition; parent statement named no author)

What was wrong with the former edition: the parent formalized only the counting corollary
(Corollary 4.12) and omitted the main structural bijection `α : Q₁ → Q₂` of Proposition 4.11
(and the resulting type-`C_n` quadrilateral count of Proposition 4.7).

This edition states:
1. **Proposition 4.11**: the vertex-flipping map `α : Q₁ → Q₂` sending a quadrilateral
   `(a, b, c, d) ∈ Q₁` (listed clockwise starting from its unique vertex `a` with
   `q ⊆ halfDisk n a`) to `(a, c, d, b')` (where `b' = b + n + 1`) is a bijection from `Q₁`
   onto `Q₂ = (Q \ Q₁) \ {antipodal pairs}`.
2. **Corollary 4.12**: `2 * |Q₁| = binom(2n+2, 4) - binom(n+1, 2)`.
3. **Proposition 4.7** (type `C_n` count): the number of `G`-orbits of centrally symmetric
   quadrilaterals `|Q₁| / 2 + binom(n+1, 2)` satisfies
   `3 * (|Q₁| + 2 * binom(n+1, 2)) = n * (n + 1) * (n^2 + 2)`
   (equivalently `q(P_{2n+2}^G) = (1/6) n (n + 1) (n^2 + 2)`).

Conventions:
* Vertices `1, ..., 2n+2` (clockwise) are `ZMod (2 * n + 2)`, with antipode `x' = x + (n + 1)`.
* `halfDisk n i = {x | (x - i).val ≤ n + 1}` is the closed `δ_i`-half-disk running clockwise
  from `i` to `i'`.
* `Q` is `Finset.univ.powersetCard 4`, `Q₁` are those contained in some `halfDisk n i`,
  `antipodalQuads` are `{i, i', j, j'}` (two distinct antipodal pairs), and
  `Q₂ = (Q \ Q₁) \ antipodalQuads`.
* Stated for all `n : ℕ` (for `n = 0` and `n = 1`, `Q₁ = Q₂ = ∅` and all identities still hold).

Not covered: the cluster-algebra bijection of Theorem 1.1 (`\label{quadbijection}`),
Corollary 1.2 (`\label{expairbijection}`), Propositions 4.8–4.9 (types `D_n` and `B_n`),
and Conjecture 6.1 (arbitrary marked surfaces).
-/

namespace OMA.S_arxiv_1803_02492_c2

instance instNeZero (n : ℕ) : NeZero (2 * n + 2) := ⟨by omega⟩

/-- The antipode `i' = i + (n + 1)` on the vertices `ZMod (2n + 2)` of `P_{2n+2}`. -/
def antipode (n : ℕ) (i : ZMod (2 * n + 2)) : ZMod (2 * n + 2) :=
  i + ((n + 1 : ℕ) : ZMod (2 * n + 2))

/-- The closed `δ_i`-half-disk running clockwise from `i` to `i' = i + (n + 1)`. -/
def halfDisk (n : ℕ) (i : ZMod (2 * n + 2)) : Finset (ZMod (2 * n + 2)) :=
  Finset.univ.filter fun x => (x - i).val ≤ n + 1

/-- `Q`: all quadrilaterals (4-element subsets of vertices) of `P_{2n+2}`. -/
def Q (n : ℕ) : Finset (Finset (ZMod (2 * n + 2))) :=
  Finset.univ.powersetCard 4

/-- `Q₁`: quadrilaterals contained in some closed `δ_i`-half-disk. -/
def Q₁ (n : ℕ) : Finset (Finset (ZMod (2 * n + 2))) :=
  (Q n).filter fun S => ∃ i, S ⊆ halfDisk n i

/-- Quadrilaterals `{i, i', j, j'}` consisting of two distinct antipodal pairs. -/
def antipodalQuads (n : ℕ) : Finset (Finset (ZMod (2 * n + 2))) :=
  (Q n).filter fun S => ∀ x ∈ S, antipode n x ∈ S

/-- `Q₂`: quadrilaterals in `Q \ Q₁` that are not formed from two antipodal pairs. -/
def Q₂ (n : ℕ) : Finset (Finset (ZMod (2 * n + 2))) :=
  ((Q n) \ (Q₁ n)) \ (antipodalQuads n)

/-- Flip a vertex `x` to its antipode `x'` inside a quadrilateral `S`. -/
def flipVertex (n : ℕ) (S : Finset (ZMod (2 * n + 2))) (x : ZMod (2 * n + 2)) :
    Finset (ZMod (2 * n + 2)) :=
  insert (antipode n x) (S.erase x)

/-- `b` is the second vertex in the clockwise ordering `(a, b, c, d)` of `S ∈ Q₁`, where `a`
is the unique vertex of `S` with `S ⊆ halfDisk n a`. -/
def IsSecondVertex (n : ℕ) (S : Finset (ZMod (2 * n + 2))) (b : ZMod (2 * n + 2)) : Prop :=
  ∃ a ∈ S, S ⊆ halfDisk n a ∧ b ∈ S ∧ b ≠ a ∧
    ((S.filter fun x => (x - a).val < (b - a).val).card = 1)

/-- Proposition 4.11, Corollary 4.12, and the type-`C_n` count of Proposition 4.7 of
arXiv:1803.02492. -/
theorem main :
    ∀ n : ℕ,
      (∃ α : Finset (ZMod (2 * n + 2)) → Finset (ZMod (2 * n + 2)),
        (∀ S ∈ Q₁ n, ∃ b, IsSecondVertex n S b ∧ α S = flipVertex n S b) ∧
        (∀ S ∈ Q₁ n, α S ∈ Q₂ n) ∧
        (∀ S₁ ∈ Q₁ n, ∀ S₂ ∈ Q₁ n, α S₁ = α S₂ → S₁ = S₂) ∧
        (∀ T ∈ Q₂ n, ∃ S ∈ Q₁ n, α S = T)) ∧
      2 * (Q₁ n).card = (2 * n + 2).choose 4 - (n + 1).choose 2 ∧
      3 * ((Q₁ n).card + 2 * (n + 1).choose 2) = n * (n + 1) * (n ^ 2 + 2) := by
  sorry

end OMA.S_arxiv_1803_02492_c2
