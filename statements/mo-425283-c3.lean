-- corrects: mo-425283-c2
import Mathlib

/-!
# Direct combinatorial bijection for iterated composition of noncrossing partition polynomials

Source: https://mathoverflow.net/questions/425283

MathOverflow 425283 asks for a direct combinatorial proof of the self-composition identity (COMP)
for the noncrossing partition polynomials `N_n(c_1, ..., c_n)` (OEIS A134264) and the re-indexed
even-block Green function polynomials `G_hat_n(c_1, ..., c_n) = N_{2n}(0, c_1, 0, c_2, ..., c_n)`
(OEIS A338135), together with its `m`-fold iterated composition generalization corresponding to
`m`-divisible noncrossing partitions.

What was missing from `mo-425283-c2`:
1. `mo-425283-c2` only asserted the existential statement `∃ e : Composed n ≃ EvenBlocks n, ...`
   on two custom tree types. In classical logic, mere existence of a profile-doubling bijection is
   equivalent to the already-known algebraic coefficient identity (COMP) and can be proved via
   formal power series and cardinality equality without constructing any combinatorial bijection.
2. `mo-425283-c2` did not formalize actual noncrossing set partitions on `Fin n` or connect the
   bijection to the noncrossing partition polynomials `N_n`.
3. `mo-425283-c2` only addressed the `m = 2` case, omitting the `m`-fold composition
   generalization (`m ≥ 1`) also presented in MathOverflow 425283.

This edition works directly on actual noncrossing set partitions `NC n` of `Fin n`. For every
`m ≥ 1` and `n : ℕ`, it defines an explicit combinatorial map `decomposeLevel` sending each
`m`-divisible noncrossing partition `τ` of `Fin (m * n)` to an `m`-tuple of partitions of `Fin n`:
- every block of `τ` is split into consecutive `m`-tuples indexed in increasing order by their
  first elements (chunk heads, whose 0-based rank within their block is divisible by `m`);
- level `0` groups chunk heads lying in the same block of `τ`;
- level `r` (`1 ≤ r < m`) groups chunk heads having the same gap-enclosure signature at depth
  `m - r` (the set of blocks `B` of `τ` and counts `c = |{z ∈ B | z < x}|` with
  `1 ≤ c % m ≤ m - r`).

`theorem main` asserts that for all `m ≥ 1` and `n : ℕ`:
1. `decomposeLevel` maps every `m`-divisible noncrossing partition of `Fin (m * n)` to a monotone
   refinement chain `π_0 ≤ π_1 ≤ ... ≤ π_{m - 1}` of noncrossing partitions of `Fin n`;
2. `decomposeLevel` is a bijection between `DivisibleNC m n` and `NCChain m n`;
3. `decomposeLevel` scales the block-size multiset of `π_0` by `m` to recover that of `τ`;
4. the `m`-fold iterated composition identity `iterNCPoly m n c = ncPoly (m * n) ...` (which
   specializes to `(COMP)` at `m = 2`) holds for the noncrossing partition polynomials.
-/

namespace OMA.S_mo_425283_c3

/-- A set partition of `Fin n` is noncrossing if no two distinct blocks interleave. -/
def IsNoncrossing {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d →
    ∀ B₁ ∈ π.parts, ∀ B₂ ∈ π.parts,
      a ∈ B₁ → c ∈ B₁ → b ∈ B₂ → d ∈ B₂ → B₁ = B₂

/-- The type of noncrossing partitions of `Fin n`. -/
abbrev NC (n : ℕ) :=
  {π : Finpartition (Finset.univ : Finset (Fin n)) // IsNoncrossing π}

/-- The multiset of block sizes of a partition of `Fin n`. -/
def blockProfile {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) : Multiset ℕ :=
  π.parts.val.map Finset.card

/-- Noncrossing partitions of `Fin (m * n)` whose every block size is a multiple of `m`. -/
abbrev DivisibleNC (m n : ℕ) :=
  {τ : NC (m * n) // ∀ B ∈ τ.1.parts, m ∣ B.card}

/-- Refinement multichains `π_0 ≤ π_1 ≤ ... ≤ π_{m - 1}` of length `m` in `NC n`. -/
abbrev NCChain (m n : ℕ) :=
  {c : Fin m → NC n // Monotone (fun r => (c r).1)}

/-- The 0-based position of `x` within its block of `τ`. -/
noncomputable def blockRank {m n : ℕ}
    (τ : Finpartition (Finset.univ : Finset (Fin (m * n)))) (x : Fin (m * n)) : ℕ :=
  ((τ.part x).filter (· < x)).card

/-- Chunk heads of `τ`: elements whose 0-based rank within their block is divisible by `m`. -/
noncomputable def chunkHeads {m n : ℕ}
    (τ : Finpartition (Finset.univ : Finset (Fin (m * n)))) : Finset (Fin (m * n)) :=
  Finset.univ.filter (fun x => m ∣ blockRank (m := m) τ x)

/-- Gap-enclosure signature of `x` in `τ` at depth `k`: all pairs `(B, c)` where `B ∈ τ.parts`,
`c = |{z ∈ B | z < x}|`, and `1 ≤ c % m ≤ k`. -/
def gapSignature {m n : ℕ}
    (τ : Finpartition (Finset.univ : Finset (Fin (m * n)))) (k : ℕ) (x : Fin (m * n)) :
    Finset (Finset (Fin (m * n)) × ℕ) :=
  (τ.parts.image (fun B => (B, (B.filter (· < x)).card))).filter
    (fun p => 1 ≤ p.2 % m ∧ p.2 % m ≤ k)

/-- The equivalence key on `Fin n` at level `r : Fin m` induced by `τ : DivisibleNC m n`:
- at `r = 0`, the block of `τ` containing the `i`-th chunk head;
- at `r > 0`, the gap-enclosure signature at depth `m - r` of the `i`-th chunk head. -/
noncomputable def decomposeKey {m n : ℕ} (τ : DivisibleNC m n) (r : Fin m) (i : Fin n) :
    Option (Sum (Finset (Fin (m * n))) (Finset (Finset (Fin (m * n)) × ℕ))) :=
  ((chunkHeads (m := m) τ.1.1).sort (· ≤ ·))[i.val]?.map fun x =>
    if r.val = 0 then Sum.inl (τ.1.1.part x)
    else Sum.inr (gapSignature (m := m) τ.1.1 (m - r.val) x)

/-- The explicit combinatorial map sending `τ : DivisibleNC m n` to an `m`-tuple of partitions
of `Fin n`, formed by grouping indices with equal `decomposeKey`. -/
noncomputable def decomposeLevel {m n : ℕ} (τ : DivisibleNC m n) (r : Fin m) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker (decomposeKey τ r))

/-- The noncrossing partition polynomial `N_n(c)` (OEIS A134264) evaluated at weights `c`. -/
noncomputable def ncPoly (n : ℕ) (c : ℕ → MvPolynomial ℕ ℤ) : MvPolynomial ℕ ℤ := by
  classical
  exact ∑ π : NC n, ∏ B ∈ π.1.parts, c B.card

/-- The `m`-fold iterated composition `N_n^{(m)}(c)` of the noncrossing partition polynomials,
with `iterNCPoly 0 n c = c n` and `iterNCPoly (m + 1) n c = ncPoly n (fun k => iterNCPoly m k c)`. -/
noncomputable def iterNCPoly : ℕ → ℕ → (ℕ → MvPolynomial ℕ ℤ) → MvPolynomial ℕ ℤ
  | 0, n, c => c n
  | m + 1, n, c => ncPoly n (fun k => iterNCPoly m k c)

/-- Explicit combinatorial bijection between `m`-divisible noncrossing partitions of `Fin (m * n)`
and `m`-chains in `NC n`, scaling block sizes by `m`, together with the `m`-fold iterated
composition identity for noncrossing partition polynomials (specializing to `(COMP)` at `m = 2`). -/
theorem main :
    ∀ m : ℕ, ∀ hm : 0 < m, ∀ n : ℕ,
      (∀ τ : DivisibleNC m n,
        (∀ r : Fin m, IsNoncrossing (decomposeLevel τ r)) ∧
        Monotone (decomposeLevel τ)) ∧
      Function.Injective (decomposeLevel (m := m) (n := n)) ∧
      (∀ c : NCChain m n, ∃ τ : DivisibleNC m n,
        ∀ r : Fin m, decomposeLevel τ r = (c.1 r).1) ∧
      (∀ τ : DivisibleNC m n,
        blockProfile τ.1.1 = (blockProfile (decomposeLevel τ ⟨0, hm⟩)).map (m * ·)) ∧
      (let c : ℕ → MvPolynomial ℕ ℤ := MvPolynomial.X
       iterNCPoly m n c =
         ncPoly (m * n) (fun k => if m ∣ k then c (k / m) else 0)) := by
  sorry

end OMA.S_mo_425283_c3
