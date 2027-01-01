-- corrects: mo-467091
import Mathlib

/-!
# Deriving the Chevalley-Solomon formula from the Weyl denominator formula

Source: https://mathoverflow.net/questions/467091
MathOverflow 467091 (score 8, 0 answers, 5 comments) asks whether the
Chevalley-Solomon formula for a finite root system `Φ` with Weyl group `W`,
positive roots `Φ_+`, and exponents `d_1, ..., d_r`,
`∑_{w ∈ W} q^{ℓ(w)} = ∏_{α ∈ Φ_+} (1 - q^{ht(α) + 1}) / (1 - q^{ht(α)}) = ∏_i (1 + q + ... + q^{d_i})`,
can be derived from the Weyl character formula or a variant of it. In the
comments, Sam Hopkins asks whether it is the `q`-Weyl dimension formula for
the irreducible representation `V_ρ`, and later notes that `dim V_ρ` exceeds
`|W|`.

The parent statement `mo-467091` (flagged on 2026-12-13, PR #210457) only
verified the `A₂` inversion counts `(1, 2, 2, 1)` on `Fin 3 → Fin 3` by
`decide`, without formalizing the general formula or its connection to the
Weyl denominator / character formula.

This corrected edition preserves the parent `inversions` definition and `A₂`
inversion counts verbatim, and states:
1. **Parent `A₂` inversion counts verbatim** on `Fin 3 → Fin 3`.
2. **Type `A_{n-1}` (`n ≥ 1`) Macdonald-Weyl-denominator identity** over any
   field `K` of characteristic `0` (and in fact any commutative ring; stated
   here over `Field K` with `CharZero K`):
   `∑_{w ∈ S_n} sgn(w) ∏_{i < j} (x_{w i} - q x_{w j}) = (∑_{w ∈ S_n} q^{inv(w)}) ∏_{i < j} (x_i - x_j)`.
   At `q = 0` this is the Weyl denominator (Vandermonde) identity, and
   specializing `x_i = q^i` kills every `w ≠ 1` term (stated explicitly as a
   separate conjunct), yielding the Chevalley-Solomon height product directly.
3. **Type `A_{n-1}` (`n ≥ 1`) Chevalley-Solomon formula in `ℤ[X]`**:
   `(∑_{w ∈ S_n} X^{inv(w)}) ∏_{i < j} (1 - X^{j - i}) = ∏_{i < j} (1 - X^{j - i + 1})`
   and `∑_{w ∈ S_n} X^{inv(w)} = ∏_{i = 1}^{n - 1} ∑_{k = 0}^i X^k`.
4. **Type `B_n` (`n ≥ 1`, same Weyl group as `C_n`) symmetric
   Macdonald-Weyl-denominator identity** (for all `z : Fin n → K` with
   `∀ i, z i ≠ 0` and `q : K`), vanishing of all `w ≠ 1` terms under the
   principal specialization `z_i = m^{n - i}`, `q = m^{-2}` (`m ≥ 2`), and the
   **Chevalley-Solomon formula in `ℤ[X]`** with exponents `1, 3, ..., 2n - 1`.
5. **Type `D_n` (`n ≥ 2`) symmetric Macdonald-Weyl-denominator identity** (for
   all `z : Fin n → K` with `∀ i, z i ≠ 0` and `q : K`), vanishing of all
   `w ≠ 1` terms under `z_i = m^{n - 1 - i}`, `q = m^{-2}` (`m ≥ 2`), and the
   **Chevalley-Solomon formula in `ℤ[X]`** with exponents `1, 3, ..., 2n - 3, n - 1`.
6. **Comparison with the `q`-Weyl dimension formula for `V_ρ` in type `A_{n-1}`**
   (addressing Sam Hopkins's comment):
   `(∏_{i < j} (1 + X^{j - i})) ∏_{i < j} (1 - X^{j - i}) = ∏_{i < j} (1 - X^{2(j - i)})`,
   whose value at `X = 1` is `2^{n(n-1)/2}`, strictly exceeding `|S_n| = n!`
   for all `n ≥ 3`.

Not covered: a classification-free proof covering the exceptional finite root
systems `E₆, E₇, E₈, F₄, G₂`, the general Weyl character formula for arbitrary
dominant weights `λ`, and Lusztig's `q`-analog of weight multiplicity.

Formalization: parent statement AI-generated with Codex, submitted by @Genbox.
Credit: @Genbox (Codex), @yhay81
-/

open scoped BigOperators
open Polynomial

namespace OMA.S_mo_467091_c2

/-- Parent `inversions` on `Fin 3 → Fin 3` verbatim. -/
def inversions (p : Fin 3 → Fin 3) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun ij => ij.1 < ij.2 ∧ p ij.2 < p ij.1)).card

/-- Inversion count (Coxeter length) of a permutation `w ∈ S_n`. -/
def invPerm {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1)).card

/-- Strictly increasing index pairs `(i, j)` with `i < j` in `Fin n`. -/
def pairsLt (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin n × Fin n => ij.1 < ij.2)

/-- Action of a signed permutation `(p, s)` on a root vector `v : Fin n → ℤ`:
coordinate `i` is sent to coordinate `p i`, negated when `s i = true`. -/
def signedAct {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) (v : Fin n → ℤ) : Fin n → ℤ :=
  fun k => if w.2 (w.1.symm k) then -v (w.1.symm k) else v (w.1.symm k)

/-- Standard basis vector `e_i : Fin n → ℤ`. -/
def stdE {n : ℕ} (i : Fin n) : Fin n → ℤ :=
  fun k => if k = i then 1 else 0

/-- Positive roots of type `B_n`: `e_i`, `e_i - e_j`, and `e_i + e_j` (`i < j`). -/
def posRootsB (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ.image (fun i : Fin n => stdE i)) ∪
  ((pairsLt n).image (fun ij => fun k => stdE ij.1 k - stdE ij.2 k)) ∪
  ((pairsLt n).image (fun ij => fun k => stdE ij.1 k + stdE ij.2 k))

/-- Positive roots of type `D_n`: `e_i - e_j` and `e_i + e_j` (`i < j`). -/
def posRootsD (n : ℕ) : Finset (Fin n → ℤ) :=
  ((pairsLt n).image (fun ij => fun k => stdE ij.1 k - stdE ij.2 k)) ∪
  ((pairsLt n).image (fun ij => fun k => stdE ij.1 k + stdE ij.2 k))

/-- Height of a root in type `B_n` (with simple roots `e_0 - e_1, ..., e_{n-2} - e_{n-1}, e_{n-1}`). -/
def htB {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  (∑ i : Fin n, ((n - i.val : ℕ) : ℤ) * v i).toNat

/-- Height of a root in type `D_n` (with simple roots `e_0 - e_1, ..., e_{n-2} - e_{n-1}, e_{n-2} + e_{n-1}`). -/
def htD {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  (∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℤ) * v i).toNat

/-- Coxeter length of a signed permutation in `B_n`. -/
def lengthB {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) : ℕ :=
  ((posRootsB n).filter (fun α => signedAct w α ∉ posRootsB n)).card

/-- Sign of a signed permutation in `B_n`. -/
def signB {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) : ℤ :=
  Equiv.Perm.sign w.1 * (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card

/-- The even signed permutation group `W(D_n)`. -/
def weylD (n : ℕ) : Finset (Equiv.Perm (Fin n) × (Fin n → Bool)) :=
  Finset.univ.filter (fun w => Even (Finset.univ.filter (fun i : Fin n => w.2 i = true)).card)

/-- Coxeter length of an even signed permutation in `D_n`. -/
def lengthD {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) : ℕ :=
  ((posRootsD n).filter (fun α => signedAct w α ∉ posRootsD n)).card

/-- Sign of an even signed permutation in `D_n`. -/
def signD {n : ℕ} (w : Equiv.Perm (Fin n) × (Fin n → Bool)) : ℤ :=
  Equiv.Perm.sign w.1

/-- Character evaluation `e^v` at `z : Fin n → K`. -/
def evalRoot {K : Type*} [Field K] {n : ℕ} (z : Fin n → K) (v : Fin n → ℤ) : K :=
  ∏ i : Fin n, (z i) ^ (v i)

/-- The Poincaré polynomial `∑_{w ∈ S_n} X^{inv(w)}` in `ℤ[X]`. -/
noncomputable def poincareA (n : ℕ) : Polynomial ℤ :=
  ∑ w : Equiv.Perm (Fin n), X ^ invPerm w

/-- The Poincaré polynomial `∑_{w ∈ W(B_n)} X^{ℓ_B(w)}` in `ℤ[X]`. -/
noncomputable def poincareB (n : ℕ) : Polynomial ℤ :=
  ∑ w : Equiv.Perm (Fin n) × (Fin n → Bool), X ^ lengthB w

/-- The Poincaré polynomial `∑_{w ∈ W(D_n)} X^{ℓ_D(w)}` in `ℤ[X]`. -/
noncomputable def poincareD (n : ℕ) : Polynomial ℤ :=
  ∑ w ∈ weylD n, X ^ lengthD w

/-- The `q`-integer `1 + X + ... + X^d` in `ℤ[X]`. -/
noncomputable def qInt (d : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (d + 1), X ^ k

theorem main :
    (∀ k : Fin 4,
      ((Finset.univ : Finset (Fin 3 → Fin 3)).filter
        (fun p => Function.Injective p ∧ inversions p = k.val)).card =
          if k.val = 0 ∨ k.val = 3 then 1 else 2) ∧
    (∀ (n : ℕ) (K : Type) [Field K] [CharZero K] (q : K) (x : Fin n → K),
      1 ≤ n →
      (∑ w : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign w : ℤ) : K) * ∏ ij ∈ pairsLt n, (x (w ij.1) - q * x (w ij.2))) =
        (∑ w : Equiv.Perm (Fin n), q ^ invPerm w) * ∏ ij ∈ pairsLt n, (x ij.1 - x ij.2)) ∧
    (∀ (n : ℕ) (K : Type) [Field K] [CharZero K] (q : K) (w : Equiv.Perm (Fin n)),
      1 ≤ n → q ≠ 0 → w ≠ 1 →
      (∏ ij ∈ pairsLt n, (q ^ (w ij.1).val - q * q ^ (w ij.2).val)) = 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      poincareA n * (∏ ij ∈ pairsLt n, (1 - X ^ (ij.2.val - ij.1.val))) =
        ∏ ij ∈ pairsLt n, (1 - X ^ (ij.2.val - ij.1.val + 1)) ∧
      poincareA n = ∏ i ∈ Finset.Ico 1 n, qInt i) ∧
    (∀ (n : ℕ) (K : Type) [Field K] [CharZero K] (q : K) (z : Fin n → K),
      1 ≤ n → (∀ i : Fin n, z i ≠ 0) →
      (∑ w : Equiv.Perm (Fin n) × (Fin n → Bool),
          (signB w : K) * ∏ α ∈ posRootsB n,
            (evalRoot z (signedAct w α) - q * (evalRoot z (signedAct w α))⁻¹)) =
        (∑ w : Equiv.Perm (Fin n) × (Fin n → Bool), q ^ lengthB w) *
          ∏ α ∈ posRootsB n, (evalRoot z α - (evalRoot z α)⁻¹)) ∧
    (∀ (n m : ℕ) (w : Equiv.Perm (Fin n) × (Fin n → Bool)),
      1 ≤ n → 2 ≤ m → w ≠ (1, fun _ => false) →
      (∏ α ∈ posRootsB n,
        (evalRoot (fun i : Fin n => (m : ℚ) ^ (n - i.val)) (signedAct w α) -
          ((m : ℚ) ^ 2)⁻¹ *
            (evalRoot (fun i : Fin n => (m : ℚ) ^ (n - i.val)) (signedAct w α))⁻¹)) = 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      poincareB n * (∏ α ∈ posRootsB n, (1 - X ^ htB α)) =
        ∏ α ∈ posRootsB n, (1 - X ^ (htB α + 1)) ∧
      poincareB n = ∏ i ∈ Finset.Icc 1 n, qInt (2 * i - 1)) ∧
    (∀ (n : ℕ) (K : Type) [Field K] [CharZero K] (q : K) (z : Fin n → K),
      2 ≤ n → (∀ i : Fin n, z i ≠ 0) →
      (∑ w ∈ weylD n,
          (signD w : K) * ∏ α ∈ posRootsD n,
            (evalRoot z (signedAct w α) - q * (evalRoot z (signedAct w α))⁻¹)) =
        (∑ w ∈ weylD n, q ^ lengthD w) *
          ∏ α ∈ posRootsD n, (evalRoot z α - (evalRoot z α)⁻¹)) ∧
    (∀ (n m : ℕ) (w : Equiv.Perm (Fin n) × (Fin n → Bool)),
      2 ≤ n → 2 ≤ m → w ∈ weylD n → w ≠ (1, fun _ => false) →
      (∏ α ∈ posRootsD n,
        (evalRoot (fun i : Fin n => (m : ℚ) ^ (n - 1 - i.val)) (signedAct w α) -
          ((m : ℚ) ^ 2)⁻¹ *
            (evalRoot (fun i : Fin n => (m : ℚ) ^ (n - 1 - i.val)) (signedAct w α))⁻¹)) = 0) ∧
    (∀ n : ℕ, 2 ≤ n →
      poincareD n * (∏ α ∈ posRootsD n, (1 - X ^ htD α)) =
        ∏ α ∈ posRootsD n, (1 - X ^ (htD α + 1)) ∧
      poincareD n = qInt (n - 1) * ∏ i ∈ Finset.Icc 1 (n - 1), qInt (2 * i - 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∏ ij ∈ pairsLt n, (1 + (X : Polynomial ℤ) ^ (ij.2.val - ij.1.val))) *
          (∏ ij ∈ pairsLt n, (1 - (X : Polynomial ℤ) ^ (ij.2.val - ij.1.val))) =
        ∏ ij ∈ pairsLt n, (1 - (X : Polynomial ℤ) ^ (2 * (ij.2.val - ij.1.val))) ∧
      (3 ≤ n → Nat.factorial n < 2 ^ (n * (n - 1) / 2))) := by
  sorry

end OMA.S_mo_467091_c2
