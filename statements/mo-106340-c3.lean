-- corrects: mo-106340-c2
import Mathlib

/-!
# Finding a lattice vector with entries of low height

Source: https://mathoverflow.net/questions/106340

Given a rational lattice `L ⊆ ℚ^n` presented by a basis matrix `B`, the height of a vector
`v = (v_1, ..., v_n)` is `ht(v) = ∑ i, max(|p_i|, q_i)` where `v_i = p_i / q_i` in lowest
terms. The question asks whether there is an algorithm (a systematic way) that, given a basis
of `L`, returns a nonzero element of `L` of low or minimum height.

The previous edition `mo-106340-c2` proved only finiteness of bounded-height sets and existence
of a minimum-height nonzero vector without specifying an algorithm or addressing computational
complexity; the earlier edition `mo-106340` gave only the brute-force finite search. This
edition reuses the `height`, `inLattice`, and bounded-height enumeration setup from `mo-106340`
and `mo-106340-c2`, and resolves both the algorithmic and complexity-theoretic aspects of the
question:

1. **Computable exact algorithm**: `minHeightVector B` is an explicit computable algorithm
   returning a minimum-height nonzero vector in `L(B)` for every positive-rank rational lattice
   basis `B`, and `minHeightVectors B` returns the nonempty finite set of all exact minimizers.
2. **Strong NP-hardness of exact minimization**: for every 3-CNF formula `Φ` with `m` variables
   and `c` clauses, `satBasis Φ` is an explicit full-rank `(1 + m + c) × (1 + m + c)` integer
   basis matrix with entries in `{-3, ..., 4}` such that every vector in `ℚ^(1 + m + c)` has
   height at least `1 + m + c`, and `L(satBasis Φ)` contains a nonzero vector of height
   `1 + m + c` if and only if `Φ` is satisfiable.
3. **Factoring barrier to low-height approximation**: for every integer `N ≥ 2`, `factorBasis N`
   is an explicit full-rank `2 × 2` rational basis matrix whose first basis vector has height
   `N + 1`, whose lattice achieves height `d + N / d` for every positive divisor `d ∣ N` (and
   no smaller height), and in which every nonzero vector of height strictly less than `N + 1`
   immediately yields a nontrivial divisor `gcd(|v_1|, N)` of `N`; such a vector exists if and
   only if `N` is composite. Thus even in dimension 2, beating the basis height (or
   approximating minimum height within `o(√N)` on balanced semiprimes) is at least as hard as
   integer factorization.
-/

namespace OMA.S_mo_106340_c3

open Matrix
open scoped BigOperators

/-- Naive height `ht(v) = ∑ i, max(|p_i|, q_i)` for `v_i = p_i / q_i` in lowest terms. -/
def height {n : ℕ} (v : Fin n → ℚ) : ℕ :=
  ∑ i, max (v i).num.natAbs (v i).den

/-- Membership in the lattice `L(B) = B ℤ^r ⊆ ℚ^n`. -/
def inLattice {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℚ) (v : Fin n → ℚ) : Prop :=
  ∃ z : Fin r → ℤ, B *ᵥ (fun i => (z i : ℚ)) = v

/-- Computable list of all rationals of height at most `H`. -/
def boundedRationalsList (H : ℕ) : List ℚ :=
  (List.range (2 * H + 1)).flatMap fun a =>
    (List.range H).map fun d => ((a : ℚ) - H) / (d + 1)

/-- Computable list of all `n`-tuples drawn from a list `qs`. -/
def allVectors : (n : ℕ) → List ℚ → List (Fin n → ℚ)
  | 0, _ => [Fin.elim0]
  | n + 1, qs =>
      qs.flatMap fun q =>
        (allVectors n qs).map fun v => Fin.cons q v

/-- Left inverse `(Bᵀ B)⁻¹ Bᵀ` for a full-column-rank rational basis matrix `B`. -/
def coordinateMap {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℚ) :
    Matrix (Fin r) (Fin n) ℚ :=
  let G := Bᵀ * B
  (G.det⁻¹ • G.adjugate) * Bᵀ

/-- Computable list of all nonzero lattice vectors of height at most `ht(B e_0)`. -/
def candidateList {n r : ℕ} (B : Matrix (Fin n) (Fin (r + 1)) ℚ) :
    List (Fin n → ℚ) :=
  let H := height (B *ᵥ Pi.single 0 1)
  let C := coordinateMap B
  (allVectors n (boundedRationalsList H)).filter
    (fun v => decide (v ≠ 0 ∧ B *ᵥ (C *ᵥ v) = v ∧ ∀ i, ((C *ᵥ v) i).den = 1))

/-- Computable algorithm returning a single nonzero lattice vector of minimum height. -/
def minHeightVector {n r : ℕ} (B : Matrix (Fin n) (Fin (r + 1)) ℚ) :
    Fin n → ℚ :=
  let b := B *ᵥ Pi.single 0 1
  (candidateList B).foldl (fun best v => if height v < height best then v else best) b

/-- Computable finite set of all nonzero lattice vectors of minimum height. -/
def minHeightVectors {n r : ℕ} (B : Matrix (Fin n) (Fin (r + 1)) ℚ) :
    Finset (Fin n → ℚ) :=
  let hmin := height (minHeightVector B)
  (candidateList B).toFinset.filter (fun v => height v = hmin)

/-- Satisfiability of a 3-CNF formula `Φ` with `m` variables and `c` clauses, where each
literal `(v, pos)` represents `x_v` when `pos = true` and `¬x_v` when `pos = false`. -/
def sat3Satisfiable {m c : ℕ} (Φ : Fin c → Fin 3 → Fin m × Bool) : Prop :=
  ∃ α : Fin m → Bool, ∀ k : Fin c, ∃ j : Fin 3, α (Φ k j).1 = (Φ k j).2

/-- Full-rank `(1 + m + c) × (1 + m + c)` integer basis matrix encoding a 3-CNF formula `Φ`. -/
def satBasis {m c : ℕ} (Φ : Fin c → Fin 3 → Fin m × Bool) :
    Matrix (Fin (1 + m + c)) (Fin (1 + m + c)) ℚ :=
  fun r s =>
    if r.val = 0 then
      if s.val = 0 then 1 else 0
    else if hrm : r.val < 1 + m then
      if s.val = 0 then -1
      else if s.val = r.val then 2
      else 0
    else
      let k : Fin c := ⟨r.val - (1 + m), by have := r.isLt; omega⟩
      if s.val = 0 then
        -2 + ∑ j : Fin 3, if (Φ k j).2 then (0 : ℚ) else 1
      else if s.val < 1 + m then
        ∑ j : Fin 3,
          if (Φ k j).1.val + 1 = s.val then
            if (Φ k j).2 then (1 : ℚ) else -1
          else 0
      else if s.val = r.val then 4
      else 0

/-- Full-rank `2 × 2` rational basis matrix `[[1/N, N + 1], [1, 0]]` encoding factoring of `N`. -/
def factorBasis (N : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(1 : ℚ) / (N : ℚ), (N : ℚ) + 1; (1 : ℚ), 0]

theorem main :
    (∀ (n r : ℕ) (B : Matrix (Fin n) (Fin (r + 1)) ℚ),
      Function.Injective B.mulVec →
        minHeightVector B ∈ minHeightVectors B ∧
        ∀ v, v ∈ minHeightVectors B ↔
          v ≠ 0 ∧ inLattice B v ∧
            ∀ w, w ≠ 0 → inLattice B w → height v ≤ height w) ∧
    (∀ (m c : ℕ) (Φ : Fin c → Fin 3 → Fin m × Bool),
      Function.Injective (satBasis Φ).mulVec ∧
      (∀ r s, ((satBasis Φ) r s).den = 1 ∧ ((satBasis Φ) r s).num.natAbs ≤ 4) ∧
      (∀ v : Fin (1 + m + c) → ℚ, 1 + m + c ≤ height v) ∧
      ((∃ v, v ≠ 0 ∧ inLattice (satBasis Φ) v ∧ height v = 1 + m + c) ↔
        sat3Satisfiable Φ)) ∧
    (∀ N : ℕ, 2 ≤ N →
      Function.Injective (factorBasis N).mulVec ∧
      height (factorBasis N *ᵥ Pi.single 0 1) = N + 1 ∧
      (∀ d : ℕ, 1 ≤ d → d ∣ N →
        ∃ v, v ≠ 0 ∧ inLattice (factorBasis N) v ∧ height v = d + N / d) ∧
      (∀ v, v ≠ 0 → inLattice (factorBasis N) v →
        let g := Nat.gcd (v 1).num.natAbs N
        1 ≤ g ∧ g ∣ N ∧ g + N / g ≤ height v) ∧
      (∀ v, v ≠ 0 → inLattice (factorBasis N) v → height v < N + 1 →
        let g := Nat.gcd (v 1).num.natAbs N
        1 < g ∧ g < N ∧ g ∣ N) ∧
      ((∃ v, v ≠ 0 ∧ inLattice (factorBasis N) v ∧ height v < N + 1) ↔
        ¬ Nat.Prime N)) := by
  sorry

end OMA.S_mo_106340_c3
