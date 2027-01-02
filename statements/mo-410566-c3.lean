-- corrects: mo-410566-c2
import Mathlib

/-!
# Matrix-free linear solve for nullspace (Krylov minimal-polynomial method)

Source: https://mathoverflow.net/questions/410566

This statement corrects `mo-410566-c2`. Whereas `mo-410566-c2` dropped the Krylov-type
requirement from the source question and ran exact Gaussian elimination from all `n` standard
basis vectors simultaneously, we formalize a genuine matrix-free Krylov-subspace
(Wiedemann minimal-polynomial) algorithm over any field `K` with decidable equality.

Given only a black-box matrix-vector product `mv : Vec K n → Vec K n` (no access to matrix
entries, transpose products, symmetry, positive-definiteness, or rank) and a single starting
vector `v₀`, `krylovNull mv v₀` iterates `mv` along the Krylov orbit `v₀, mv v₀, mv (mv v₀), ...`
for at most `n` evaluations, maintaining an incremental pivot-reduced basis of the Krylov
subspace together with each basis vector's constant term and preimage component. At the first
linear dependence `p(A) v₀ = 0` (the minimal annihilating polynomial of `v₀` under `A`), if
`p(0) = 0` then `p(X) = X * q(X)` and the algorithm outputs `x = q(A) v₀`, a nonzero vector in
`krylovSubspace A v₀ ∩ ker A`; if `p(0) ≠ 0` then `krylovSubspace A v₀ ∩ ker A = {0}` and it
outputs `0`.

`main` proves for every field `K` with decidable equality, every `n : ℕ`, and every linear
endomorphism `A : Vec K n →ₗ[K] Vec K n`:
1. Single-seed Krylov optimality and Fitting characterization: for every seed `v₀`,
   `x := krylovNull (fun v => A v) v₀` satisfies `A x = 0`, `x ∈ krylovSubspace A v₀`,
   `x ≠ 0 ↔ ∃ y ∈ krylovSubspace A v₀, y ≠ 0 ∧ A y = 0`, and
   `x ≠ 0 ↔ v₀ ∉ LinearMap.range (A ^ n)`.
2. Genericity of single-seed Krylov: whenever `A` has a nontrivial nullspace, the set of
   failing seeds `LinearMap.range (A ^ n)` is a proper subspace (`≠ ⊤`).
3. Deterministic multi-seed Krylov restart: for any spanning list of seeds `seeds`,
   `krylovSolveSeeds (fun v => A v) seeds` returns the first nonzero single-seed Krylov output
   (or `0`), which always lies in `ker A`, is nonzero iff `ker A` is nontrivial, and whenever
   nonzero lies in `krylovSubspace A v` for some `v ∈ seeds`.
4. Specializing to the standard coordinate seeds yields `solve (fun v => A v)` with
   `A x = 0 ∧ (x ≠ 0 ↔ ∃ y, y ≠ 0 ∧ A y = 0)`, strictly strengthening `mo-410566-c2`.
-/

namespace OMA.S_mo_410566_c3

abbrev Vec (K : Type) (n : ℕ) := Fin n → K

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

/-- Return the first coordinate index where `v` is nonzero, or `none` if `v = 0`. -/
def findPivot (v : Vec K n) : List (Fin n) → Option (Fin n)
  | [] => none
  | i :: is => if v i = 0 then findPivot v is else some i

/-- Reduce a Krylov state `(r, c0, z)` against the accumulated pivot basis (oldest entry first).
Each basis entry `(p, w, c, zb)` satisfies `w = c • v₀ + A zb` and `w p = 1`, with zeros at all
earlier pivots; reduction preserves `r = c0 • v₀ + A z` and clears all stored pivot coordinates. -/
def reduce (state : Vec K n × K × Vec K n) :
    List (Fin n × Vec K n × K × Vec K n) → Vec K n × K × Vec K n
  | [] => state
  | (p, w, c, zb) :: rest =>
      let (r, c0, z) := reduce state rest
      let a := r p
      (r - a • w, c0 - a * c, z - a • zb)

/-- Iterate along the Krylov orbit using at most `fuel` further evaluations of `mv`. -/
def krylovLoop (mv : Vec K n → Vec K n) :
    ℕ → Vec K n → Vec K n → List (Fin n × Vec K n × K × Vec K n) → Vec K n
  | 0, prev, curr, basis =>
      let (_, c0, z) := reduce (curr, 0, prev) basis
      if c0 = 0 then z else 0
  | fuel + 1, prev, curr, basis =>
      let (r, c0, z) := reduce (curr, 0, prev) basis
      match findPivot r (List.finRange n) with
      | none => if c0 = 0 then z else 0
      | some p =>
          let s := (r p)⁻¹
          krylovLoop mv fuel curr (mv curr) ((p, s • r, s * c0, s • z) :: basis)

/-- Single-seed matrix-free Krylov minimal-polynomial nullspace extractor.
Evaluates `mv` only along the Krylov orbit `v₀, mv v₀, ...` at most `n` times. -/
def krylovNull (mv : Vec K n → Vec K n) (v₀ : Vec K n) : Vec K n :=
  match findPivot v₀ (List.finRange n) with
  | none => 0
  | some p =>
      let s := (v₀ p)⁻¹
      krylovLoop mv (n - 1) v₀ (mv v₀) [(p, s • v₀, s, 0)]

/-- Multi-seed Krylov restart: run `krylovNull` on each seed in order and return the first nonzero
nullspace vector, or `0` if none is found. -/
def krylovSolveSeeds (mv : Vec K n → Vec K n) : List (Vec K n) → Vec K n
  | [] => 0
  | v :: vs =>
      let x := krylovNull mv v
      if x = 0 then krylovSolveSeeds mv vs else x

/-- Deterministic Krylov solver restarting over the standard coordinate seeds. -/
def solve (mv : Vec K n → Vec K n) : Vec K n :=
  krylovSolveSeeds mv ((List.finRange n).map fun i => (Pi.single i (1 : K) : Vec K n))

/-- The Krylov subspace `span_K {v₀, A v₀, ..., A^(n-1) v₀}`. -/
def krylovSubspace (A : Vec K n →ₗ[K] Vec K n) (v₀ : Vec K n) : Submodule K (Vec K n) :=
  Submodule.span K (Set.range fun k : Fin n => (A ^ (k : ℕ)) v₀)

theorem main :
    ∀ (K : Type) [Field K] [DecidableEq K] (n : ℕ) (A : Vec K n →ₗ[K] Vec K n),
      (∀ v₀ : Vec K n,
        let x := krylovNull (fun v => A v) v₀;
        A x = 0 ∧
        x ∈ krylovSubspace A v₀ ∧
        (x ≠ 0 ↔ ∃ y ∈ krylovSubspace A v₀, y ≠ 0 ∧ A y = 0) ∧
        (x ≠ 0 ↔ v₀ ∉ LinearMap.range (A ^ n))) ∧
      ((∃ y : Vec K n, y ≠ 0 ∧ A y = 0) → LinearMap.range (A ^ n) ≠ ⊤) ∧
      (∀ seeds : List (Vec K n),
        Submodule.span K {v : Vec K n | v ∈ seeds} = ⊤ →
        let x := krylovSolveSeeds (fun v => A v) seeds;
        A x = 0 ∧
        (x ≠ 0 ↔ ∃ y : Vec K n, y ≠ 0 ∧ A y = 0) ∧
        (x ≠ 0 → ∃ v ∈ seeds, x ∈ krylovSubspace A v)) ∧
      (let x := solve (fun v => A v);
        A x = 0 ∧ (x ≠ 0 ↔ ∃ y : Vec K n, y ≠ 0 ∧ A y = 0)) := by
  sorry

end OMA.S_mo_410566_c3
