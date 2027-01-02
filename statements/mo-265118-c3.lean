-- corrects: mo-265118-c2
import Mathlib

/-!
MathOverflow question 265118: Binary linear codes, juxtaposition and similarity.
Source URL: https://mathoverflow.net/questions/265118

This correction extends mo-265118-c2, reusing its definitions of `Word`, `encode`,
`distance`, and `recoverable`, and generalizing its two-copy juxtaposition to any
`r ≥ 1` juxtaposed copies (`r = 2` is the doubling `(G | G)`).

What was missing in mo-265118-c2:
1. A characterization of when a single unit vector `e_i` is recoverable by bitwise
   products of codewords, and when all unit vectors are recoverable (minimal form):
   a binary linear code is in minimal form if and only if all columns of its generator
   matrix are nonzero and pairwise distinct (a projective binary linear code), if and
   only if its dual code has minimum distance at least 3.
2. A characterization of all minimal nonzero recoverable vectors of an arbitrary
   binary linear code as the indicator vectors of column-equivalence classes of
   nonzero columns.
3. A converse structural theorem connecting minimal form and juxtaposition: a binary
   linear code with full-rank generator matrix `H` is coordinate-permutation equivalent
   to the `r`-fold juxtaposition of a minimal-form code if and only if it has no zero
   columns and every minimal nonzero recoverable vector has Hamming weight `r`.
-/

namespace OMA.S_mo_265118_c3

abbrev Word (ι : Type) := ι → ZMod 2

def encode {k : ℕ} {ι : Type} (G : Matrix (Fin k) ι (ZMod 2)) :
    Word (Fin k) →ₗ[ZMod 2] Word ι where
  toFun a j := ∑ row, a row * G row j
  map_add' a b := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' s a := by ext j; simp [Finset.mul_sum, mul_assoc]

def juxtapose (r : ℕ) {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Matrix (Fin k) (Fin r × Fin n) (ZMod 2) :=
  Matrix.of fun row p => G row p.2

def repeatWord (r : ℕ) {n : ℕ} (x : Word (Fin n)) : Word (Fin r × Fin n) :=
  fun p => x p.2

def distance {ι : Type} [Fintype ι] (x y : Word ι) : ℕ :=
  ∑ j, if x j = y j then 0 else 1

def weight {ι : Type} [Fintype ι] (x : Word ι) : ℕ :=
  distance x 0

def dualCode {ι : Type} [Fintype ι] (C : Submodule (ZMod 2) (Word ι)) :
    Submodule (ZMod 2) (Word ι) where
  carrier := {u | ∀ c ∈ C, (∑ j, u j * c j) = 0}
  add_mem' {u v} hu hv c hc := by
    simp [add_mul, Finset.sum_add_distrib, hu c hc, hv c hc]
  zero_mem' c _ := by simp
  smul_mem' s {u} hu c hc := by
    simp [mul_assoc, ← Finset.mul_sum, hu c hc]

def recoverable {ι : Type} (C : Submodule (ZMod 2) (Word ι)) (x : Word ι) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ w : Fin m → C, ∀ j, (∏ t, (w t).val j) = x j

def minimalForm {ι : Type} [DecidableEq ι] (C : Submodule (ZMod 2) (Word ι)) : Prop :=
  ∀ i : ι, recoverable C (Pi.single i 1)

def minimalRecoverable {ι : Type} (C : Submodule (ZMod 2) (Word ι)) (x : Word ι) : Prop :=
  recoverable C x ∧ x ≠ 0 ∧ ∀ y, recoverable C y → y ≠ 0 → (∀ j, y j = 1 → x j = 1) → y = x

theorem main :
    (∀ (k n : ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2)),
      let C := LinearMap.range (encode G)
      (∀ i : Fin n,
        recoverable C (Pi.single i 1) ↔
          (∃ c ∈ C, c i = 1) ∧ ∀ j : Fin n, j ≠ i → ∃ c ∈ C, c i ≠ c j) ∧
      (minimalForm C ↔
        (∀ i : Fin n, (fun row => G row i) ≠ 0) ∧
        Function.Injective (fun i : Fin n => fun row : Fin k => G row i)) ∧
      (minimalForm C ↔ ∀ u ∈ dualCode C, u ≠ 0 → 3 ≤ weight u) ∧
      (∀ x : Word (Fin n),
        minimalRecoverable C x ↔
          ∃ i : Fin n, (∃ c ∈ C, c i = 1) ∧ ∀ j : Fin n, x j = 1 ↔ ∀ c ∈ C, c j = c i)) ∧
    (∀ (k n r : ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2)),
      0 < r → Function.Injective (encode G) →
      let C := LinearMap.range (encode G)
      let D := LinearMap.range (encode (juxtapose r G))
      Function.Injective (encode (juxtapose r G)) ∧
      (∃ e : C ≃ₗ[ZMod 2] D, (∀ x : C, (e x).val = repeatWord r x.val) ∧
        ∀ x y : C, distance (e x).val (e y).val = r * distance x.val y.val) ∧
      (∀ z : Word (Fin r × Fin n),
        recoverable D z ↔ ∃ x : Word (Fin n), recoverable C x ∧ z = repeatWord r x) ∧
      (∀ i : Fin n, recoverable C (Pi.single i 1) →
        minimalRecoverable D (repeatWord r (Pi.single i 1)) ∧
        weight (repeatWord r (Pi.single i 1)) = r)) ∧
    (∀ (k N r : ℕ) (H : Matrix (Fin k) (Fin N) (ZMod 2)),
      0 < r → Function.Injective (encode H) →
      let D := LinearMap.range (encode H)
      ((∀ j : Fin N, ∃ c ∈ D, c j = 1) ∧
        ∀ x : Word (Fin N), minimalRecoverable D x → weight x = r) ↔
      ∃ (n : ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2)) (σ : Fin r × Fin n ≃ Fin N),
        Function.Injective (encode G) ∧
        minimalForm (LinearMap.range (encode G)) ∧
        ∀ row p, H row (σ p) = juxtapose r G row p) := by sorry

end OMA.S_mo_265118_c3
