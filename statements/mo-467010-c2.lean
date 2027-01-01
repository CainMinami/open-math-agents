-- corrects: mo-467010
import Mathlib

/-!
# A marked perfect matching interpretation of Ardonne's identity

https://mathoverflow.net/questions/467010

Use a permutation to list oriented pairs in order. Reversing an edge changes
both its Cauchy factor and the permutation sign. Reordering whole edges is
even. Thus division by 2^k k! counts each perfect matching once.

Mark the two new vertices. A matching containing the edge between them has
weight multiplier 1 throughout. Otherwise give the matching multiplier t/2.
The theorem identifies the full generating function with the Pfaffian of
C + t(B - C) times the old Vandermonde. At t = 0, 1, 2 this gives C, B, A
(with their respective Vandermondes). In particular doubling the middle
enumeration and removing the paired class counts every matching once.
-/

open scoped BigOperators

namespace OMA.S_mo_467010_c2

def firstOfPair {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

def secondOfPair {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- Each matching is represented by 2 to the power m times m! signed permutations. -/
noncomputable def pfaffian {K : Type} [Field K] (m : ℕ)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : K :=
  (∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : K) *
    ∏ i : Fin m, A (σ (firstOfPair i)) (σ (secondOfPair i))) /
      ((2 : K) ^ m * (m.factorial : K))

def oldIndex {m : ℕ} (i : Fin (2 * m)) : Fin (2 * (m + 1)) :=
  ⟨i.val, by have := i.isLt; omega⟩

def extraLeft (m : ℕ) : Fin (2 * (m + 1)) := ⟨2 * m, by omega⟩

def extraRight (m : ℕ) : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega⟩

/-- The original skew Cauchy matrix on a tuple of inputs. -/
noncomputable def original {K : Type} [Field K] {n : ℕ} (x : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then 0 else (x i - x j)⁻¹

/-- The midpoint matrix with the two squared terms. -/
noncomputable def midpoint {K : Type} [Field K] {n : ℕ} (x : Fin n → K)
    (a b : K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then 0 else
    ((x i - a) ^ 2 * (x j - b) ^ 2 + (x i - b) ^ 2 * (x j - a) ^ 2) /
      (2 * (x i - x j))

/-- The scaled original matrix on the old inputs. -/
noncomputable def scaled {K : Type} [Field K] {n : ℕ} (x : Fin n → K)
    (a b : K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then 0 else
    ((x i - a) * (x i - b) * (x j - a) * (x j - b)) / (x i - x j)

noncomputable def vandermondeProduct {K : Type} [Field K] {n : ℕ}
    (x : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)

def joined {m : ℕ} (σ : Equiv.Perm (Fin (2 * (m + 1)))) : Prop :=
  ∃ i : Fin (m + 1),
    (σ (firstOfPair i) = extraLeft m ∧ σ (secondOfPair i) = extraRight m) ∨
    (σ (firstOfPair i) = extraRight m ∧ σ (secondOfPair i) = extraLeft m)

open scoped Classical in
noncomputable def matchingSum {K : Type} [Field K] {m : ℕ}
    (z : Fin (2 * (m + 1)) → K) (t : K) : K :=
  (∑ σ : Equiv.Perm (Fin (2 * (m + 1))),
    (if joined σ then 1 else t / 2) *
    (((Equiv.Perm.sign σ : ℤ) : K) *
      ∏ i : Fin (m + 1), original z (σ (firstOfPair i)) (σ (secondOfPair i)))) /
    ((2 : K) ^ (m + 1) * ((m + 1).factorial : K)) * vandermondeProduct z

theorem main : ∀ (K : Type) [Field K] [CharZero K] (m : ℕ), 0 < m →
    ∀ (z : Fin (2 * (m + 1)) → K), Function.Injective z →
      let x : Fin (2 * m) → K := fun i => z (oldIndex i)
      let a := z (extraLeft m)
      let b := z (extraRight m)
      let B := midpoint x a b
      let C := scaled x a b
      (∀ t : K, pfaffian m (fun i j => C i j + t * (B i j - C i j)) *
        vandermondeProduct x = matchingSum z t) ∧
      pfaffian m C * vandermondeProduct x = matchingSum z 0 ∧
      pfaffian m B * vandermondeProduct x = matchingSum z 1 ∧
      pfaffian (m + 1) (original z) * vandermondeProduct z = matchingSum z 2 ∧
      pfaffian (m + 1) (original z) * vandermondeProduct z =
        (2 * pfaffian m B - pfaffian m C) * vandermondeProduct x := by
  sorry

end OMA.S_mo_467010_c2
