import OMAReductions.R_Green100_green_100_variants_higman_isHyperlinear_R3
import Mathlib

/-! Finite model separation and mixing. -/

open Green100

open Matrix

namespace Mix

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev U (i : Type) [Fintype i] [DecidableEq i] := Matrix.unitaryGroup i ℂ

def d (A B : Matrix I I ℂ) := ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2

def copies (J : Type) [DecidableEq J] (A : Matrix I I ℂ) :
    Matrix (I × J) (I × J) ℂ := blockDiagonal (fun _ : J => A)

omit [Fintype I] [Fintype J] in
lemma copies_one : copies J (1 : Matrix I I ℂ) = 1 := blockDiagonal_one

omit [DecidableEq I] in
lemma copies_mul (A B : Matrix I I ℂ) : copies J (A*B) = copies J A * copies J B :=
  blockDiagonal_mul (fun _ : J => A) (fun _ => B)

omit [Fintype I] [Fintype J] [DecidableEq I] in
lemma copies_star (A : Matrix I I ℂ) : (copies J A)ᴴ = copies J Aᴴ :=
  blockDiagonal_conjTranspose _

omit [DecidableEq I] in
lemma d_copies (A B : Matrix I I ℂ) :
    d (copies J A) (copies J B) = Fintype.card J * d A B := by
  simp only [d, copies, Fintype.sum_prod_type, blockDiagonal_apply']
  have aux (p : Prop) [Decidable p] (a b : ℂ) :
      ‖(if p then a else 0) - (if p then b else 0)‖ ^ 2 =
        if p then ‖a-b‖ ^ 2 else 0 := by split <;> simp
  simp [aux, Finset.mul_sum]

omit [DecidableEq I] [DecidableEq J] in
lemma d_blocks (A B : Matrix I I ℂ) (C D : Matrix J J ℂ) :
    d (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) = d A B + d C D := by
  simp [d, Fintype.sum_sum_type]

omit [DecidableEq I] [DecidableEq J] in
lemma d_reindex (e : I ≃ J) (A B : Matrix I I ℂ) :
    d (reindex e e A) (reindex e e B) = d A B := by
  unfold d
  apply Fintype.sum_equiv e.symm
  intro i
  apply Fintype.sum_equiv e.symm
  intro j
  rfl

abbrev W (I J : Type) := (I × J) ⊕ (J × I)

def merge (A : Matrix I I ℂ) (B : Matrix J J ℂ) : Matrix (W I J) (W I J) ℂ :=
  fromBlocks (copies J A) 0 0 (copies I B)

lemma merge_mul (A B : Matrix I I ℂ) (C D : Matrix J J ℂ) :
    merge (A*B) (C*D) = merge A C * merge B D := by
  simp [merge, copies_mul, fromBlocks_multiply]

omit [Fintype I] [Fintype J] in
lemma merge_one : merge (1 : Matrix I I ℂ) (1 : Matrix J J ℂ) = 1 := by
  rw [merge, copies_one, copies_one, fromBlocks_one]

omit [Fintype I] [Fintype J] in
lemma merge_star (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    star (merge A B) = merge (star A) (star B) := by
  simp only [merge, star_eq_conjTranspose, fromBlocks_conjTranspose, copies_star, conjTranspose_zero]

def combine {k : ℕ} (e : W I J ≃ Fin k) : U I × U J →* U (Fin k) where
  toFun x :=
    ⟨reindexAlgEquiv ℂ ℂ e (merge x.1.val x.2.val), by
      rw [mem_unitaryGroup_iff]
      have hs (A : Matrix (W I J) (W I J) ℂ) :
          star (reindexAlgEquiv ℂ ℂ e A) = reindexAlgEquiv ℂ ℂ e (star A) := by
        ext i j
        rfl
      rw [hs, ← map_mul, merge_star, ← merge_mul, mem_unitaryGroup_iff.mp x.1.property,
        mem_unitaryGroup_iff.mp x.2.property, merge_one, map_one]⟩
  map_one' := by
    apply Subtype.ext
    change reindexAlgEquiv ℂ ℂ e (merge 1 1) = 1
    rw [merge_one, map_one]
  map_mul' := by
    intro x y
    apply Subtype.ext
    change reindexAlgEquiv ℂ ℂ e (merge (x.1.val * y.1.val) (x.2.val * y.2.val)) =
      reindexAlgEquiv ℂ ℂ e (merge x.1.val x.2.val) *
      reindexAlgEquiv ℂ ℂ e (merge y.1.val y.2.val)
    rw [merge_mul, map_mul]

lemma dist_sq {n : ℕ} (a b : U (Fin n)) :
    hsDist a b ^ 2 = d a.val b.val / n := by
  unfold hsDist d
  rw [Real.sq_sqrt (by positivity)]

end

end Mix

open Mix

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_Green100_green_100_variants_higman_isHyperlinear_R3.H2 := by
  intro n m hn hm
  have hcard : Fintype.card (W (Fin n) (Fin m)) = n*m + m*n := by simp [W]
  have hpos : 0 < Fintype.card (W (Fin n) (Fin m)) := by rw [hcard]; positivity
  let e := Fintype.equivFin (W (Fin n) (Fin m))
  refine ⟨_, hpos, combine e, ?_⟩
  intro x y
  rw [dist_sq, dist_sq, dist_sq]
  change d (reindex e e (merge x.1.val x.2.val)) (reindex e e (merge y.1.val y.2.val)) /
    (Fintype.card (W (Fin n) (Fin m)) : ℝ) = _
  rw [d_reindex, merge, merge, d_blocks, d_copies, d_copies,
    Fintype.card_fin, Fintype.card_fin, hcard]
  push_cast
  have xn : (0 : ℝ) < n := by exact_mod_cast hn
  have xm : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : (0 : ℝ) < n * (m : ℝ) + m * (n : ℝ) := by positivity
  field_simp
  ring
