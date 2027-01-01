import OMAStatements.S_mo_419454_c2
import Mathlib

namespace Y3_419454
open Matrix

lemma entry (R : Type) [CommRing R] (n : ℕ) (J : TwoSidedIdeal (Matrix (Fin n) (Fin n) R)) (x : Matrix (Fin n) (Fin n) R)
    (hx : x ∈ J) (i j : Fin n) : algebraMap R (Matrix (Fin n) (Fin n) R) (x i j) ∈ J := by
  have h : algebraMap R (Matrix (Fin n) (Fin n) R) (x i j)
      = ∑ k, Matrix.single k i (1 : R) * x * Matrix.single j k (1 : R) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.algebraMap_matrix_apply, Matrix.single_mul_mul_single, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, if_false]
      symm
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      rintro ⟨rfl, rfl⟩; exact hab rfl
  rw [h]
  exact sum_mem fun k _ => J.mul_mem_right _ _ (J.mul_mem_left _ _ hx)

lemma split (R : Type) [CommRing R] (n : ℕ) (J : TwoSidedIdeal (Matrix (Fin n) (Fin n) R)) (α β : Matrix (Fin n) (Fin n) R)
    (h : α - β ∈ J) : algebraMap R (Matrix (Fin n) (Fin n) R) (α.det - β.det) ∈ J := by
  let I : Ideal R :=
    { carrier := {r | algebraMap R (Matrix (Fin n) (Fin n) R) r ∈ J}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *; exact J.add_mem ha hb
      zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact J.zero_mem
      smul_mem' := fun c r hr => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *; exact J.mul_mem_left _ _ hr }
  have e : (Ideal.Quotient.mk I).mapMatrix α = (Ideal.Quotient.mk I).mapMatrix β := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    refine Ideal.Quotient.eq.2 ?_
    exact entry R n J _ h i j
  have d := congrArg Matrix.det e
  rw [← RingHom.map_det, ← RingHom.map_det] at d
  exact Ideal.Quotient.eq.1 d

def L : Subring (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {M | 2 ∣ M 1 0}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, Matrix.mul_apply, Fin.sum_univ_two] at *
    exact dvd_add (ha.mul_right _) (hb.mul_left _)
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by simpa using dvd_add ha hb
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

def J : TwoSidedIdeal L := TwoSidedIdeal.mk' {M : L | 2 ∣ M.1 1 1} (by simp)
  (fun {a b} ha hb => by simpa using dvd_add ha hb) (fun {a} ha => by simpa using ha)
  (fun {a b} hb => by
    have h := a.2
    change 2 ∣ a.1 1 0 at h
    simp only [Set.mem_setOf_eq, Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    exact dvd_add (h.mul_right _) (hb.mul_left _))
  (fun {a b} ha => by
    have h := a.2
    change 2 ∣ a.1 1 0 at h
    simp only [Set.mem_setOf_eq, Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    exact dvd_add (h.mul_right _) (ha.mul_right _))

lemma memJ (M : L) : M ∈ J ↔ 2 ∣ M.1 1 1 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

lemma ex : ∃ Λ : Subring (Matrix (Fin 2) (Fin 2) ℤ), (∀ M, M ∈ Λ ↔ 2 ∣ M 1 0) ∧
      ∃ (J : TwoSidedIdeal Λ) (α β : Λ), α - β ∈ J ∧
        algebraMap ℤ Λ (α.1.det - β.1.det) ∉ J := by
  refine ⟨L, fun M => Iff.rfl, J, 1, ⟨!![0, 0; 0, 1], by change (2 : ℤ) ∣ _; simp⟩, ?_, ?_⟩
  · rw [memJ]; simp
  · rw [memJ]; simp

end Y3_419454

theorem OMA.solution : type_of% @OMA.S_mo_419454_c2.main :=
  ⟨Y3_419454.split, Y3_419454.ex⟩
