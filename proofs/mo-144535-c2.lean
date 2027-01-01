import OMAStatements.S_mo_144535_c2
import Mathlib

namespace P144535
open Matrix OMA.S_mo_144535_c2
open scoped commutatorElement

variable {R : Type} [CommRing R] {n : ℕ}

private lemma SL_ext {g h : Matrix.SpecialLinearGroup (Fin n) R}
    (e : (g : Matrix (Fin n) (Fin n) R) = h) : g = h :=
  Matrix.SpecialLinearGroup.ext _ _ fun i j => congrFun (congrFun e i) j

private lemma mem_Γ (I : Ideal R) (g : Matrix.SpecialLinearGroup (Fin n) R) :
    g ∈ Γ n I ↔ ∀ i j, (g : Matrix (Fin n) (Fin n) R) i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I := by
  rw [Γ, MonoidHom.mem_ker]
  refine (Matrix.SpecialLinearGroup.ext_iff _ _).trans ?_
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Ideal.Quotient.eq]
  have : (Ideal.Quotient.mk I) ((1 : Matrix (Fin n) (Fin n) R) i j)
      = ((1 : Matrix.SpecialLinearGroup (Fin n) (R ⧸ I)) : Matrix (Fin n) (Fin n) (R ⧸ I)) i j := by
    rw [Matrix.SpecialLinearGroup.coe_one]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [this]
  rfl

private lemma elem_mem (I : Ideal R) {i j : Fin n} (h : i ≠ j) {c : R} (hc : c ∈ I) :
    Matrix.SpecialLinearGroup.transvection h c ∈ Γ n I := by
  rw [mem_Γ]
  intro a b
  rw [Matrix.SpecialLinearGroup.transvection_coe]
  simp only [Matrix.add_apply, add_sub_cancel_left, Matrix.single_apply]
  split_ifs
  · exact hc
  · exact I.zero_mem

private lemma elem_add {i j : Fin n} (h : i ≠ j) (a b : R) :
    Matrix.SpecialLinearGroup.transvection h (a + b) =
      Matrix.SpecialLinearGroup.transvection h a * Matrix.SpecialLinearGroup.transvection h b := by
  apply SL_ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.SpecialLinearGroup.transvection_coe]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ h.symm, Matrix.single_add]
  simp [add_assoc, add_comm]

private lemma elem_comm {i k j : Fin n} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : R) :
    Matrix.SpecialLinearGroup.transvection hij (a * b) =
      ⁅Matrix.SpecialLinearGroup.transvection hik a, Matrix.SpecialLinearGroup.transvection hkj b⁆ := by
  rw [commutatorElement_def, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  apply SL_ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hik.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hkj.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.zero_mul, add_zero]
  abel

private lemma elem_sq_mem (I : Ideal R) (hn : 3 ≤ n) {i j : Fin n} (h : i ≠ j) {c : R}
    (hc : c ∈ I ^ 2) : Matrix.SpecialLinearGroup.transvection h c ∈ ⁅Γ n I, Γ n I⁆ := by
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun x _ => hcon x
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
    simp at h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [pow_two] at hc
  induction hc using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    rw [elem_comm (Ne.symm hk.1) hk.2 h]
    exact Subgroup.commutator_mem_commutator (elem_mem I _ ha) (elem_mem I _ hb)
  | add a _ b _ ha hb => rw [elem_add]; exact mul_mem ha hb

private instance normalΓ (I : Ideal R) : (Γ n I).Normal := by unfold Γ; infer_instance

private lemma lower (I : Ideal R) (hn : 3 ≤ n) : E n (I ^ 2) ≤ ⁅Γ n I, Γ n I⁆ := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro g ⟨i, j, h, c, hc, rfl⟩
  exact elem_sq_mem I hn h hc

private lemma upper (I : Ideal R) : ⁅Γ n I, Γ n I⁆ ≤ Γ n (I ^ 2) := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  rw [mem_Γ] at hg hh
  have key : ∀ i j, ((g * h : Matrix.SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i j -
      ((h * g : Matrix.SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∈ I ^ 2 := by
    intro i j
    have e : (g : Matrix (Fin n) (Fin n) R) * h - (h : Matrix (Fin n) (Fin n) R) * g =
        ((g : Matrix (Fin n) (Fin n) R) - 1) * ((h : Matrix (Fin n) (Fin n) R) - 1) -
        ((h : Matrix (Fin n) (Fin n) R) - 1) * ((g : Matrix (Fin n) (Fin n) R) - 1) := by
      noncomm_ring
    have e' := congrFun (congrFun e i) j
    simp only [Matrix.sub_apply, Matrix.mul_apply] at e'
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mul_apply, e']
    rw [pow_two]
    exact sub_mem (sum_mem fun k _ => Ideal.mul_mem_mul (hg i k) (hh k j))
      (sum_mem fun k _ => Ideal.mul_mem_mul (hh i k) (hg k j))
  rw [Γ, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
    ← map_mul, ← map_mul]
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  exact Ideal.Quotient.eq.2 (key i j)

end P144535

theorem OMA.solution : type_of% @OMA.S_mo_144535_c2.main := by
  intro R _ I n hn
  have hl := P144535.lower I hn
  have hu := P144535.upper (n := n) I
  refine ⟨⟨hl, hu⟩, fun S hS => ?_, fun h => le_antisymm hu (h ▸ hl)⟩
  refine le_antisymm ?_ (sup_le hu (hS ▸ le_sup_right))
  calc _ = _ := hS
    _ ≤ _ := sup_le_sup_right hl S
