import OMAStatements.S_mo_225392_c2
open OMA.S_mo_225392_c2 Matrix

noncomputable section
variable {R : Type} [CommRing R]

private def shear (x y : R) (h : x*y = 0) : G R :=
  ⟨!![1, x; y, 1], by simp [det_fin_two, h]⟩

private theorem reductive (K : Type) [Field K] : NoNormalUnipotents K := by
  intro H hn ht
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have d := g.property
  rw [det_fin_two] at d
  have t := ht g hg
  have comm (s : G K) := ht _ (H.mul_mem (hn.conj_mem _ hg s) (H.inv_mem hg))
  have c := comm (shear 1 0 (mul_zero _))
  have b := comm (shear 0 1 (zero_mul _))
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv] at c b
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at c b
  simp [shear, adjugate_fin_two] at c b
  have hc : g.val 1 0 = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination c - 2 * d
  have hb : g.val 0 1 = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination b - 2 * d
  rw [hb, zero_mul, sub_zero] at d
  have ha : g.val 0 0 = 1 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination g.val 0 0 * t - d
  have hd : g.val 1 1 = 1 := by linear_combination t - ha
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

private theorem memP (g : G R) (i : Fin 2) :
    g ∈ P R i ↔ g.val (1-i) i = 0 := Iff.rfl

private theorem memA (g : G R) (i : Fin 2) :
    g ∈ A R i ↔ g.val 1 0 = 0 ∧ g.val 0 1 = 0 := by
  change g ∈ P R i ∧ g ∈ P R (1-i) ↔ _
  fin_cases i <;> norm_num [memP, Fin.reduceSub, and_comm]

private theorem diagonal (g : G R) (i : Fin 2) (hg : g ∈ P R i) :
    ∃ u : Rˣ, (u : R) = g.val 0 0 ∧ (↑(u⁻¹) : R) = g.val 1 1 := by
  have d := g.property
  rw [det_fin_two] at d
  rw [memP] at hg
  have h : g.val 0 0 * g.val 1 1 = 1 := by
    fin_cases i <;> norm_num [Fin.reduceSub] at hg <;> simpa [hg] using d
  exact ⟨⟨_, _, h, by rw [mul_comm, h]⟩, rfl, rfl⟩

open scoped Pointwise

private theorem decomposition (i : Fin 2) : Langlands R i := by
  have ha (u : Rˣ) : diagUnit R u ∈ A R i := by
    rw [memA]
    exact ⟨rfl, rfl⟩
  constructor
  · ext g
    constructor
    · intro hg
      obtain ⟨u, hu, hv⟩ := diagonal g i (show g ∈ A R i from hg).1
      obtain ⟨hc, hb⟩ := (memA g i).mp hg
      refine ⟨u, Matrix.SpecialLinearGroup.ext _ _ ?_⟩
      intro j k
      fin_cases j <;> fin_cases k <;> simp [diagUnit, hu, hv, hc, hb]
    · rintro ⟨u, rfl⟩
      exact ha u
  · rw [Set.singleton_one, one_mul]
    ext g
    constructor
    · intro hg
      obtain ⟨u, hu, hv⟩ := diagonal g i hg
      refine ⟨diagUnit R u, ha u, (diagUnit R u)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
      refine ⟨(P R i).mul_mem ((P R i).inv_mem (ha u).1) hg, ?_, ?_⟩ <;>
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv] <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
        simp [diagUnit, adjugate_fin_two, ← hu, ← hv]
    · rintro ⟨a, ha', n, hn, rfl⟩
      exact (P R i).mul_mem (show a ∈ A R i from ha').1 hn.1

theorem OMA.solution : type_of% @OMA.S_mo_225392_c2.main := by
  refine ⟨reductive _, fun i => decomposition i, ?_, ?_⟩
  · have h : A (DualNumber ℝ) 0 = A (DualNumber ℝ) 1 := by
      ext g
      rw [memA, memA]
    unfold splitLie
    rw [h]
  · intro e
    have hg : shear (1 : Adeles) 0 (mul_zero _) ∈ P Adeles 0 := by
      rw [memP]
      rfl
    rw [e, memP] at hg
    have h : (1 : Adeles) = 0 := hg
    apply one_ne_zero (α := ℚ)
    apply NumberField.AdeleRing.algebraMap_injective ℤ ℚ
    rw [map_one, map_zero, h]
end
