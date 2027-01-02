import OMAStatements.S_mo_377460_c2

open scoped ComplexOrder

namespace JordanExample

abbrev M := Matrix (Fin 3) (Fin 3) ℂ
abbrev E := EuclideanSpace ℂ (Fin 3)

/-- The algebra of polynomials in the size-three nilpotent Jordan block. -/
def shape (A : M) : Prop :=
  A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧
  A 1 1 = A 0 0 ∧ A 2 2 = A 0 0 ∧ A 1 2 = A 0 1

open Classical in
noncomputable def q (A : M) : ℂ := if shape A then A 0 1 else 0

lemma closed_add {A B : M} (ha : shape A) (hb : shape B) : shape (A + B) := by
  obtain ⟨a,b,c,d,e,f⟩ := ha
  obtain ⟨g,h,i,j,k,l⟩ := hb
  simp [shape, a,b,c,d,e,f,g,h,i,j,k,l]

lemma homogeneous (c : ℂ) (A : M) : q (c • A) = c * q A := by
  by_cases hc : c = 0
  · simp [hc, q]
  have h : shape (c • A) ↔ shape A := by
    simp [shape, hc, mul_eq_zero, mul_right_inj' hc]
  by_cases ha : shape A
  · simp [q, ha, h.mpr ha]
  · simp [q, ha, mt h.mp ha]

/-- A nonzero first superdiagonal forces the entire commutant to lie
in the same polynomial algebra. -/
lemma central {A B : M} (ha : shape A) (hn : A 0 1 ≠ 0)
    (hab : A * B = B * A) : shape B := by
  obtain ⟨a,b,c,d,e,f⟩ := ha
  have entry (i j : Fin 3) := congrArg (fun X : M => X i j) hab
  have u := entry 1 0
  have v := entry 0 0
  have w := entry 2 2
  have x := entry 0 1
  have y := entry 1 2
  have z := entry 0 2
  simp [Matrix.mul_apply, Fin.sum_univ_succ, a,b,c,d,e,f] at u v w x y z
  have h20 : B 2 0 = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination u
  rw [h20] at v w
  have h10 : B 1 0 = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination v
  have h21 : B 2 1 = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination -w
  rw [h21] at x
  rw [h10] at y
  have h11 : B 1 1 = B 0 0 := by
    apply mul_left_cancel₀ hn
    linear_combination x
  have h22 : B 2 2 = B 0 0 := by
    rw [h11] at y
    apply mul_left_cancel₀ hn
    linear_combination y
  rw [h22] at z
  refine ⟨h10,h20,h21,h11,h22,?_⟩
  apply mul_left_cancel₀ hn
  linear_combination z

lemma vanishes {A B : M} (h : A * B = B * A) (hb : ¬ shape B) : q A = 0 := by
  unfold q
  split
  · exact by_contra fun hn => hb (central ‹shape A› hn h)
  · rfl

lemma additive (A B : M) (h : A * B = B * A) : q (A+B) = q A + q B := by
  by_cases ha : shape A
  · by_cases hb : shape B
    · simp [q, ha, hb, closed_add ha hb]
    · have t : (A+B)*B = B*(A+B) := by rw [add_mul, mul_add, h]
      simp [vanishes t hb, vanishes h hb, show q B = 0 by simp [q,hb]]
  · have t : (A+B)*A = A*(A+B) := by rw [add_mul, mul_add, h]
    simp [vanishes t ha, vanishes h.symm ha, show q A = 0 by simp [q,ha]]

lemma positive (A : M) (h : IsSelfAdjoint A) : 0 ≤ q A := by
  by_cases ha : shape A
  · have e := congrArg (fun X : M => X 0 1) h
    simp [Matrix.star_apply, ha.1] at e
    simp [q, ha, e.symm]
  · simp [q,ha]

lemma nonlinear : ¬ ∀ A B : M, q (A+B) = q A + q B := by
  intro h
  have t := h !![0,1,0; 0,0,0; 0,0,0] !![0,0,0; 0,0,1; 0,0,0]
  simp [q, shape] at t

end JordanExample

open JordanExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377460_c2.main) := by
  intro claim
  let e : M ≃⋆ₐ[ℂ] (E →L[ℂ] E) := Matrix.toEuclideanCLM
  have dim : 3 ≤ Module.rank ℂ E := by
    rw [← Module.finrank_eq_rank]
    simp [E]
  obtain ⟨L,hL⟩ := claim E dim (fun A => q (e.symm A))
    (by intro c A; rw [map_smul, homogeneous])
    (fun A h => positive _ (h.isSelfAdjoint.map e.symm))
    (by
      intro A B h
      rw [map_add]
      apply additive
      rw [← map_mul, ← map_mul, h])
  have eq (A : M) : L (e A) = q A := by simpa using hL (e A)
  apply nonlinear
  intro A B
  rw [← eq, ← eq A, ← eq B, map_add, map_add]
