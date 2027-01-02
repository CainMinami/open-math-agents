import OMAStatements.S_mo_377294

namespace OMA.P_mo_377294

open LaurentPolynomial OMA.S_mo_377294

lemma key (a : ℤ) (ha : 4 ≤ a) (p0 p1 q0 q1 : L) (hp0 : p0 ∈ PolU) (hp1 : p1 ∈ PolU)
    (hq0 : q0 ∈ PolUinv) (hq1 : q1 ∈ PolUinv) (h0 : -(p1 * T (-4)) = q0 * T (-a))
    (h1 : p0 * T (-2) + -(p1 * T (-3)) = q1 * T (-a)) : p0 = 0 ∧ p1 = 0 := by
  have e0 := fun n => congrArg (fun x : L => x.coeff n) h0
  have e1 := fun n => congrArg (fun x : L => x.coeff n) h1
  simp [T, -single_eq_C_mul_T] at e0 e1
  have h2 : p1 = 0 := by
    ext m
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · exact hp1 m hm
    · simpa (disch := omega) [hp0 (-1), hq1 (-3 + a)] using e1 (-3)
    · simpa (disch := omega) [hq0 (m - 4 + a)] using e0 (m - 4)
  refine ⟨?_, h2⟩
  ext m
  rcases lt_or_ge m 0 with hm | hm
  · exact hp0 m hm
  · simpa (disch := omega) [h2, hq1 (m - 2 + a)] using e1 (m - 2)

theorem main_proof : ∀ a : Fin 2 → ℤ, IsSplitType jac a ↔ a = ![3, 3] := by
  intro a
  have hj : jac = !![0, -T (-4); T (-2), -T (-3)] := by simp [jac, ← T_add, -T_mul]
  constructor
  · rintro ⟨B, A, ⟨hB, B', hB', -, hB'B⟩, ⟨hA, A', hA', hAA', -⟩, h⟩
    suffices ∀ i, a i = 3 by ext i; fin_cases i <;> simp [this]
    intro i
    have h1 : a i ≤ 3 := by
      by_contra
      have c : ∀ k, (jac * A') k i = B k i * T (-a i) := by simp [h, Matrix.mul_assoc, hAA']
      obtain ⟨z0, z1⟩ := key (a i) (by omega) _ _ _ _ (hA' 0 i) (hA' 1 i) (hB 0 i) (hB 1 i)
        (by simpa [hj, Matrix.mul_apply] using c 0)
        (by simpa [hj, Matrix.mul_apply] using c 1)
      have := congrFun (congrFun hAA' i) i
      simp [Matrix.mul_apply, z0, z1] at this
    have h2 : 3 ≤ a i := by
      by_contra
      have r : ∀ k, (B' * jac) i k = T (-a i) * A i k := by simp [h, ← Matrix.mul_assoc, hB'B]
      have c := fun k => congrArg (fun x => invert x * T (-6)) (r k)
      obtain ⟨z0, z1⟩ := key (6 - a i) (by omega) (-invert (B' i 0)) (invert (B' i 1))
        (-invert (A i 0)) (invert (A i 1)) (fun n _ => by simp [hB' i 0 (-n) (by omega)])
        (fun n _ => by simp [hB' i 1 (-n) (by omega)]) (fun n _ => by simp [hA i 0 (-n) (by omega)])
        (fun n _ => by simp [hA i 1 (-n) (by omega)])
        (by simpa [hj, Matrix.mul_apply, add_mul, sub_eq_add_neg] using c 0)
        (by simpa [hj, Matrix.mul_apply, add_mul, sub_eq_add_neg] using c 1)
      have := congrFun (congrFun hB'B i) i
      simp at z0 z1
      simp [Matrix.mul_apply, z0, z1] at this
    omega
  · rintro rfl
    refine ⟨!![T (-1), -1; 1, 0], !![T 1, -1; 1, 0], ⟨?_, !![0, 1; -1, T (-1)], ?_, ?_, ?_⟩,
      ⟨?_, !![0, 1; -1, T 1], ?_, ?_, ?_⟩, ?_⟩
    all_goals first
      | (intro i j n _; fin_cases i <;> fin_cases j <;>
          simp [-single_eq_C_mul_T, T, AddMonoidAlgebra.one_def, Finsupp.single_apply] <;> omega)
      | simp [hj, Matrix.diagonal_fin_two, Matrix.one_fin_two, ← T_add, -T_mul]

end OMA.P_mo_377294

theorem OMA.solution : type_of% @OMA.S_mo_377294.main := OMA.P_mo_377294.main_proof
