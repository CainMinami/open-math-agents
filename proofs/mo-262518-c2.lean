import OMAStatements.S_mo_262518_c2

namespace OMA.S_mo_262518_c2_proof

open OMA.S_mo_262518_c2 Matrix

lemma det_M_eq (A B C : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) (u v : ℝ) :
    (M A B C ![u, v]).det =
      ((B 0 0 - A 0 0) * (C 0 1 - A 0 1) - (B 0 1 - A 0 1) * (C 0 0 - A 0 0)) * u ^ 2 +
      ((B 0 0 - A 0 0) * (C 1 1 - A 1 1) - (B 1 1 - A 1 1) * (C 0 0 - A 0 0)) * (u * v) +
      ((B 0 1 - A 0 1) * (C 1 1 - A 1 1) - (B 1 1 - A 1 1) * (C 0 1 - A 0 1)) * v ^ 2 := by
  have hA10 : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1
  have hB10 : B 1 0 = B 0 1 := congrFun (congrFun hB 0) 1
  have hC10 : C 1 0 = C 0 1 := congrFun (congrFun hC 0) 1
  simp only [M, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.vecHead, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    hA10, hB10, hC10]
  ring

end OMA.S_mo_262518_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_262518_c2.main := by
  open OMA.S_mo_262518_c2 OMA.S_mo_262518_c2_proof in
  intro A B C hA hB hC ⟨ε, hε, hdet⟩ hli
  let p1 := B 0 0 - A 0 0
  let p2 := B 0 1 - A 0 1
  let p3 := B 1 1 - A 1 1
  let q1 := C 0 0 - A 0 0
  let q2 := C 0 1 - A 0 1
  let q3 := C 1 1 - A 1 1
  let t : ℝ := ε / 2
  have ht : 0 < t := by positivity
  have hlt : |t| < ε := by rw [abs_of_pos ht]; dsimp only [t]; linarith
  have h0lt : |(0 : ℝ)| < ε := by simpa using hε
  have hu : (M A B C ![t, 0]).det = 0 := hdet ![t, 0] hlt h0lt
  have hv : (M A B C ![0, t]).det = 0 := hdet ![0, t] h0lt hlt
  have huv : (M A B C ![t, t]).det = 0 := hdet ![t, t] hlt hlt
  rw [det_M_eq A B C hA hB hC] at hu hv huv
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  have hc1 : p1 * q2 - p2 * q1 = 0 := by
    have : (p1 * q2 - p2 * q1) * t ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right ht2
  have hc3 : p2 * q3 - p3 * q2 = 0 := by
    have : (p2 * q3 - p3 * q2) * t ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right ht2
  have hc2 : p1 * q3 - p3 * q1 = 0 := by
    have : (p1 * q3 - p3 * q1) * (t * t) = 0 := by linarith
    have htt : t * t ≠ 0 := mul_ne_zero ht.ne' ht.ne'
    exact (mul_eq_zero.mp this).resolve_right htt
  have hdep : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α • (B - A) + β • (C - A) = 0 := by
    have hA10 : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1
    have hB10 : B 1 0 = B 0 1 := congrFun (congrFun hB 0) 1
    have hC10 : C 1 0 = C 0 1 := congrFun (congrFun hC 0) 1
    by_cases hp1 : p1 ≠ 0
    · refine ⟨q1, -p1, Or.inr (neg_ne_zero.mpr hp1), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [hA10, hB10, hC10] <;>
        (dsimp only [p1, p2, p3, q1, q2, q3] at hc1 hc2 hc3 ⊢;
          first | (linear_combination) | (linear_combination hc1) | (linear_combination -hc1) |
            (linear_combination hc2) | (linear_combination -hc2))
    · push Not at hp1
      by_cases hp2 : p2 ≠ 0
      · refine ⟨q2, -p2, Or.inr (neg_ne_zero.mpr hp2), ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [hA10, hB10, hC10] <;>
          (dsimp only [p1, p2, p3, q1, q2, q3] at hc1 hc2 hc3 ⊢;
            first | (linear_combination) | (linear_combination hc1) | (linear_combination -hc1) |
              (linear_combination hc3) | (linear_combination -hc3))
      · push Not at hp2
        by_cases hp3 : p3 ≠ 0
        · refine ⟨q3, -p3, Or.inr (neg_ne_zero.mpr hp3), ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;> simp [hA10, hB10, hC10] <;>
            (dsimp only [p1, p2, p3, q1, q2, q3] at hc1 hc2 hc3 ⊢;
              first | (linear_combination) | (linear_combination hc2) | (linear_combination -hc2) |
                (linear_combination hc3) | (linear_combination -hc3))
        · push Not at hp3
          refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;> simp [hA10, hB10, hC10] <;>
            (dsimp only [p1, p2, p3] at hp1 hp2 hp3; linarith)
  rcases hdep with ⟨α, β, hne, hcomb⟩
  have hsum : ∑ i : Fin 3, (![-(α + β), α, β] : Fin 3 → ℝ) i • (![A, B, C] : Fin 3 → _) i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    calc (-(α + β)) • A + α • B + β • C = α • (B - A) + β • (C - A) := by
          ext i j; simp; ring
      _ = 0 := hcomb
  have hzero := (Fintype.linearIndependent_iff.mp hli) ![-(α + β), α, β] hsum
  rcases hne with hα | hβ
  · exact hα (hzero 1)
  · exact hβ (hzero 2)
