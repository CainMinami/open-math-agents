import OMAStatements.S_mo_289153_c2

open Filter Topology Matrix

namespace TransposeLimit

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def A (t : ℂ) : Mat :=
  !![0, 1, 0; 0, t^2, t; 0, 0, 2*t^2]

lemma diagA (t : ℂ) (ht : t ≠ 0) :
    ∃ (S : Mat) (d : Fin 3 → ℂ), IsUnit S ∧ A t * S = S * diagonal d := by
  refine ⟨!![1, 1, 1; 0, t^2, 2*t^2; 0, 0, 2*t^3], ![0, t^2, 2*t^2], ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_three]
    simp [ht]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma intertwine {t : ℂ} {P : Mat} (hu : IsUnit P)
    (h : P⁻¹ * A t * P = (A t)ᵀ) : A t * P = P * (A t)ᵀ := by
  rw [← h, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv P
    ((Matrix.isUnit_iff_isUnit_det P).mp hu), one_mul]

-- The (1,2) entry gives a constraint that disappears at t = 0.
lemma entry {t : ℂ} (ht : t ≠ 0) {P : Mat}
    (h : A t * P = P * (A t)ᵀ) : P 2 2 = t * P 1 2 := by
  have e := congrArg (fun B : Mat => B 1 2) h
  simp [A, Matrix.mul_apply, Fin.sum_univ_succ] at e
  apply mul_left_cancel₀ ht
  linear_combination e

lemma singular {Q : Mat} (h : A 0 * Q = Q * (A 0)ᵀ) (he : Q 2 2 = 0) :
    Q.det = 0 := by
  have e := congrArg (fun B : Mat => B 0 1) h
  have f := congrArg (fun B : Mat => B 0 2) h
  have g := congrArg (fun B : Mat => B 2 0) h
  simp [A, Matrix.mul_apply, Fin.sum_univ_succ] at e f g
  simp [det_fin_three, e, f, g.symm, he]

end TransposeLimit

open TransposeLimit

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289153_c2.main) := by
  intro H
  let t : ℕ → ℂ := fun k => 1 / ((k : ℂ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (k : ℕ) : t k ≠ 0 := by
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact div_ne_zero one_ne_zero hk
  have hc : Continuous A := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> fun_prop
  obtain ⟨P, φ, Q, hp, hm, hl, hu, hq⟩ :=
    H 3 (A 0) (A ∘ t) (hc.continuousAt.tendsto.comp ht) (fun k => diagA _ (hn k))
  have coord (i j : Fin 3) : Tendsto (fun k => P (φ k) i j) atTop (𝓝 (Q i j)) :=
    (show Continuous (fun B : Mat => B i j) by fun_prop).continuousAt.tendsto.comp hl
  have he : Q 2 2 = 0 := by
    have l := (ht.comp hm.tendsto_atTop).mul (coord 1 2)
    rw [zero_mul] at l
    apply tendsto_nhds_unique (coord 2 2)
    exact l.congr (fun k =>
      (entry (hn (φ k)) (intertwine (hp (φ k)).1 (hp (φ k)).2)).symm)
  exact ((Matrix.isUnit_iff_isUnit_det Q).mp hu).ne_zero (singular (intertwine hu hq) he)
