import OMAStatements.S_mo_300692_c2
import Mathlib

namespace W9_300692
open OMA.S_mo_300692_c2 Matrix MatrixGroups FixedDetMatrices

theorem exists_rep (m : ℤ) (hm : 0 < m) (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = m) :
    ∃ g : SL(2, ℤ), Rep m ((g : Matrix (Fin 2) (Fin 2) ℤ) * M) := by
  let A : FixedDetMatrix (Fin 2) ℤ m := ⟨M, hM⟩
  have key : ∃ g : SL(2, ℤ), g • A ∈ reps m := by
    refine FixedDetMatrices.induction_on (C := fun B => ∃ g : SL(2, ℤ), g • B ∈ reps m) hm.ne'
      ?_ ?_ ?_
    · intro B h1 h2 h3 h4; exact ⟨1, by rw [one_smul]; exact ⟨h1, h2, h3, h4⟩⟩
    · rintro B ⟨g, hg⟩
      exact ⟨g * ModularGroup.S⁻¹, by rw [mul_smul, inv_smul_smul]; exact hg⟩
    · rintro B ⟨g, hg⟩
      exact ⟨g * ModularGroup.T⁻¹, by rw [mul_smul, inv_smul_smul]; exact hg⟩
  obtain ⟨g, h1, h2, h3, h4⟩ := key
  refine ⟨g, ?_⟩
  have hdet : ((g • A).1).det = m := (g • A).2
  have hval : (g • A).1 = (g : Matrix (Fin 2) (Fin 2) ℤ) * M := rfl
  rw [hval] at h1 h2 h3 h4 hdet
  set R := (g : Matrix (Fin 2) (Fin 2) ℤ) * M
  rw [Matrix.det_fin_two, h1] at hdet
  have had : R 0 0 * R 1 1 = m := by linarith
  have hd : 0 < R 1 1 := by
    by_contra h; have h := not_lt.mp h; nlinarith
  refine ⟨h1, h2, had, h3, ?_⟩
  rw [abs_of_nonneg h3, abs_of_pos hd] at h4
  exact h4

theorem rep_unique (m : ℤ) (R S : Matrix (Fin 2) (Fin 2) ℤ) (hR : Rep m R) (hS : Rep m S)
    (h : SL(2, ℤ)) (hh : (h : Matrix (Fin 2) (Fin 2) ℤ) * R = S) : R = S := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR
  obtain ⟨s1, s2, s3, s4, s5⟩ := hS
  have hdet := h.2
  rw [Matrix.det_fin_two] at hdet
  have e : ∀ i j, S i j = ∑ k, (h : Matrix (Fin 2) (Fin 2) ℤ) i k * R k j := by
    intro i j; rw [← hh, Matrix.mul_apply]
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp only [Fin.sum_univ_two, r1, mul_zero, add_zero] at e00 e01 e10 e11
  set p := (h : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q := (h : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r := (h : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s := (h : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hr : r = 0 := by
    rw [s1] at e10
    rcases mul_eq_zero.mp e10.symm with h' | h'
    · exact h'
    · omega
  rw [hr] at hdet e11
  simp only [mul_zero, sub_zero, zero_mul, zero_add] at hdet e11
  have hp : p = 1 := by
    have hp0 : 0 < p := by
      by_contra hc; have hc := not_lt.mp hc; nlinarith
    exact Int.eq_one_of_mul_eq_one_right hp0.le hdet
  have hs : s = 1 := by rw [hp, one_mul] at hdet; exact hdet
  rw [hp, one_mul] at e00
  rw [hs, one_mul] at e11
  rw [hp, one_mul] at e01
  have hq : q = 0 := by
    rw [e11, e01] at s5
    rw [e01] at s4
    have h1 : q * R 1 1 < R 1 1 := by linarith
    have h2 : -R 1 1 < q * R 1 1 := by linarith
    have hd : 0 < R 1 1 := by linarith
    have : q < 1 := by nlinarith
    have : -1 < q := by nlinarith
    omega
  rw [hq, zero_mul, add_zero] at e01
  ext i j
  fin_cases i <;> fin_cases j
  · exact e00.symm
  · exact e01.symm
  · simp [r1, s1]
  · exact e11.symm

theorem card_reps (m : ℕ) (hm : 0 < m) :
    Set.ncard {R | Rep m R} = ∑ d ∈ m.divisors, d := by
  let F : (Σ _ : ℕ, ℕ) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun x => !![((m / x.1 : ℕ) : ℤ), (x.2 : ℤ); 0, (x.1 : ℤ)]
  let T := m.divisors.sigma fun d => Finset.range d
  have hset : {R | Rep m R} = ↑(T.image F) := by
    ext R
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, T,
      Finset.mem_sigma, Nat.mem_divisors, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have hd : 0 < R 1 1 := by
        by_contra h; have h := not_lt.mp h; nlinarith
      refine ⟨⟨(R 1 1).toNat, (R 0 1).toNat⟩, ⟨⟨?_, hm.ne'⟩, ?_⟩, ?_⟩
      · refine ⟨(R 0 0).toNat, ?_⟩
        zify; rw [Int.toNat_of_nonneg h2.le, Int.toNat_of_nonneg hd.le, ← h3]; ring
      · simp only; zify; rw [Int.toNat_of_nonneg h4, Int.toNat_of_nonneg hd.le]; exact h5
      · have hdiv : ((m / (R 1 1).toNat : ℕ) : ℤ) = R 0 0 := by
          have hne : (R 1 1).toNat ≠ 0 := by omega
          have : m = (R 0 0).toNat * (R 1 1).toNat := by
            zify; rw [Int.toNat_of_nonneg h2.le, Int.toNat_of_nonneg hd.le, ← h3]
          rw [this, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hne)]
          simp [h2.le]
        ext i j
        fin_cases i <;> fin_cases j
        · simpa [F] using hdiv
        · simp [F, h4]
        · simp [F, h1]
        · simp [F, hd.le]
    · rintro ⟨⟨d, b⟩, ⟨⟨hdm, -⟩, hb⟩, rfl⟩
      simp only at hdm hb
      have hd : 0 < d := by omega
      have hq : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdm) hd
      refine ⟨by simp [F], by simp [F]; omega, ?_, by simp [F], by simp [F]; omega⟩
      simp only [F, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      exact_mod_cast Nat.div_mul_cancel hdm
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_sigma]
  · simp
  · rintro ⟨d, b⟩ _ ⟨d', b'⟩ _ hF
    have e1 := congrFun (congrFun hF 1) 1
    have e2 := congrFun (congrFun hF 0) 1
    simp [F] at e1 e2
    subst e1; subst e2; rfl

end W9_300692

theorem OMA.solution : type_of% @OMA.S_mo_300692_c2.main := by
  intro m hm
  refine ⟨fun M hM => ?_, W9_300692.card_reps m hm⟩
  obtain ⟨g, hg⟩ := W9_300692.exists_rep m (by exact_mod_cast hm) M hM
  refine ⟨(g : Matrix (Fin 2) (Fin 2) ℤ) * M, ⟨hg, g, rfl⟩, ?_⟩
  rintro R ⟨hR, g', hg'⟩
  have := W9_300692.rep_unique m _ R hg hR (g' * g⁻¹) (by
    rw [← hg', Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ),
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_mul])
  exact this.symm
