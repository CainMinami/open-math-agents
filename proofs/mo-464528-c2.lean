import OMAStatements.S_mo_464528_c2

open Polynomial OMA.S_mo_464528_c2

namespace GraphBound

variable {p : ℕ} [Fact p.Prime]

private theorem primitiveDegree {h : ℤ_[p][X]} {d : ℕ}
    (hn : h.map PadicInt.toZMod ≠ 0) :
    HasWDeg h d ↔ (h.map PadicInt.toZMod).natDegree = d := by
  constructor
  · rintro ⟨c, q, _, rfl, _, hd⟩
    rw [Polynomial.map_mul, map_C] at hn ⊢
    have hc : PadicInt.toZMod c ≠ 0 := by
      intro e
      simp [e] at hn
    rw [natDegree_C_mul hc, hd]
  · intro hd
    exact ⟨1, h, one_ne_zero, by simp, hn, hd⟩

private theorem line_le (a b : ZMod p) :
    (C a * X + C b).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_mul_le.trans (by simp))) (by simp)

private theorem forward {F : ℤ_[p][X]} (hf : F.map PadicInt.toZMod = X ^ 2)
    (a b : ℤ_[p]) (d : ℕ) :
    HasWDeg (C a * X + C b - F) d ↔ 2 = d := by
  have hd : ((C a * X + C b - F).map PadicInt.toZMod).natDegree = 2 := by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, hf]
    rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (line_le _ _) (by decide)
  have hn : (C a * X + C b - F).map PadicInt.toZMod ≠ 0 := by
    intro e
    simp [e] at hd
  rw [primitiveDegree hn, hd]

private theorem graph {F : ℤ_[p][X]} (hf : F.map PadicInt.toZMod = X ^ 2) :
    IsGreatest (lineDegrees F) 2 := by
  refine ⟨⟨0, 0, Or.inl ((forward hf 0 0 2).mpr rfl)⟩, ?_⟩
  rintro d ⟨a, b, h | h⟩
  · exact ((forward hf a b d).mp h).ge
  · let L := C (PadicInt.toZMod a) * X + C (PadicInt.toZMod b)
    have hm : (X - F.comp (C a * X + C b)).map PadicInt.toZMod = X - L ^ 2 := by
      simp [Polynomial.map_comp, hf, L]
    have hn : (X - F.comp (C a * X + C b)).map PadicInt.toZMod ≠ 0 := by
      rw [hm]
      intro e
      have he := congrArg Polynomial.natDegree (sub_eq_zero.mp e)
      rw [natDegree_X, natDegree_pow] at he
      omega
    rw [primitiveDegree hn, hm] at h
    rw [← h]
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_X, natDegree_pow]
    have : L.natDegree ≤ 1 := line_le _ _
    omega

end GraphBound

theorem OMA.solution : type_of% @OMA.S_mo_464528_c2.main := by
  intro p hp N
  have h : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨X ^ 2 + C (p : ℤ_[p]) * X ^ (N+1), X ^ 2,
    GraphBound.graph (by simp), GraphBound.graph (by simp), ?_⟩
  rw [add_sub_cancel_left, roots_C_mul _ h, roots_X_pow]
  exact ⟨mul_ne_zero (C_ne_zero.mpr h) (pow_ne_zero _ X_ne_zero), by simp⟩
