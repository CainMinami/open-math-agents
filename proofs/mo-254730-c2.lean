import OMAStatements.S_mo_254730_c2
open OMA.S_mo_254730_c2
noncomputable section
namespace LangBox
def chi (z : Fin 3 → ℂ) (x : ℂ) : Multiplicative Grid →* ℂ where
  toFun k := Complex.exp (x * point z k.toAdd)
  map_one' := by simp [point]
  map_mul' k l := by
    simp [point, add_mul, Finset.sum_add_distrib, mul_add, Complex.exp_add]

lemma freq_inj {b : Fin 2 → ℂ} (hb : LinearIndependent ℚ b) (r : ℕ) :
    Function.Injective (freq (r := r) b) := by
  intro p q h
  have hh := Fintype.linearIndependent_iff.mp hb
    (fun i => ((p i).val : ℚ) - (q i).val) (by
      simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast]
      unfold freq at h
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intros
      ring)
  funext i
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp (hh i)

lemma chi_inj {z : Fin 3 → ℂ} (hz : LinearIndependent ℚ z) :
    Function.Injective (chi z) := by
  intro x y h
  by_contra hxy
  have per (j : Fin 3) : ∃ n : ℤ, (x-y)*z j = n * (2 * Real.pi * Complex.I) := by
    apply Complex.exp_eq_one_iff.mp
    rw [sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    have e := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single j 1 : Grid))
    simpa [chi, point, Pi.single_apply, ite_mul] using e
  obtain ⟨n, hn⟩ := per 0
  obtain ⟨m, hm⟩ := per 1
  have rel : (m : ℂ) * z 0 - n * z 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination (m : ℂ) * hn - (n : ℂ) * hm
  have van := Fintype.linearIndependent_iff.mp hz ![(m : ℚ), -(n : ℚ), 0] (by
    simpa [Fin.sum_univ_succ, Rat.smul_def, sub_eq_add_neg] using rel)
  have hn0 : n = 0 := by simpa using van 1
  rw [hn0, Int.cast_zero, zero_mul] at hn
  exact (mul_ne_zero (sub_ne_zero.mpr hxy) (hz.ne_zero 0)) hn


lemma largest {b : Fin 2 → ℂ} {z : Fin 3 → ℂ} (hb : LinearIndependent ℚ b)
    (hz : LinearIndependent ℚ z) {r : ℕ} (a : Modes r → ℤ) (ha : a ≠ 0) :
    ∃ s, lastBox z (auxF b a) s := by
  classical
  have ex : ∃ s : ℕ, ¬ box z (auxF b a) (s+1) := by
    by_contra! allbox
    have li := (linearIndependent_monoidHom (Multiplicative Grid) ℂ).comp
      (fun p : Modes r => chi z (freq b p)) ((chi_inj hz).comp (freq_inj hb r))
    have eqn := Fintype.linearIndependent_iff.mp li
      (fun p => (a p : ℂ) * Complex.exp (freq b p * point z 1)) (by
        funext k
        have e := allbox (Finset.univ.sup k.toAdd) k.toAdd
          (fun j => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)))
        rw [add_comm] at e
        simpa [Finset.sum_apply, Function.comp_def, chi, auxF, point, add_mul,
          Finset.sum_add_distrib, mul_add, Complex.exp_add, mul_assoc] using e)
    apply ha
    funext p
    exact_mod_cast (mul_eq_zero.mp (eqn p)).resolve_right (Complex.exp_ne_zero _)
  let s := Nat.find ex
  have fail : ¬ box z (auxF b a) (s+1) := Nat.find_spec ex
  have ok : box z (auxF b a) s := by
    cases hs : s with
    | zero => exact fun k hk => False.elim (Nat.not_lt_zero _ (hk 0))
    | succ t =>
      have ht : t < Nat.find ex := by change t < s; omega
      exact not_not.mp (Nat.find_min ex ht)
  unfold box at fail
  push Not at fail
  obtain ⟨k, hk, hne⟩ := fail
  refine ⟨s, ⟨ok, ?_⟩, k, fun j => Nat.le_of_lt_succ (hk j), ?_, hne⟩
  · intro t ht
    by_contra! h
    exact hne (ht k (fun j => lt_of_lt_of_le (hk j) h))
  · by_contra! h
    exact hne (ok k (fun j => by specialize h j; specialize hk j; omega))


lemma initial {m : ℕ} {u : Fin 2 → Fin 3 → ℤ} {a : Modes ((2*m)^3) → ℤ}
    (ha : (systemMatrix m u).mulVec a = 0)
    {b : Fin 2 → ℂ} {z : Fin 3 → ℂ}
    (hu : ∀ i j, Complex.exp (b i * z j) = (u i j : ℂ)) :
    box z (auxF b a) (m^2) := by
  intro k hk
  let l : Fin 3 → Fin (m^2) := fun j => ⟨k j, hk j⟩
  have e := congrArg (fun t : ℤ => (t : ℂ)) (congrFun ha l)
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Int.cast_sum, Int.cast_mul,
    Int.cast_zero] at e
  unfold auxF
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro p _
  rw [mul_comm]
  congr 1
  simp only [freq, point, Finset.sum_mul, Finset.mul_sum, Complex.exp_sum,
    systemMatrix, Int.cast_prod, Int.cast_pow, ← hu, ← Complex.exp_nat_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp [l]
  <;> ring_nf

end LangBox
open LangBox
theorem OMA.solution : type_of% @OMA.S_mo_254730_c2.main := by
  refine ⟨fun _ _ hb hz _ a ha => largest hb hz a ha, ?_, ?_, ?_⟩
  · intro m hm u
    have hc : Fintype.card (Fin 3 → Fin (m^2)) < Fintype.card (Modes ((2*m)^3)) := by
      simp only [Modes, Fintype.card_fun, Fintype.card_fin]
      ring_nf
      nlinarith [show 0 < m ^ 6 by positivity]
    obtain ⟨a, ha, hzero, hbound⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le
      (systemMatrix m u) hc (by simp; positivity)
    refine ⟨a, ha, hzero, hbound, ?_⟩
    intro b z hb hz hu
    obtain ⟨s, hs⟩ := largest hb hz a ha
    exact ⟨s, hs.1.2 (initial hzero hu), hs⟩
  · rintro a ha ⟨A, hA⟩
    refine ⟨Real.exp (|A| + 1), Real.one_lt_exp_iff.mpr (by positivity), ?_⟩
    intro s hs
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.le_log_iff_exp_le (ha s hs)]
    have h := (abs_le.mp (hA s hs)).1
    rw [mul_neg]
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (show A ≤ |A| + 1 by linarith [le_abs_self A]) (by positivity))) h
  · refine ⟨fun s => Real.exp (-(s : ℝ) * (s : ℝ) ^ (5 / 2 : ℝ)),
      fun _ _ => Real.exp_pos _, ?_, ?_⟩
    · intro s hs
      rw [Real.log_exp]
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)) (by positivity)
    · rintro ⟨C, hC, h⟩
      obtain ⟨s, hs⟩ := exists_nat_gt (max (Real.log C) 0)
      obtain ⟨hlt, hp⟩ := max_lt_iff.mp hs
      specialize h s (by exact_mod_cast (show 0 < (s : ℝ) from hp))
      rw [Real.rpow_def_of_pos hC, Real.exp_le_exp, mul_neg, ← neg_mul] at h
      exact (not_le_of_gt (mul_lt_mul_of_pos_right (neg_lt_neg hlt)
        (Real.rpow_pos_of_pos hp (5 / 2 : ℝ)))) h
end
