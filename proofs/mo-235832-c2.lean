import OMAStatements.S_mo_235832_c2
open scoped ComplexInnerProductSpace ContDiff
open Complex OMA.S_mo_235832_c2
namespace WeightedFS
variable {n : ℕ} {N : V n}

lemma orth (h : N ≠ 0) (u : V n) : ⟪N,horizontal N u⟫ = 0 := by
  rw [horizontal, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.mpr h), sub_self]

lemma shift (h : N ≠ 0) (u : V n) (a : ℂ) :
    horizontal N (u + a • N) = horizontal N u := by
  have d : ⟪N,N⟫ ≠ 0 := inner_self_ne_zero.mpr h
  rw [horizontal, inner_add_right, inner_smul_right, add_div, mul_div_cancel_right₀ _ d,
    add_smul, horizontal]
  abel

lemma scale (N u : V n) (a : ℂ) : horizontal N (a • u) = a • horizontal N u := by
  rw [horizontal, inner_smul_right, mul_div_assoc, mul_smul, horizontal, smul_sub]

lemma unitary (w : Fin (n+1) → ℕ) (t : ℂ) (ht : ‖t‖ = 1) (u v : V n) :
    ⟪act w t u, act w t v⟫ = ⟪u,v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change ⟪(t ^ w j) • u j, (t ^ w j) • v j⟫ = ⟪u j,v j⟫
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (starRingEnd ℂ _),
    Complex.mul_conj, normSq_eq_norm_sq, norm_pow, ht]
  simp

lemma diff (w : Fin (n+1) → ℕ) (z u : V n) :
    HasDerivAt (fun r : ℝ => moment w (z + r • u)) (2 * ⟪normal w z,u⟫.re) 0 := by
  have aux (j : Fin (n+1)) := (((hasDerivAt_id' (0 : ℝ)).smul_const (u j)).const_add (z j)).norm_sq
  have e := HasDerivAt.sum (u := Finset.univ) (fun j _ => (aux j).const_mul (w j : ℝ))
  rw [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
  simp only [one_smul, zero_smul, add_zero] at e
  convert e using 1 <;> try rfl
  · ext r
    simp [moment, Finset.sum_apply]
  · apply Finset.sum_congr rfl
    intro j _
    change 2 * ⟪(w j : ℂ) • z j, u j⟫.re = _
    rw [inner_smul_left, real_inner_eq_re_inner ℂ]
    simp
    ring

lemma decomp (N u : V n) (hu : ⟪N,u⟫.re = 0) :
    ∃ r : ℝ, u = horizontal N u + (r * I : ℂ) • N := by
  let a := ⟪N,u⟫ / ⟪N,N⟫
  have ha : a.re = 0 := by
    simp [a, Complex.div_re, hu, inner_self_eq_norm_sq_to_K, pow_two]
  have eq : (a.im : ℂ) * I = a := by
    apply Complex.ext <;> simp [ha]
  exact ⟨a.im, by rw [eq, horizontal]; exact (sub_add_cancel _ _).symm⟩

lemma dropRight (h : N ≠ 0) (u v : V n) :
    ⟪horizontal N u,horizontal N v⟫ = ⟪horizontal N u,v⟫ := by
  have e : ⟪horizontal N u,N⟫ = 0 := by rw [← inner_conj_symm, orth h, map_zero]
  conv_lhs => rhs; unfold horizontal
  rw [inner_sub_right, inner_smul_right, e, mul_zero, sub_zero]

lemma pull (h : N ≠ 0) (u v : V n) (hu : ⟪N,u⟫.re = 0) (hv : ⟪N,v⟫.re = 0) :
    ⟪horizontal N u,horizontal N v⟫.im = ⟪u,v⟫.im := by
  rw [dropRight h]
  obtain ⟨r,hr⟩ := decomp N u hu
  conv_rhs => rw [hr, inner_add_left, inner_smul_left]
  simp [hv]

lemma pos (h : N ≠ 0) (u : V n) :
    0 < ⟪horizontal N u,horizontal N (I • u)⟫.im ↔ ¬ ∃ a : ℂ, u = a • N := by
  rw [scale, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  simp only [I_mul_im]
  constructor
  · rintro hp ⟨a,rfl⟩
    have e := shift h 0 a
    simp [show horizontal N 0 = 0 by simp [horizontal]] at e
    simp [e] at hp
  · intro hn
    have ne : horizontal N u ≠ 0 := fun he => hn ⟨_, sub_eq_zero.mp he⟩
    exact pow_pos (norm_pos_iff.mpr ne) _

end WeightedFS
open WeightedFS

theorem OMA.solution : type_of% @OMA.S_mo_235832_c2.main := by
  intro n w hw c hc z hz
  let N := normal w z
  have h : N ≠ 0 := by
    intro e
    have ez (j : Fin (n+1)) : z j = 0 := by
      have eq : (w j : ℂ) * z j = 0 := congrArg (fun p : V n => p j) e
      exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast (hw j).ne')
    simp [moment, ez] at hz
    exact hc.ne hz
  refine ⟨h, ?_, diff w z, fun u => ⟨orth h u, decomp N u⟩, ?_, pull h, ?_, ?_, pos h⟩
  · intro u v
    let L : V n →ₗ[ℂ] V n :=
      { toFun := normal w
        map_add' := by
          intro x y
          ext j : 1
          simp [normal, mul_add]
        map_smul' := by
          intro a x
          ext j : 1
          simp [normal, mul_left_comm] }
    let A := L.toContinuousLinearMap.restrictScalars ℝ
    have d : ⟪A z,A z⟫ ≠ 0 := inner_self_ne_zero.mpr h
    change ContDiffAt ℝ _ (fun p => Complex.imCLM ⟪horizontal (A p) u,horizontal (A p) v⟫) z
    have ha : ContDiffAt ℝ ∞ A z := A.contDiff.contDiffAt
    have hh (x : V n) : ContDiffAt ℝ ∞ (fun p => horizontal (A p) x) z := by
      have hcst : ContDiffAt ℝ ∞ (fun _ : V n => x) z := contDiffAt_const
      have hi := (ha.inner ℂ ha).inv d
      simp only [horizontal, div_eq_mul_inv]
      exact hcst.sub (((ha.inner ℂ hcst).mul hi).smul ha)
    exact Complex.imCLM.contDiff.contDiffAt.comp z ((hh u).inner ℂ (hh v))
  · intro t ht
    have en : normal w (act w t z) = act w t N := by
      ext j : 1
      change (w j : ℂ) * (t ^ w j * z j) = t ^ w j * ((w j : ℂ) * z j)
      ring
    have hn : act w t N ≠ 0 := by
      apply inner_self_ne_zero (𝕜 := ℂ) |>.mp
      rw [unitary w t ht]
      exact inner_self_ne_zero.mpr h
    have eq (u : V n) : horizontal (act w t N) (act w t u) = act w t (horizontal N u) := by
      rw [horizontal, unitary w t ht, unitary w t ht]
      ext j : 1
      simp [horizontal, act]
      ring
    constructor
    · simpa [moment, act, norm_mul, norm_pow, ht] using hz
    · intro u v a b
      unfold fs
      rw [en, shift hn, shift hn, eq, eq, unitary w t ht]
  · intro u v
    unfold fs
    constructor
    · rw [← inner_conj_symm, Complex.conj_im]
    · rw [scale, scale, inner_smul_left, inner_smul_right, ← mul_assoc]
      simp
  · intro u v x r
    unfold fs
    rw [dropRight h, dropRight h, dropRight h, inner_add_right, ← Complex.coe_smul,
      inner_smul_right]
    simp
