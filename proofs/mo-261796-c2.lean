import OMAStatements.S_mo_261796_c2

open Matrix Finset
namespace OMA.S_mo_261796_c2
variable {m d : ℕ} {A : Matrix (Pair d) (Pair d) ℂ}

private def get (p : Sites m) (x : Word m d) : Pair d := (x p.val.1, x p.val.2)
private def put (p : Sites m) (x : Word m d) (b : Pair d) : Word m d :=
  fun k => if k = p.val.1 then b.1 else if k = p.val.2 then b.2 else x k

@[simp] private lemma get_put (p : Sites m) (x : Word m d) (b : Pair d) :
    get p (put p x b) = b := by simp [get, put, p.property.symm]

private def exchange (p : Sites m) : Equiv.Perm (Word m d × Pair d) :=
  let f : Word m d × Pair d → Word m d × Pair d := fun z => (put p z.1 z.2, get p z.1)
  have hi : Function.Involutive f := by
    rintro ⟨x,b⟩
    apply Prod.ext
    · change put p (put p x b) (get p x) = x
      funext k
      simp only [put, get]
      split_ifs with h g <;> simp_all
    · exact get_put p x b
  ⟨f,f,hi,hi⟩

private lemma resample (p : Sites m) {R : Type} [AddCommMonoid R] (f : Word m d → R) :
    (∑ x, ∑ b : Pair d, f (put p x b)) = ∑ x, ∑ _ : Pair d, f x := by
  have he := Equiv.sum_comp (exchange (d := d) p) (fun z : Word m d × Pair d => f z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  exact he

private lemma herm (h : A.IsHermitian) (p : Sites m) : (lift A p).IsHermitian := by
  ext x y
  rw [conjTranspose_apply]
  have e : (∀ k, k ≠ p.val.1 → k ≠ p.val.2 → y k = x k) ↔
      (∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k) :=
    ⟨fun g k a b => (g k a b).symm, fun g k a b => (g k a b).symm⟩
  simp only [lift, e, apply_ite star, h.apply, star_zero]

private lemma row (A : Matrix (Pair d) (Pair d) ℂ) (p : Sites m) (x : Word m d) :
    ∑ y, ‖lift A p x y‖^2 = ∑ b, ‖A (get p x) b‖^2 := by
  symm
  have hp (b : Pair d) : lift A p x (put p x b) = A (get p x) b := by
    simp +contextual [lift, put, get, p.property.symm]
  apply sum_bij_ne_zero (fun b _ _ => put p x b)
  · intros; exact mem_univ _
  · intro b _ _ c _ _ e
    simpa using congrArg (get p) e
  · intro y _ hy
    have e : put p x (get p y) = y := by
      have hh : ∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k := by
        by_contra hn
        simp [lift, hn] at hy
      funext k
      simp only [put, get]
      split_ifs with h g
      · rw [h]
      · rw [g]
      · exact hh k h g
    refine ⟨get p y, mem_univ _, ?_, e⟩
    rwa [← hp, e]
  · intros; rw [hp]


private lemma energy {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} (h : M.IsHermitian) :
    (M * M).trace.re = ∑ i, ∑ j, ‖M i j‖^2 := by
  simp only [trace, diag_apply, mul_apply, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← h.apply j i]
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma localEnergy (h : A.IsHermitian) (p : Sites m) :
    (d : ℝ)^2 * (lift A p * lift A p).trace.re =
      (d : ℝ)^m * ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [energy (herm h p)]
  simp_rw [row]
  have e := resample p (fun x : Word m d => ∑ j, ‖A (get p x) j‖^2)
  simpa [Pair, Word, Fintype.card_fun, pow_two, ← mul_sum] using e.symm

private lemma apart (ht : A.trace = 0) (p q : Sites m)
    (a : p.val.1 ≠ q.val.1) (b : p.val.1 ≠ q.val.2)
    (c : p.val.2 ≠ q.val.1) (e : p.val.2 ≠ q.val.2) (hd : 0 < d) :
    (lift A p * lift A q).trace = 0 := by
  have diag (r : Sites m) (x : Word m d) : lift A r x x = A (get r x) (get r x) := by
    simp [lift, get]
  have off (x y : Word m d) (hne : y ≠ x) : lift A p x y * lift A q y x = 0 := by
    unfold lift
    split_ifs with hp hq
    · exfalso
      apply hne
      funext k
      by_cases h : k = p.val.1
      · subst k; exact hq _ a b
      by_cases g : k = p.val.2
      · subst k; exact hq _ c e
      exact (hp k h g).symm
    all_goals simp
  have aux (x : Word m d) : (lift A p * lift A q) x x =
      A (get p x) (get p x) * A (get q x) (get q x) := by
    rw [mul_apply, sum_eq_single x, diag, diag]
    · exact fun y _ hy => off x y hy
    · simp
  simp only [trace, diag_apply, aux]
  have g (x : Word m d) (z : Pair d) : get q (put p x z) = get q x := by
    simp [get, put, a.symm,b.symm,c.symm,e.symm]
  have he := resample p (fun x : Word m d => A (get p x) (get p x) * A (get q x) (get q x))
  have hz : ∑ z, A z z = 0 := ht
  conv_lhs at he => simp only [get_put, g, ← sum_mul, hz, zero_mul, sum_const_zero]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by simp [Pair]; positivity)

private lemma spectral {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (h : M.IsHermitian) :
    (∑ i, |h.eigenvalues i|)^2 ≤ (Fintype.card ι : ℝ) * (M * M).trace.re := by
  have e : (M * M).trace.re = ∑ i, h.eigenvalues i ^ 2 := by
    conv_lhs => rw [h.spectral_theorem, ← map_mul, diagonal_mul_diagonal,
      Unitary.conjStarAlgAut_apply, trace_mul_cycle]
    simp [Matrix.trace, pow_two]
  rw [e]
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) (fun i => |h.eigenvalues i|)

private lemma cross {ι : Type} [Fintype ι] {M N : Matrix ι ι ℂ} (h : M.IsHermitian)
    (g : N.IsHermitian) :
    2 * (M * N).trace.re ≤ (M * M).trace.re + (N * N).trace.re := by
  have pos : 0 ≤ ((M-N)*(M-N)).trace.re := by
    rw [energy (h.sub g)]
    positivity
  rw [sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub, trace_mul_comm N M] at pos
  simp only [Complex.sub_re] at pos
  linarith

private lemma count (m : ℕ) :
    (Fintype.card (Sites m) : ℝ) = (m : ℝ) * (m - 1) := by
  have e : (Fintype.card (Sites m) : ℝ) =
      ∑ q : Fin m × Fin m, if q.1 ≠ q.2 then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp [Sites, Fintype.card_subtype]
  rw [e, Fintype.sum_prod_type]
  have f (i j : Fin m) : (if i ≠ j then (1 : ℝ) else 0) =
      1 - (if i = j then 1 else 0) := by split_ifs <;> simp_all
  simp [f, sum_sub_distrib]
  ring

private def weight (p : Sites m) (q : Fin m × Fin m) : ℝ :=
  (if p.val.1 = q.1 then 1 else 0) + (if p.val.1 = q.2 then 1 else 0) +
  (if p.val.2 = q.1 then 1 else 0) + (if p.val.2 = q.2 then 1 else 0)

private lemma weights (p : Sites m) :
    ∑ q : Sites m, weight p q.val ≤ 4 * (m : ℝ) := by
  let s := univ.filter (fun q : Fin m × Fin m => q.1 ≠ q.2)
  rw [← sum_subtype s (by simp [s]) (weight p)]
  calc
    _ ≤ ∑ q, weight p q := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intros; unfold weight; positivity)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [weight, sum_add_distrib]
      simp [apply_ite Finset.card]
      ring

private lemma estimate (h : A.IsHermitian) (ht : A.trace = 0) (hd : 0 < d)
    (p q : Sites m) :
    (d : ℝ)^2 * (lift A p * lift A q).trace.re ≤
      weight p q.val * ((d : ℝ)^m * ∑ i, ∑ j, ‖A i j‖^2) := by
  by_cases hi : p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 ∨
      p.val.2 = q.val.1 ∨ p.val.2 = q.val.2
  · have hw : 1 ≤ weight p q.val := by
      unfold weight
      split_ifs <;> norm_num1
      all_goals tauto
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hw)
    have hc := mul_le_mul_of_nonneg_left (cross (herm h p) (herm h q)) (sq_nonneg (d : ℝ))
    rw [mul_add, localEnergy h p, localEnergy h q] at hc
    linarith
  · push Not at hi
    rw [apart ht p q hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hd]
    simp [weight, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]

private lemma total (h : A.IsHermitian) (ht : A.trace = 0) (hd : 0 < d) (m : ℕ) :
    (d : ℝ)^2 * ((∑ p : Sites m, lift A p) * (∑ p : Sites m, lift A p)).trace.re ≤
      ((m : ℝ) * (m - 1)) * (4 * m * ((d : ℝ)^m * ∑ i, ∑ j, ‖A i j‖^2)) := by
  let E := (d : ℝ)^m * ∑ i, ∑ j, ‖A i j‖^2
  have hh (p : Sites m) : ∑ q : Sites m, (d : ℝ)^2 * (lift A p * lift A q).trace.re ≤
      4 * m * E := by
    apply le_trans (sum_le_sum fun q _ => estimate h ht hd p q)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (weights p) (by positivity)
  have hh' := sum_le_sum (s := univ) (fun p _ => hh p)
  rw [sum_const, card_univ, nsmul_eq_mul, count] at hh'
  rw [Finset.sum_mul]
  conv_lhs => simp only [Finset.mul_sum, trace_sum, Complex.re_sum]
  exact hh'

private lemma scale {m D d E T S : ℝ} (hm : 1 < m) (hD : 0 < D) (hd : 0 < d)
    (h : d^2 * T ≤ m * (m-1) * (4 * m * (D * E)))
    (hs : S^2 ≤ D * ((m * (m-1))⁻¹ * ((m * (m-1))⁻¹ * T))) :
    (S / D)^2 ≤ 4 / (m-1) * (E / d^2) := by
  have hm' : 0 < m - 1 := by linarith
  have hm0 : 0 < m := by linarith
  rw [div_pow]
  apply le_trans (div_le_div_of_nonneg_right hs (sq_nonneg D))
  field_simp
  nlinarith only [h]


private lemma basic : ∀ (m d : ℕ) (A : Matrix (Pair d) (Pair d) ℂ),
    2 ≤ m → 0 < d → A.IsHermitian → A.trace = 0 → Bound A (average (m := m) A) := by
  intro m d A hm hd h ht
  have hh : (∑ p : Sites m, lift A p).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact sum_congr rfl (fun p _ => (herm h p).eq)
  have hb : (average (m := m) A).IsHermitian := hh.smul (by simp [IsSelfAdjoint])
  refine ⟨hb, ?_⟩
  have hs := spectral hb
  rw [show Fintype.card (Word m d) = d^m by simp [Word], Nat.cast_pow] at hs
  have he : ((average (m := m) A) * average A).trace.re =
      ((m : ℝ) * (m-1))⁻¹ * (((m : ℝ) * (m-1))⁻¹ *
      ((∑ p : Sites m, lift A p) * (∑ p : Sites m, lift A p)).trace.re) := by
    unfold average
    generalize ((m : ℝ) * (m-1))⁻¹ = r
    simp [trace_smul]
  rw [he] at hs
  exact scale (by exact_mod_cast (show 1 < m from hm)) (by positivity) (by positivity)
    (total h ht hd m) hs

private lemma shift (hm : 2 ≤ m) (r : ℝ) :
    average (m := m) (A - r • 1) = average (m := m) A - r • 1 := by
  have aux (p : Sites m) : lift (A - r • 1) p = lift A p - r • 1 := by
    ext x y
    by_cases e : x = y
    · subst y; simp [lift]
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne e, smul_zero, sub_zero]
    unfold lift
    split
    · next hp =>
        have ne : (x p.val.1, x p.val.2) ≠ (y p.val.1, y p.val.2) := by
          intro eq
          apply e
          funext k
          by_cases a : k = p.val.1
          · subst k; exact congrArg Prod.fst eq
          by_cases b : k = p.val.2
          · subst k; exact congrArg Prod.snd eq
          exact hp k a b
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne ne, smul_zero, sub_zero]
    · rfl
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have hn : (m : ℝ) * (m-1) ≠ 0 := by positivity
  unfold average
  simp only [aux, sum_sub_distrib, sum_const, card_univ, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, count, inv_smul_smul₀ hn]

end OMA.S_mo_261796_c2
open OMA.S_mo_261796_c2

theorem OMA.solution : type_of% @OMA.S_mo_261796_c2.main := by
  intro m d A hm hd h
  refine ⟨basic m d A hm hd h, ?_⟩
  intro hp
  have ht : A.trace = (d : ℂ) := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [diag_apply]
    rcases hp with hp | hp
    · simp [hp]
    · rw [sum_comm]
      simp [hp]
  rw [← shift hm]
  apply basic m d _ hm hd
  · exact h.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  · rw [trace_sub, ht, trace_smul, trace_one]
    have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp [Pair, Complex.real_smul]
    field_simp
    ring
