import OMAStatements.S_mo_456764_c2

open Finset PowerSeries
namespace OMA.S_mo_456764_c2

private theorem finiteBlocks (m s : ℕ) (b : Bool) : Finite (Blocks m s b) := by
  induction s using Nat.strong_induction_on generalizing b with
  | h s ih =>
    rw [Blocks]
    have : ∀ r : Fin s, Finite (Blocks m r.val (!b)) := fun r => ih r.val r.isLt _
    cases b <;> simp only [Last, Bool.false_eq_true, if_false, if_true] <;> infer_instance

/- p 是带上界的字的计数。S 和 D 分别是 p 和 d 的指数生成函数。
用 S · D = S′ 比较系数，全程无需除以 m，因此也适用于 m = 0。 -/
private def p (m n : ℕ) : ℚ := ∑ i : Fin m, (i.val : ℚ) ^ n

private def d (m n : ℕ) : ℚ :=
  ((m : ℚ) ^ (n+1) - 1) * bernoulli' (n+1) / (n+1 : ℚ)

private noncomputable def S (m : ℕ) : ℚ⟦X⟧ := ∑ i ∈ range m, exp ℚ ^ i

private noncomputable def D (m : ℕ) : ℚ⟦X⟧ := mk fun n => d m n / n.factorial

private theorem coeffS (m n : ℕ) : coeff n (S m) = p m n / n.factorial := by
  rw [S, exp_pow_sum, coeff_mk, p, Fin.sum_univ_eq_sum_range (fun i => (i : ℚ) ^ n)]
  simp [div_eq_mul_inv, sum_mul]

private theorem shifted (m : ℕ) :
    X * D m = rescale (m : ℚ) (bernoulli'PowerSeries ℚ) - bernoulli'PowerSeries ℚ := by
  ext n
  cases n with
  | zero => rw [map_sub, coeff_rescale, pow_zero, one_mul, sub_self, coeff_zero_X_mul]
  | succ n =>
    rw [coeff_succ_X_mul, D, coeff_mk, map_sub, coeff_rescale]
    simp only [bernoulli'PowerSeries, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
      d, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv, mul_inv_rev]
    ring

private theorem diffGeom (m : ℕ) :
    derivative ℚ (S m) * (exp ℚ - 1) =
      (m : ℚ⟦X⟧) * exp ℚ ^ m - S m * exp ℚ := by
  have h := congrArg (derivative ℚ) (show S m * (exp ℚ - 1) = exp ℚ ^ m - 1 from
    geom_sum_mul (exp ℚ) m)
  rw [Derivation.leibniz, map_sub, map_sub, derivative_pow, derivative_exp,
    derivative_one, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul] at h
  have e : (m : ℚ⟦X⟧) * exp ℚ ^ (m - 1) * exp ℚ = (m : ℚ⟦X⟧) * exp ℚ ^ m := by
    cases m with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one, mul_assoc, ← pow_succ]
  rw [e] at h
  exact sub_eq_of_eq_add' (by rw [h.symm]; ring) |>.symm

private theorem product (m : ℕ) : D m * S m = derivative ℚ (S m) := by
  have he : exp ℚ - 1 ≠ 0 := by
    simp only [exp, PowerSeries.ext_iff, Ne, not_forall]
    use 1
    simp
  have hb := congrArg (rescale (m : ℚ)) (bernoulli'PowerSeries_mul_exp_sub_one ℚ)
  rw [map_mul, map_sub, map_one, map_mul, rescale_X, ← exp_pow_eq_rescale_exp,
    map_natCast] at hb
  apply X_mul_cancel
  apply mul_right_cancel₀ he
  rw [← mul_assoc X, shifted, mul_assoc X, diffGeom]
  calc
    _ = rescale (m : ℚ) (bernoulli'PowerSeries ℚ) * (exp ℚ ^ m - 1) -
        bernoulli'PowerSeries ℚ * (exp ℚ - 1) * S m := by
      rw [← geom_sum_mul (exp ℚ) m]
      unfold S
      ring
    _ = _ := by rw [hb, bernoulli'PowerSeries_mul_exp_sub_one]; ring

private theorem convolution (m n : ℕ) :
    (∑ j ∈ range (n+1), d m j * n.choose j * p m (n-j)) = p m (n+1) := by
  have h := congrArg (coeff n) (product m)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (D m) * coeff j (S m)), coeff_derivative, coeffS] at h
  have hn : ∀ i : ℕ, (i.factorial : ℚ) ≠ 0 := fun i => by exact_mod_cast Nat.factorial_ne_zero i
  calc
    _ = (∑ j ∈ range n.succ, coeff j (D m) * coeff (n-j) (S m)) * n.factorial := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [D, coeff_mk, coeffS]
      have e : (n.choose j : ℚ) * j.factorial * (n-j).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hj))
      rw [← e]
      field_simp
    _ = _ := by
      rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp

private theorem pZero (m : ℕ) : p m 0 = m := by simp [p]

private theorem firstMoment (m : ℕ) : d m 0 * m = p m 1 := by
  simpa [pZero] using convolution m 0

private theorem oddTerms (f : ℕ → ℚ) (hf : ∀ r, f (2*(r+1)) = 0) (s : ℕ) :
    ∑ j ∈ range (2*s+1), f j = f 0 + ∑ r : Fin s, f (2*r+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun r => f (2*r+1))]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ f, hf, show 2*(s+1) = 2*s+1+1 by omega,
      sum_range_succ f, ih, sum_range_succ (fun r => f (2*r+1))]
    ring

private def term (m s j : ℕ) : ℚ :=
  d m j * (2*s+1).choose j * p m (2*s+1-j)

/- 只取 2s+1 次项。正偶数下标的 d 都消失，留下首项、各个真子集项和末项。 -/
private theorem recurrence (m s : ℕ) :
    d m 0 * p m (2*s+1) + (∑ r : Fin s, term m s (2*r.val+1)) +
      d m (2*s+1) * m = p m (2*s+2) := by
  have h : ∑ j ∈ range (2*s+1+1), term m s j = p m (2*s+2) := convolution m (2*s+1)
  have hz (r : ℕ) : term m s (2*(r+1)) = 0 := by
    have hodd : Odd (2*(r+1)+1) := ⟨r+1, rfl⟩
    simp only [term, d, bernoulli'_eq_zero_of_odd hodd (by omega), mul_zero, zero_div, zero_mul]
  rw [sum_range_succ, oddTerms _ hz] at h
  simpa only [term, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
    Nat.choose_self, Nat.sub_self, pZero] using h

private theorem cardWord (m n : ℕ) : (Nat.card (Word m n) : ℚ) = p m n := by
  simp only [Word, Nat.card_sigma, Nat.card_fun, Nat.card_fin, Nat.cast_sum, Nat.cast_pow, p]

private theorem cardLast (m s : ℕ) :
    (Nat.card (Last m s true) : ℚ) - Nat.card (Last m s false) =
      (m : ℚ)^s * (p m (2*s+2) * m - p m (2*s+1) * p m 1) := by
  simp only [Last, if_true, Bool.false_eq_true, if_false, Nat.card_prod, Nat.card_fun,
    Nat.card_fin, Nat.cast_mul, Nat.cast_pow, cardWord, pZero]
  ring

private theorem cardStep (m s r : ℕ) :
    (Nat.card (Step m s r) : ℚ) = ((2*s+1).choose (2*r+1) : ℚ) *
      (p m (2*s+1-(2*r+1)) * (m : ℚ)^(s-r-1)) := by
  simp only [Step, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.cast_mul,
    Nat.cast_pow, cardWord]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

private theorem cardBlocks (m s : ℕ) (b : Bool) :
    (Nat.card (Blocks m s b) : ℚ) = Nat.card (Last m s b) +
      ∑ r : Fin s, (Nat.card (Step m s r.val) : ℚ) * Nat.card (Blocks m r.val (!b)) := by
  have hf : ∀ r : Fin s, Finite (Blocks m r.val (!b)) := fun r => finiteBlocks _ _ _
  have hl : Finite (Last m s b) := by cases b <;> simp only [Last, Bool.false_eq_true,
      if_true, if_false] <;> infer_instance
  rw [Blocks, Nat.card_sum, Nat.card_sigma]
  simp only [Nat.card_prod, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]

private noncomputable def count (m s : ℕ) : ℚ :=
  (Nat.card (Blocks m s true) : ℚ) - Nat.card (Blocks m s false)

private theorem countRec (m s : ℕ) :
    count m s = (m : ℚ)^s * (p m (2*s+2) * m - p m (2*s+1) * p m 1) -
      ∑ r : Fin s, (Nat.card (Step m s r.val) : ℚ) * count m r.val := by
  rw [count, cardBlocks, cardBlocks, ← cardLast]
  simp only [Bool.not_true, Bool.not_false, count, mul_sub, sum_sub_distrib]
  ring

/- 每个递归项中，块的 s−r−1 个标记与子问题的 r+2 次幂合成 m^(s+1)。
它正好是把卷积递推变成带符号计数递推所需的公因子。 -/
private theorem countEq (m s : ℕ) :
    count m s = (m : ℚ)^(s+2) * d m (2*s+1) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hstep (r : Fin s) : (Nat.card (Step m s r.val) : ℚ) * count m r.val =
        (m : ℚ)^(s+1) * term m s (2*r.val+1) := by
      rw [cardStep, ih r.val r.isLt, term]
      have hp : (m : ℚ)^(s+1) = (m : ℚ)^(s-r.val-1) * (m : ℚ)^(r.val+2) := by
        rw [← pow_add, show s-r.val-1+(r.val+2) = s+1 by omega]
      rw [hp]
      ring
    rw [countRec, sum_congr rfl (fun r _ => hstep r), ← mul_sum, ← recurrence m s,
      ← firstMoment m]
    ring

private theorem natFormula (m s : ℕ) :
    count m s = (m : ℚ)^(s+1+1) * ((m : ℚ)^(2*(s+1)) - 1) *
      bernoulli (2*(s+1)) / (2*((s : ℚ)+1)) := by
  rw [countEq, d, ← bernoulli_eq_bernoulli'_of_ne_one (by omega : 2*s+1+1 ≠ 1),
    show 2*s+1+1 = 2*(s+1) by omega]
  push_cast
  ring

end OMA.S_mo_456764_c2

open OMA.S_mo_456764_c2

theorem OMA.solution : type_of% @OMA.S_mo_456764_c2.main := by
  intro k hk a
  refine ⟨finiteBlocks _ _, ?_⟩
  have hp : (a : ℚ)^(k+1) = (a.sign : ℚ)^(k+1) * (a.natAbs : ℚ)^(k+1) := by
    rw [← mul_pow]
    apply congrArg (fun x : ℚ => x^(k+1))
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.sign_mul_natAbs a).symm
  have he : (a : ℚ)^(2*k) = (a.natAbs : ℚ)^(2*k) := by
    have h : (a.natAbs : ℚ) = |(a : ℚ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun z : ℤ => (z : ℚ)) (Int.natCast_natAbs a)
    rw [h, (even_two_mul k).pow_abs]
  rw [hp, he]
  obtain _ | s := k
  · omega
  change _ = (a.sign : ℚ)^(s+1+1) * count a.natAbs s
  rw [natFormula]
  push_cast
  ring
