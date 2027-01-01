import OMAStatements.S_mo_409036_c2

open Finset MvPolynomial OMA.S_mo_409036_c2

namespace OMA.M409036

variable {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ)

private noncomputable def E (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * eval (⇑χ) (esymm G ℂ k)

private lemma powerSum (i : ℕ) :
    eval (⇑χ) (psum G ℂ i) =
      if addOrderOf χ ∣ i then (Fintype.card G : ℂ) else 0 := by
  classical
  simpa [psum, map_sum, AddChar.nsmul_apply, addOrderOf_dvd_iff_nsmul_eq_zero]
    using AddChar.sum_eq_ite (i • χ)

private lemma newton (k : ℕ) :
    (k : ℂ) * E χ k =
      -(∑ i ∈ range k with addOrderOf χ ∣ k - i, E χ i * (Fintype.card G : ℂ)) := by
  have h := congrArg (eval (⇑χ)) (mul_esymm_eq_sum G ℂ k)
  rw [sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at h
  simp only [lt_self_iff_false, if_false, add_zero, map_mul, map_natCast, map_pow,
    map_neg, map_one, map_sum, apply_ite (eval (⇑χ)), map_zero, powerSum] at h
  rw [E, mul_left_comm, h, pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_mul, neg_one_mul, sum_filter]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi, E, mul_ite]

private lemma step (d : ℕ) (hd : d = addOrderOf χ) (k : ℕ) :
    ((k + d : ℕ) : ℂ) * E χ (k + d) = ((k : ℂ) - Fintype.card G) * E χ k := by
  have hs : ((range (k + d)).filter fun i => d ∣ k + d - i) =
      insert k ((range k).filter fun i => d ∣ k - i) := by
    ext i
    simp only [mem_filter, mem_range, mem_insert]
    rcases lt_trichotomy i k with h | h | h
    · rw [show k + d - i = k - i + d by omega, Nat.dvd_add_self_right]
      simp [h, h.ne, show i < k + d by omega]
    · subst i
      have hp := hd.symm ▸ addOrderOf_pos χ
      simp [hp]
    · have hn : i < k + d → ¬ d ∣ k + d - i := by
        intro hi hv
        have := Nat.le_of_dvd (show 0 < k + d - i by omega) hv
        omega
      simp [h.ne', h.not_gt]
      exact hn
  rw [newton, ← hd, hs, sum_insert (by simp), sub_mul, newton, ← hd]
  ring

private lemma vanish (k : ℕ) (hk : ¬ addOrderOf χ ∣ k) : E χ k = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hp : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr hp)
    rw [newton, mul_zero, neg_eq_zero]
    apply sum_eq_zero
    intro i hi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    have hl := mem_range.mp hi
    rw [ih i hl (fun hv => hk ((Nat.dvd_sub_iff_left hl.le hv).mp hd)), zero_mul]

private lemma binom (n q : ℕ) :
    ((q : ℂ) + 1) * n.choose (q + 1) = ((n : ℂ) - q) * n.choose q := by
  have h : (n + 1) * n.choose q =
      (n.choose q + n.choose (q + 1)) * (q + 1) := by
    rw [Nat.add_one_mul_choose_eq, Nat.choose_succ_succ]
  have hc := congrArg (Nat.cast : ℕ → ℂ) h
  push_cast at hc
  linear_combination -hc

private lemma multiple (d n : ℕ) (hd : d = addOrderOf χ)
    (hn : Fintype.card G = d * n) (q : ℕ) :
    E χ (d * q) = (-1 : ℂ) ^ q * n.choose q := by
  induction q with
  | zero => simp [E, esymm_zero]
  | succ q ih =>
    have hp : 0 < d := hd.symm ▸ addOrderOf_pos χ
    rw [Nat.mul_succ]
    apply mul_left_cancel₀ (show ((d * q + d : ℕ) : ℂ) ≠ 0 by exact Nat.cast_ne_zero.mpr (by omega))
    rw [step χ d hd, ih, hn, pow_succ]
    push_cast
    linear_combination (d : ℂ) * (-1 : ℂ) ^ q * binom n q

private lemma subsetSum (k : ℕ) :
    (∑ s ∈ powersetCard k (univ : Finset G), χ (∑ x ∈ s, x)) =
      (weight (Fintype.card G) k (addOrderOf χ) : ℂ) := by
  classical
  have hprod (s : Finset G) : χ (∑ x ∈ s, x) = ∏ x ∈ s, χ x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]
  have h : (∑ s ∈ powersetCard k (univ : Finset G), χ (∑ x ∈ s, x)) =
      (-1 : ℂ) ^ k * E χ k := by
    simp only [E, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, esymm,
      map_sum, map_prod, eval_X, hprod]
  rw [h, weight]
  split
  · rename_i hk
    obtain ⟨q, rfl⟩ := hk
    have hd : addOrderOf χ ∣ Fintype.card G := AddChar.card_eq (α := G) ▸
      (addOrderOf_dvd_card (x := χ))
    rw [multiple χ _ _ rfl (Nat.mul_div_cancel' hd).symm,
      Nat.mul_div_cancel_left _ (addOrderOf_pos χ)]
    push_cast
    rw [pow_add, mul_assoc]
  · rename_i hk
    simp [vanish χ k hk]

end OMA.M409036

open OMA.M409036

theorem OMA.solution : type_of% @OMA.S_mo_409036_c2.main := by
  intro G _ _ _ k
  let s := powersetCard k (univ : Finset G)
  let t := s ×ˢ s ×ˢ s
  let f := fun a : Finset G => ∑ x ∈ a, x
  let g := fun p : Finset G × Finset G × Finset G => f p.1 + f p.2.1 + f p.2.2
  apply Int.cast_injective (α := ℂ)
  push_cast
  change (Fintype.card G : ℂ) * ((t.filter fun p => g p = 0).card : ℂ) = _
  rw [← sum_boole, mul_sum]
  calc
    _ = ∑ p ∈ t, ∑ χ : AddChar G ℂ, χ (g p) := by
      apply sum_congr rfl
      intro p _
      rw [AddChar.sum_apply_eq_ite, mul_ite, mul_one, mul_zero]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro χ _
      rw [← subsetSum χ k]
      simp only [t, g, f, sum_product, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul]
      unfold s
      ring

