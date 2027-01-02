import OMAStatements.S_mo_218929_c2
open OMA.S_mo_218929_c2
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private lemma orth (a : F) (ha : a ≠ 0) (v : F) :
    (∑ ψ : MulChar F ℂ, ψ a * ψ⁻¹ v) = if v = a then (Fintype.card (MulChar F ℂ) : ℂ) else 0 := by
  simp only [MulChar.inv_apply', ← map_mul]
  split
  next h => subst v; simp [ha]
  next h =>
    have hn : a * v⁻¹ ≠ 1 := by
      intro e
      exact h (eq_of_mul_inv_eq_one e).symm
    obtain ⟨ρ, hr⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity F ℂ hn
    have e := Equiv.sum_comp (Equiv.mulLeft ρ) (fun ψ : MulChar F ℂ => ψ (a * v⁻¹))
    change (∑ ψ : MulChar F ℂ, (ρ * ψ) (a * v⁻¹)) = _ at e
    simp only [MulChar.mul_apply, ← Finset.mul_sum] at e
    exact (mul_eq_zero.mp (show (ρ (a * v⁻¹) - 1) * (∑ ψ : MulChar F ℂ, ψ (a * v⁻¹)) = 0 by
      rw [sub_mul, one_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hr)

private lemma charExpansion (a : F) (ha : a ≠ 0) (f : F → ℂ) :
    (∑ ψ : MulChar F ℂ, ψ a * ∑ v : F, ψ⁻¹ v * f v) = (Fintype.card (MulChar F ℂ) : ℂ) * f a := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, orth a ha, ite_mul, zero_mul]
  simp

private lemma twist (b : F) (hc : -2*b ≠ 0) (χ : MulChar F ℂ) :
    (∑ z : F, χ z * μ (z^2 + 2*b*z + 1)) = evaluation b χ := by
  unfold evaluation J₃
  apply (eq_div_iff (by exact_mod_cast (Fintype.card_pos (α := MulChar F ℂ)).ne' : (Fintype.card (MulChar F ℂ) : ℂ) ≠ 0)).mpr
  simp only [Finset.sum_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ (-2*b) hc)
  intro z
  change _ = ∑ ψ : MulChar F ℂ, ∑ v : F, ψ (-1) * (χ * ψ^2) ((-2*b)⁻¹) *
    ((χ * ψ^2) (-2*b*z) * ψ⁻¹ v * μ (1 - -2*b*z - v))
  by_cases hz : z = 0
  · simp [hz, MulChar.map_zero]
  have h := charExpansion (-(z^2)) (by simp [hz]) (fun v => μ (1 - -2*b*z - v))
  rw [show 1 - -2*b*z - -(z^2) = z^2 + 2*b*z + 1 by ring] at h
  calc
    _ = χ z * ((Fintype.card (MulChar F ℂ) : ℂ) * μ (z^2 + 2*b*z + 1)) := by ring
    _ = _ := by
      rw [← h]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun v _ => ?_
      rw [show -(z^2) = -1 * z^2 by ring, map_mul, map_pow]
      have he : (χ * ψ^2) ((-2*b)⁻¹) * (χ * ψ^2) (-2*b*z) = χ z * ψ z ^ 2 := by
        rw [← map_mul, inv_mul_cancel_left₀ hc, MulChar.mul_apply, MulChar.pow_apply' _ (by decide)]
      linear_combination -ψ (-1) * ψ⁻¹ v * μ (1 - -2*b*z - v) * he


theorem OMA.solution : type_of% @OMA.S_mo_218929_c2.main := by
  intro F _ _ _ b d hodd hb _ _ hd _
  have h2 : (2 : F) ≠ 0 := by
    intro e
    obtain ⟨k, hk⟩ := hodd
    have h := FiniteField.cast_card_eq_zero F
    rw [hk] at h
    simp [e] at h
  have ht := twist b (mul_ne_zero (neg_ne_zero.mpr h2) hb)
  refine ⟨ht, ?_⟩
  have hx (x : F) :
      (μ (x^(2*d) + 2*b*x^d + 1) - (if x = 0 then 1 else 0)) * (Fintype.card (MulChar F ℂ) : ℂ) =
      ∑ χ : MulChar F ℂ, (χ^d)⁻¹ x * evaluation b χ := by
    by_cases he : x = 0
    · subst x
      simp [MulChar.map_zero, μ, zero_pow hd.ne', zero_pow (show 2*d ≠ 0 by positivity)]
    rw [if_neg he, sub_zero, mul_comm, Nat.mul_comm 2 d, pow_mul]
    rw [← charExpansion (x^d) (pow_ne_zero d he) (fun v => μ (v^2 + 2*b*v + 1))]
    apply Fintype.sum_equiv (Equiv.inv _)
    intro χ
    simp only [Equiv.inv_apply, ← ht, inv_pow, inv_inv, MulChar.pow_apply' _ hd.ne', map_pow]

  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hx x)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_comm] at H
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at H
  rw [add_comm, ← sub_eq_iff_eq_add, eq_div_iff (by exact_mod_cast (Fintype.card_pos (α := MulChar F ℂ)).ne' : (Fintype.card (MulChar F ℂ) : ℂ) ≠ 0), H, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← Finset.sum_mul]
  split
  next h =>
    rw [h, inv_one, MulChar.sum_one_eq_card_units, Fintype.card_units,
      Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos), Nat.cast_one, mul_comm]
  next h =>
    rw [MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr h), zero_mul, zero_mul]

