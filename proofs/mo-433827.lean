import OMAStatements.S_mo_433827

namespace MO433827Proof

open MeasureTheory
open Complex (I exp)
open scoped Nat Real

private lemma multinomial_spec (n k : ℕ) (a : Fin n → ℂ) :
    ∑' x : {x : Fin n → ℕ // ∑ i, x i = k}, ∏ i, a i ^ x.1 i / ((x.1 i)! : ℂ) =
      (∑ i, a i) ^ k / (k ! : ℂ) := by
  have h : (fun x : Fin n → ℕ => ∑ i, x i = k) = (· ∈ Finset.univ.piAntidiag k) := by ext; simp
  rw [h, Finset.tsum_subtype _ fun x : Fin n → ℕ => ∏ i, a i ^ x i / ((x i)! : ℂ),
    Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.prod_div_distrib, ← (Finset.mem_piAntidiag.1 hx).1, ← Nat.multinomial_spec,
    Nat.cast_mul, Nat.cast_prod, mul_comm (∏ i, ((x i)! : ℂ)), mul_div_mul_left]
  exact Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'

private lemma summable_norm {n : ℕ} (w : Fin n → ℂ) :
    Summable fun x : Fin n → ℕ => ∏ i, ‖w i‖ ^ x i / ((x i)! : ℝ) := by
  refine summable_of_sum_le (c := ∏ i, ∑' k : ℕ, ‖w i‖ ^ k / (k ! : ℝ))
    (fun x => Finset.prod_nonneg fun i _ => by positivity) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun x hx => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hx)
    fun x _ _ => by positivity).trans ?_
  rw [← Finset.prod_univ_sum _ fun i (k : ℕ) => ‖w i‖ ^ k / (k ! : ℝ)]
  exact Finset.prod_le_prod (fun i _ => by positivity) fun i _ =>
    (Real.summable_pow_div_factorial _).sum_le_tsum _ fun k _ => by positivity

private lemma exp_sum_eq {n : ℕ} (w : Fin n → ℂ) :
    exp (∑ i, w i) = ∑' x : Fin n → ℕ, ∏ i, w i ^ x i / ((x i)! : ℂ) := by
  have h : Summable fun x : Fin n → ℕ => ∏ i, w i ^ x i / ((x i)! : ℂ) :=
    .of_norm (by simpa using summable_norm w)
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div,
    ← (Equiv.sigmaFiberEquiv fun x : Fin n → ℕ => ∑ i, x i).tsum_eq]
  exact .symm (((h.comp_injective (Equiv.injective _)).tsum_sigma).trans
    (tsum_congr fun k => multinomial_spec n k w))

theorem main_proof : type_of% @OMA.S_mo_433827.main := by
  refine ⟨fun m n M _ b a => ?_, multinomial_spec⟩
  let D : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 (2 * π)
  let g : (Fin n → ℕ) → (Fin m → ℝ) → ℂ := fun x θ =>
    (∏ i, a i ^ x i / ((x i)! : ℂ)) * ∏ j, exp (I * (((M.mulVec x j : ℤ) - b j : ℤ) : ℂ) * θ j)
  have htsum : ∀ θ : Fin m → ℝ,
      exp (∑ i, a i * exp (I * ∑ j, (M j i : ℂ) * θ j) - I * ∑ j, (b j : ℂ) * θ j) =
        ∑' x, g x θ := by
    intro θ
    rw [sub_eq_add_neg, Complex.exp_add, exp_sum_eq, ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    simp only [g, mul_pow, mul_div_right_comm, Finset.prod_mul_distrib]
    rw [mul_assoc]
    congr 1
    simp_rw [← Complex.exp_nat_mul, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    push_cast
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, ← sub_eq_add_neg]
    simp only [mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hg : ∀ x, IntegrableOn (g x) D := fun x =>
    ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
      (by dsimp only [g]; fun_prop)
  have hsum : Summable fun x => ∫ θ in D, ‖g x θ‖ := by
    have : ∀ x θ, ‖g x θ‖ = ∏ i, ‖a i‖ ^ x i / ((x i)! : ℝ) := by simp [g, Complex.norm_exp]
    simp only [this, integral_const]
    exact (summable_norm a).const_smul _
  have hint : ∀ x, ∫ θ in D, g x θ =
      if M.mulVec x = b then (2 * π : ℂ) ^ m * ∏ i, a i ^ x i / ((x i)! : ℂ) else 0 := by
    intro x
    simp only [g, D, integral_const_mul, volume_pi, Measure.restrict_pi_pi]
    rw [integral_fintype_prod_eq_prod
      (fun j (t : ℝ) => exp (I * (((M.mulVec x j : ℤ) - b j : ℤ) : ℂ) * t))]
    have hI : ∀ k : ℤ, ∫ t in Set.Icc 0 (2 * π), exp (I * k * t) =
        if k = 0 then (2 * π : ℂ) else 0 := by
      intro k
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
      split_ifs with hk
      · simp [hk]
      · rw [integral_exp_mul_complex (by simp [hk]),
          show I * k * ↑(2 * π) = k * (2 * π * I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
        simp
    simp only [hI, sub_eq_zero, Nat.cast_inj]
    split_ifs with hx
    · simp [hx, mul_comm]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
  simp_rw [htsum]
  rw [← integral_tsum_of_summable_integral_norm hg hsum]
  simp only [hint]
  refine (tsum_subtype {x | M.mulVec x = b} fun x => ∏ i, a i ^ x i / ((x i)! : ℂ)).trans ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases hx : M.mulVec x = b <;> simp [hx, Real.pi_ne_zero]

end MO433827Proof

theorem OMA.solution : type_of% @OMA.S_mo_433827.main := MO433827Proof.main_proof
