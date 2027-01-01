import OMAStatements.S_mo_98766_c2

open Real MeasureTheory Finset OMA.S_mo_98766_c2

namespace SemiprimeIntegral

private abbrev P := Nat.Primes
private abbrev T := {r : P × P // r.1.val ≤ r.2.val}

private lemma large (p : P) : 1 < (p.val : ℝ) := by
  exact_mod_cast p.property.one_lt

private lemma pos (p : P) : 0 < (p.val : ℝ) := lt_trans zero_lt_one (large p)
private lemma lp (p : P) : 0 < log p.val := log_pos (large p)

private noncomputable def w (p : P) : ℝ := 1 / (p.val * √(log p.val))
private def bin (p : P) := Nat.log 2 p.val

private lemma wp (p : P) : 0 ≤ w p := by
  unfold w
  have := pos p
  positivity

private lemma bin_bound (s : Finset P) (n : ℕ) (hn : 0 < n)
    (hs : ∀ p ∈ s, bin p = n) :
    ∑ p ∈ s, w p ≤ (2 * log 4 / (log 2 * √(log 2))) * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  let D := (2 : ℝ)^n * (n * log 2) * √(n * log 2)
  have hd : 0 < D := by unfold D; positivity
  apply le_of_mul_le_mul_right _ hd
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ s, log p.val := by
      apply sum_le_sum
      intro p hp
      have h : (2 : ℝ)^n ≤ p.val := by
        rw [← hs p hp]
        exact_mod_cast Nat.pow_log_le_self 2 p.property.ne_zero
      have l := log_le_log (by positivity) h
      rw [log_pow] at l
      unfold w D
      rw [one_div, inv_mul_le_iff₀ (by have := pos p; have := lp p; positivity)]
      rw [mul_right_comm (p.val : ℝ)]
      exact mul_le_mul (mul_le_mul h l (by positivity) (pos p).le)
        (sqrt_le_sqrt l) (by positivity) (mul_nonneg (pos p).le (lp p).le)
    _ ≤ Chebyshev.theta ((2 : ℝ)^(n+1)) := by
      unfold Chebyshev.theta
      rw [← sum_image (f := fun k : ℕ => log k) (g := fun p : P => p.val)
        (Nat.Primes.coe_nat_injective.injOn)]
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨p.property.pos, Nat.le_floor ?_⟩, p.property⟩
        rw [← hs p hp]
        exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p.val).le
      · intro k hk _
        exact (lp ⟨k, (mem_filter.mp hk).2⟩).le
    _ ≤ log 4 * (2 : ℝ)^(n+1) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = _ := by
      unfold D
      rw [sqrt_mul hN.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        rpow_add hN, rpow_one, ← sqrt_eq_rpow, pow_succ]
      field_simp

private lemma sw : Summable w := by
  let C := 2 * log 4 / (log 2 * √(log 2))
  have hc : 0 ≤ C := by unfold C; positivity
  have H := (summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left C
  apply summable_of_sum_le wp (c := ∑' n : ℕ, C * (1 / (n : ℝ) ^ (3 / 2 : ℝ)))
  intro s
  rw [← sum_fiberwise_of_maps_to (g := bin) (t := s.image bin)
    (fun p hp => mem_image_of_mem bin hp) w]
  refine le_trans ?_ (H.sum_le_tsum (s.image bin) (fun _ _ => by positivity))
  apply sum_le_sum
  intro n hn
  obtain ⟨p, _, rfl⟩ := mem_image.mp hn
  exact bin_bound _ _ (Nat.log_pos (by decide) p.property.two_le)
    (fun q hq => (mem_filter.mp hq).2)

private noncomputable def x (r : T) : ℝ := (r.val.1.val : ℝ) * r.val.2.val

private lemma lx (r : T) : 0 < log (x r) :=
  log_pos (one_lt_mul_of_lt_of_le (large _) (large _).le)

private lemma sx : Summable (fun r : T => 1 / (x r * log (x r))) := by
  refine ((sw.mul_of_nonneg sw wp wp).subtype (fun r => r.1.val ≤ r.2.val)).of_nonneg_of_le ?_ ?_
  · intro r
    exact one_div_nonneg.mpr (mul_nonneg (mul_nonneg (pos _).le (pos _).le) (lx r).le)
  rintro ⟨⟨p,q⟩, _⟩
  change 1 / ((p.val : ℝ) * q.val * log ((p.val : ℝ) * q.val)) ≤ w p * w q
  unfold w
  have hp := pos p
  have hq := pos q
  have hl := lp p
  have hm := lp q
  rw [log_mul hp.ne' hq.ne', div_mul_div_comm, one_mul, mul_mul_mul_comm (p.val : ℝ) _ (q.val : ℝ)]
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg (√(log p.val) - √(log q.val)), sq_sqrt hl.le, sq_sqrt hm.le]

private lemma triangle (a : P → ℝ) (ha : Summable a) (hn : 0 ≤ a) :
    (∑' r : T, a r.val.1 * a r.val.2) =
      ((∑' p, a p) ^ 2 + ∑' p, a p * a p) / 2 := by
  classical
  let F : P × P → ℝ := fun r => a r.1 * a r.2
  let U : Set (P × P) := {r | r.1.val ≤ r.2.val}
  let D : Set (P × P) := {r | r.2 = r.1}
  let e := Equiv.prodComm P P
  have hf : Summable F := ha.mul_of_nonneg ha hn hn
  have hu := hf.indicator U
  have hd := hf.indicator D
  have he : Summable (U.indicator F ∘ e) := hu.comp_injective e.injective
  have eq : (fun r => U.indicator F r + (U.indicator F ∘ e) r) =
      (fun r => F r + D.indicator F r) := by
    funext ⟨p,q⟩
    change U.indicator F (p,q) + U.indicator F (q,p) = _
    rcases lt_trichotomy p.val q.val with h | h | h
    · have ne : q ≠ p := fun k => h.ne (congrArg Subtype.val k.symm)
      simp [U, D, Set.indicator, h.le, h.not_ge, ne]
    · have : p = q := Nat.Primes.coe_nat_injective h
      subst q
      simp [U, D, Set.indicator]
    · have ne : q ≠ p := fun k => h.ne (congrArg Subtype.val k)
      simp [U, D, F, Set.indicator, h.le, h.not_ge, ne, mul_comm]
  have diag : (∑' r, D.indicator F r) = ∑' p, a p * a p := by
    rw [hd.tsum_prod]
    apply tsum_congr
    intro p
    simpa only [D, Set.indicator, Set.mem_ofPred_eq, F] using
      (tsum_ite_eq p (fun q => a p * a q))
  have full : (∑' r, F r) = (∑' p, a p) ^ 2 := by
    rw [sq]
    exact (ha.hasSum.mul ha.hasSum hf).tsum_eq
  have upper : (∑' r : T, a r.val.1 * a r.val.2) = ∑' r, U.indicator F r :=
    (hasSum_subtype_iff_indicator.mpr hu.hasSum).tsum_eq
  have swapped : (∑' r, (U.indicator F ∘ e) r) = ∑' r, U.indicator F r :=
    e.tsum_eq _
  have h := congrArg (fun g : P × P → ℝ => ∑' r, g r) eq
  rw [hu.tsum_add he, hf.tsum_add hd, swapped, diag, full] at h
  rw [upper]
  linarith

private noncomputable def kernel (r : T) (s : ℝ) := exp (-log (x r) * s)

private lemma kernel_sum {s : ℝ} (hs : 1 < s) :
    (∑' r, kernel r s) = (primeZeta s ^ 2 + primeZeta (2 * s)) / 2 := by
  let a : P → ℝ := fun p => (p.val : ℝ) ^ (-s)
  have ha : Summable a :=
    (summable_nat_rpow.mpr (by linarith : -s < -1)).comp_injective
      Nat.Primes.coe_nat_injective
  have hn : 0 ≤ a := fun p => rpow_nonneg (Nat.cast_nonneg _) _
  have k : (fun r => kernel r s) = (fun r : T => a r.val.1 * a r.val.2) := by
    funext r
    unfold kernel a x
    rw [← mul_rpow (pos _).le (pos _).le, rpow_def_of_pos (mul_pos (pos _) (pos _)),
      mul_neg, neg_mul]
  have d : (fun p => a p * a p) = (fun p : P => (p.val : ℝ) ^ (-(2 * s))) := by
    funext p
    unfold a
    rw [← rpow_add (pos p), show -s + -s = -(2 * s) by ring]
  rw [k, triangle a ha hn, d]
  rfl

private lemma kernel_int (r : T) :
    (∫ s in Set.Ioi (1 : ℝ), kernel r s) = 1 / (x r * log (x r)) := by
  have hx : 0 < x r := mul_pos (pos _) (pos _)
  unfold kernel
  rw [integral_exp_mul_Ioi (neg_neg_of_pos (lx r)), mul_one, exp_neg, exp_log hx]
  simp [div_eq_mul_inv, mul_comm]

theorem evaluation : HasSum (fun r : T => 1 / (x r * log (x r)))
    (∫ s : ℝ in Set.Ioi 1, (primeZeta s ^ 2 + primeZeta (2 * s)) / 2) := by
  have hi : ∀ r, Integrable (kernel r) (volume.restrict (Set.Ioi 1)) :=
    fun r => integrableOn_exp_mul_Ioi (neg_neg_of_pos (lx r)) 1
  have hn : Summable (fun r => ∫ s in Set.Ioi (1 : ℝ), ‖kernel r s‖) := by
    have h (r : T) (s : ℝ) : ‖kernel r s‖ = kernel r s :=
      Real.norm_of_nonneg (exp_pos _).le
    simp_rw [h, kernel_int]
    exact sx
  have H := hasSum_integral_of_summable_integral_norm hi hn
  have e : (∫ s in Set.Ioi (1 : ℝ), ∑' r, kernel r s) =
      (∫ s : ℝ in Set.Ioi 1, (primeZeta s ^ 2 + primeZeta (2 * s)) / 2) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hs => kernel_sum hs)
  simp_rw [kernel_int, e] at H
  exact H

end SemiprimeIntegral

theorem OMA.solution : type_of% @OMA.S_mo_98766_c2.main :=
  SemiprimeIntegral.evaluation

