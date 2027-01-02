import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R4

/-!
# Proof of two-ququint-maximal-stabilizer-entropy.R4.H1

Expresses the stabilizer purity of a two-ququint state `ψ : F2 → ℂ` as the squared
Frobenius norm of the Gram matrix of the vectors `m ↦ ψ (m + y) * ψ (m - y)` via
Parseval's identity on `(ℤ/5ℤ)²`, the doubling bijection `s = 2m`, and sum exchange.
-/

open OMA.S_two_ququint_maximal_stabilizer_entropy

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega_ne_one : ω ≠ 1 := by
  unfold ω
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (1 : ℂ) / 5 = (k : ℂ) := by
    apply mul_right_cancel₀ hpi
    linear_combination hk
  have h2 : (1 : ℂ) = 5 * (k : ℂ) := by
    have := congrArg (· * (5 : ℂ)) h1
    ring_nf at this ⊢
    exact this
  have h3 : (1 : ℤ) = 5 * k := by exact_mod_cast h2
  omega

private lemma omega_pow_mod (n : ℕ) : ω ^ (n % 5) = ω ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private lemma omega_pow_val_add (a b : ZMod 5) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [ZMod.val_add, omega_pow_mod, pow_add]

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma star_omega_pow_val (a : ZMod 5) :
    star (ω ^ a.val) = ω ^ (-a).val := by
  have hnorm : ‖ω ^ a.val‖ = 1 := by rw [norm_pow, norm_omega, one_pow]
  have hmul1 : ω ^ a.val * star (ω ^ a.val) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hmul2 : ω ^ a.val * ω ^ (-a).val = 1 := by
    rw [← omega_pow_val_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hne : ω ^ a.val ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)

private lemma sum_omega_zmod5 : ∑ t : ZMod 5, ω ^ t.val = 0 := by
  have hsub : ω - 1 ≠ 0 := sub_ne_zero.mpr omega_ne_one
  apply mul_left_cancel₀ hsub
  rw [mul_zero]
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    or_self, not_false_eq_true, show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
    show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
    show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
    show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
    show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide]
  change (ω - 1) * (ω ^ 0 + (ω ^ 1 + (ω ^ 2 + (ω ^ 3 + ω ^ 4)))) = 0
  calc (ω - 1) * (ω ^ 0 + (ω ^ 1 + (ω ^ 2 + (ω ^ 3 + ω ^ 4))))
      = ω ^ 5 - 1 := by ring
    _ = 0 := by rw [omega_pow_five, sub_self]

private lemma sum_omega_zmod5_mul {c : ZMod 5} (hc : c ≠ 0) :
    ∑ t : ZMod 5, ω ^ (t * c).val = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e : ZMod 5 ≃ ZMod 5 := Equiv.mulRight₀ c hc
  have := Equiv.sum_comp e (fun t : ZMod 5 => ω ^ t.val)
  simpa [e] using this.trans sum_omega_zmod5

private lemma dot_add_right (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_neg_right (v x : F2) : dot v (-x) = -dot v x := by
  simp [dot, Finset.sum_neg_distrib]

private lemma dot_sub_right (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
  rw [sub_eq_add_neg, dot_add_right, dot_neg_right, ← sub_eq_add_neg]

private lemma sum_omega_dot (s : F2) :
    ∑ v : F2, ω ^ (dot v s).val = if s = 0 then (25 : ℂ) else 0 := by
  by_cases hs : s = 0
  · subst hs
    simp [dot]
  · rw [if_neg hs]
    have hsplit : ∑ v : F2, ω ^ (dot v s).val =
        (∑ v0 : ZMod 5, ω ^ (v0 * s 0).val) * (∑ v1 : ZMod 5, ω ^ (v1 * s 1).val) := by
      let e : (ZMod 5 × ZMod 5) ≃ F2 :=
        { toFun := fun p i => if i = 0 then p.1 else p.2
          invFun := fun v => (v 0, v 1)
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun v => by ext i; fin_cases i <;> simp }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v1 _ => ?_
      have hd : dot (e (v0, v1)) s = v0 * s 0 + v1 * s 1 := by
        simp [dot, Fin.sum_univ_two, e]
      rw [hd, omega_pow_val_add]
    rw [hsplit]
    have hne : s 0 ≠ 0 ∨ s 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hs
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · rw [sum_omega_zmod5_mul h0, zero_mul]
    · rw [sum_omega_zmod5_mul h1, mul_zero]

private lemma parseval_F2 (c : F2 → ℂ) :
    ∑ v : F2, (∑ s : F2, c s * ω ^ (dot v s).val) *
      star (∑ t : F2, c t * ω ^ (dot v t).val) =
    (25 : ℂ) * ∑ s : F2, c s * star (c s) := by
  have h1 : ∀ v : F2,
      (∑ s : F2, c s * ω ^ (dot v s).val) * star (∑ t : F2, c t * ω ^ (dot v t).val) =
      ∑ s : F2, ∑ t : F2, (c s * star (c t)) * ω ^ (dot v (s - t)).val := by
    intro v
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [star_mul', star_omega_pow_val, dot_sub_right, sub_eq_add_neg, omega_pow_val_add]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun v t => (c _ * star (c t)) * ω ^ (dot v (_ - t)).val)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h2 : ∑ t : F2, ∑ v : F2, (c s * star (c t)) * ω ^ (dot v (s - t)).val =
      ∑ t : F2, (c s * star (c t)) * (if s - t = 0 then (25 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, sum_omega_dot]
  rw [h2]
  have h3 : ∀ t : F2, (if s - t = 0 then (25 : ℂ) else 0) = if t = s then 25 else 0 := by
    intro t
    by_cases hts : t = s
    · subst hts; simp
    · have : s - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hts)
      simp [hts, this]
  simp_rw [h3, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma ofReal_norm_pow_four (z : ℂ) : ((‖z‖ : ℂ) ^ 4) = z ^ 2 * star (z ^ 2) := by
  have h : (‖z‖ : ℂ) ^ 4 = ((‖z ^ 2‖ : ℂ) ^ 2) := by
    rw [norm_pow]; push_cast; ring
  rw [h, ofReal_norm_sq]

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R4.H1 := by
  intro ψ
  apply Complex.ofReal_injective
  unfold purity
  push_cast
  simp_rw [ofReal_norm_pow_four, ofReal_norm_sq]
  let f : F2 → F2 → ℂ := fun u x => star (ψ (x + u)) * ψ x
  let c : F2 → F2 → ℂ := fun u s => ∑ x : F2, f u x * f u (s - x)
  have hsq : ∀ u v : F2,
      (∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) ^ 2 =
      ∑ s : F2, c u s * ω ^ (dot v s).val := by
    intro u v
    rw [sq, Finset.sum_mul]
    have hstep1 : ∑ x : F2, (star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) *
        ∑ y : F2, star (ψ (y + u)) * ω ^ (dot v y).val * ψ y =
        ∑ x : F2, ∑ s : F2, (f u x * f u (s - x)) * ω ^ (dot v s).val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      let e : F2 ≃ F2 := Equiv.subRight x
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [e, Equiv.subRight_apply, f]
      have hadd : dot v s = dot v x + dot v (s - x) := by
        rw [← dot_add_right, add_sub_cancel]
      rw [hadd, omega_pow_val_add]
      ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul]
  simp_rw [hsq]
  have hpars : ∀ u : F2,
      ∑ v : F2, (∑ s : F2, c u s * ω ^ (dot v s).val) *
        star (∑ s : F2, c u s * ω ^ (dot v s).val) =
      (25 : ℂ) * ∑ s : F2, c u s * star (c u s) := fun u => parseval_F2 (c u)
  simp_rw [hpars, ← Finset.mul_sum]
  have hcancel : ((1 : ℂ) / 25) * (25 * ∑ u : F2, ∑ s : F2, c u s * star (c u s)) =
      ∑ u : F2, ∑ s : F2, c u s * star (c u s) := by ring
  rw [hcancel]
  let e2 : F2 ≃ F2 :=
    { toFun := fun m => m + m
      invFun := fun s i => (3 : ZMod 5) * s i
      left_inv := fun m => by
        ext i
        dsimp only
        have : (3 : ZMod 5) * (m i + m i) = ((3 : ZMod 5) * 2) * m i := by ring
        rw [Pi.add_apply, this]
        have h32 : (3 : ZMod 5) * 2 = 1 := by decide
        rw [h32, one_mul]
      right_inv := fun s => by
        ext i
        dsimp only
        have : (3 : ZMod 5) * s i + (3 : ZMod 5) * s i = ((3 : ZMod 5) + 3) * s i := by ring
        rw [Pi.add_apply, this]
        have h33 : (3 : ZMod 5) + 3 = 1 := by decide
        rw [h33, one_mul] }
  let A : F2 → F2 → ℂ := fun m y => ψ (m + y) * ψ (m - y)
  have hc_eq : ∀ u m : F2, c u (e2 m) = ∑ y : F2, A m y * star (A (m + u) y) := by
    intro u m
    dsimp only [c, e2]
    let ey : F2 ≃ F2 := Equiv.addLeft m
    rw [← Equiv.sum_comp ey]
    refine Finset.sum_congr rfl fun y _ => ?_
    change star (ψ (m + y + u)) * ψ (m + y) *
        (star (ψ (m + m - (m + y) + u)) * ψ (m + m - (m + y))) =
        ψ (m + y) * ψ (m - y) * star (ψ (m + u + y) * ψ (m + u - y))
    have h1 : m + m - (m + y) = m - y := by abel
    have h2 : m + y + u = m + u + y := by abel
    have h3 : m - y + u = m + u - y := by abel
    rw [h1, h2, h3, star_mul']
    ring
  have hstep2 : ∑ u : F2, ∑ s : F2, c u s * star (c u s) =
      ∑ m : F2, ∑ n : F2, (∑ y : F2, A m y * star (A n y)) *
        star (∑ z : F2, A m z * star (A n z)) := by
    calc ∑ u : F2, ∑ s : F2, c u s * star (c u s)
        = ∑ u : F2, ∑ m : F2, c u (e2 m) * star (c u (e2 m)) := by
          refine Finset.sum_congr rfl fun u _ => (Equiv.sum_comp e2 _).symm
      _ = ∑ m : F2, ∑ u : F2, c u (e2 m) * star (c u (e2 m)) := Finset.sum_comm
      _ = ∑ m : F2, ∑ u : F2, (∑ y : F2, A m y * star (A (m + u) y)) *
            star (∑ z : F2, A m z * star (A (m + u) z)) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun u _ => by rw [hc_eq]
      _ = ∑ m : F2, ∑ n : F2, (∑ y : F2, A m y * star (A n y)) *
            star (∑ z : F2, A m z * star (A n z)) := by
          refine Finset.sum_congr rfl fun m _ => Equiv.sum_comp (Equiv.addLeft m) (fun n => (∑ y : F2, A m y * star (A n y)) * star (∑ z : F2, A m z * star (A n z)))
  rw [hstep2]
  have hlhs : ∑ m : F2, ∑ n : F2, (∑ y : F2, A m y * star (A n y)) *
      star (∑ z : F2, A m z * star (A n z)) =
      ∑ m : F2, ∑ n : F2, ∑ y : F2, ∑ z : F2,
        A m y * star (A m z) * (star (A n y) * A n z) := by
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_mul' (A m z) (star (A n z)), star_star]
    ring
  have hrhs : ∑ y : F2, ∑ z : F2,
      (∑ m : F2, A m y * star (A m z)) * star (∑ n : F2, A n y * star (A n z)) =
      ∑ y : F2, ∑ z : F2, ∑ m : F2, ∑ n : F2,
        A m y * star (A m z) * (star (A n y) * A n z) := by
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [star_mul' (A n y) (star (A n z)), star_star]
  change ∑ m : F2, ∑ n : F2, (∑ y : F2, A m y * star (A n y)) *
      star (∑ z : F2, A m z * star (A n z)) =
      ∑ y : F2, ∑ z : F2, (∑ m : F2, A m y * star (A m z)) *
        star (∑ n : F2, A n y * star (A n z))
  rw [hlhs, hrhs]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs =>
    arg 2; ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
