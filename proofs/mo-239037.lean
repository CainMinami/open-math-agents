import OMAStatements.S_mo_239037

namespace OMA.P_mo_239037

open Complex Real UpperHalfPlane EisensteinSeries ModularForm ModularGroup OMA.S_mo_239037

open scoped ArithmeticFunction.sigma

private noncomputable def L_term (x : ℝ) (k : ℕ) : ℂ :=
  (k : ℂ) * Complex.exp (-(x : ℂ) * k) / (1 - Complex.exp (-(x : ℂ) * k))

private noncomputable def L_sum (x : ℝ) : ℂ :=
  ∑' k : ℕ+, L_term x k

private lemma exp_neg_norm_lt_one {x : ℝ} (hx : 0 < x) :
    ‖Complex.exp (-(x : ℂ))‖ < 1 := by
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  exact Real.exp_lt_one_iff.mpr (by linarith)

private lemma summable_nat_of_pnat {f : ℕ → ℂ} (hp : Summable fun k : ℕ+ => f k) :
    Summable f := by
  rw [← summable_nat_add_iff 1]
  exact (summable_pnat_iff_summable_succ (f := f)).mp hp

-- Expand once in each direction. At m = 0 the column is identically zero.
set_option maxHeartbeats 800000 in
private lemma lambert {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (fun m : ℕ => (m : ℂ) * y^m / (1 - x^m))
      (∑' n : ℕ, y*x^n / (1-y*x^n)^2) := by
  let F (n m : ℕ) := (m : ℂ) * y^m * (x^m)^n
  have h : Summable fun p : ℕ × ℕ => F p.1 p.2 := by
    have h1 := summable_geometric_of_lt_one (norm_nonneg _) hx
    have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one
      (by simpa only [Real.norm_of_nonneg (norm_nonneg y)] using hy : ‖‖y‖‖ < 1)).summable
    refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => by positivity)
      (fun _ => by positivity)) ?_
    rintro ⟨n,m⟩
    cases m with
    | zero => simp [F]
    | succ m =>
      simp only [F,norm_mul,norm_pow,Complex.norm_natCast]
      rw [mul_comm]
      gcongr
      exact pow_le_of_le_one (norm_nonneg x) hx.le (Nat.succ_ne_zero m)
  have e (m : ℕ) : (∑' n, F n m) = (m : ℂ)*y^m / (1-x^m) := by
    rcases eq_or_ne m 0 with rfl|hm
    · simp [F]
    unfold F
    rw [tsum_mul_left,tsum_geometric_of_norm_lt_one,div_eq_mul_inv]
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg x) hx.le hm).trans_lt hx
  have s : Summable fun m => ∑' n, F n m := h.prod_symm.prod
  rw [← funext e,s.hasSum_iff,← Summable.tsum_comm h.prod_symm]
  refine tsum_congr fun n => ?_
  have hn : ‖y*x^n‖ < 1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.le)).trans_lt hy
  rw [← tsum_coe_mul_geometric_of_norm_lt_one hn]
  refine tsum_congr fun m => ?_
  simp only [F,mul_pow,← pow_mul,mul_comm n m,mul_assoc]

private lemma summable_L_sum {x : ℝ} (hx : 0 < x) :
    Summable fun m : ℕ+ => L_term x m := by
  have h := exp_neg_norm_lt_one hx
  refine ((lambert h h).summable.comp_injective PNat.coe_injective).congr fun m => ?_
  simp only [Function.comp_apply,L_term,← Complex.exp_nat_mul]
  rw [mul_comm _ (-(x:ℂ))]

private lemma L_sum_eq_sigma {x : ℝ} (hx : 0 < x) :
    L_sum x = ∑' n : ℕ+, (σ 1 n : ℂ) * Complex.exp (-(x : ℂ)) ^ (n : ℕ) := by
  have hr : ‖Complex.exp (-(x : ℂ))‖ < 1 := exp_neg_norm_lt_one hx
  have h := tsum_pow_div_one_sub_eq_tsum_sigma hr 1
  simp only [pow_one] at h
  refine Eq.trans ?_ h
  refine tsum_congr fun k => ?_
  have hexp : Complex.exp (-(x : ℂ) * (k : ℂ)) = Complex.exp (-(x : ℂ)) ^ (k : ℕ) := by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  dsimp only [L_term]
  rw [hexp]

private lemma L_sum_eq_nat {x : ℝ} (hx : 0 < x) :
    L_sum x = ∑' k : ℕ, L_term x k := by
  have h_summ : Summable (L_term x) := summable_nat_of_pnat (summable_L_sum hx)
  rw [← tsum_zero_pnat_eq_tsum_nat h_summ]
  simp [L_sum, L_term]

private noncomputable def ihp (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(y : ℂ) * Complex.I, by simp [hy]⟩

private lemma E2_ihp (y : ℝ) (hy : 0 < y) :
    E2 (ihp y hy) = 1 - 24 * L_sum (2 * Real.pi * y) := by
  rw [E2_eq_tsum_cexp, L_sum_eq_sigma (by positivity)]
  congr 2
  refine tsum_congr fun n => ?_
  have hq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((ihp y hy : ℍ) : ℂ)) =
      Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ)) := by
    simp only [ihp, UpperHalfPlane.coe_mk]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [hq]

private lemma S_smul_ihp (y : ℝ) (hy : 0 < y) :
    ModularGroup.S • ihp y hy = ihp (1 / y) (one_div_pos.mpr hy) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  simp only [ihp, UpperHalfPlane.coe_mk, one_div, Complex.ofReal_inv]
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp [hyc, Complex.I_ne_zero]
  simp [Complex.I_sq]

private lemma E2_functional_eq {y : ℝ} (hy : 0 < y) :
    24 * L_sum (2 * Real.pi / y) =
      1 + (y : ℂ) ^ 2 - 6 * (y : ℂ) / (Real.pi : ℂ) -
        24 * (y : ℂ) ^ 2 * L_sum (2 * Real.pi * y) := by
  have hG := EisensteinSeries.G2_S_transform (ihp y hy)
  have h_scale : ∀ z : ℍ, G2 z = (2 * riemannZeta 2) * E2 z := by
    intro z
    have hz : riemannZeta 2 ≠ 0 := by
      rw [riemannZeta_two]
      exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
    simp only [E2, Pi.smul_apply, smul_eq_mul]
    field_simp [hz]
  have hz2 : (2 * riemannZeta 2 : ℂ) = (Real.pi : ℂ) ^ 2 / 3 := by
    rw [riemannZeta_two]
    ring
  rw [h_scale (ihp y hy), h_scale (ModularGroup.S • ihp y hy), hz2,
    S_smul_ihp y hy, E2_ihp y hy, E2_ihp (1 / y) (one_div_pos.mpr hy)] at hG
  rw [mul_one_div] at hG
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_coe : ((ihp y hy : ℍ) : ℂ) = (y : ℂ) * Complex.I := rfl
  rw [h_coe] at hG
  rw [mul_pow,Complex.I_sq] at hG
  linear_combination (norm := (field_simp [hyc,hpi,Complex.I_ne_zero] <;> ring))
    (-3*(y:ℂ)^2/(Real.pi:ℂ)^2) * hG

private lemma L_sum_relation :
    L_sum (Real.pi / 2) - 2 * L_sum Real.pi =
      7 / 24 + 8 * (L_sum (4 * Real.pi) - 2 * L_sum (8 * Real.pi)) := by
  have h4 := E2_functional_eq (y := 4) (by norm_num)
  have h2 := E2_functional_eq (y := 2) (by norm_num)
  rw [show (2 * Real.pi / 4 : ℝ) = Real.pi / 2 by ring,
    show (2 * Real.pi * 4 : ℝ) = 8 * Real.pi by ring] at h4
  rw [show (2 * Real.pi / 2 : ℝ) = Real.pi by ring,
    show (2 * Real.pi * 2 : ℝ) = 4 * Real.pi by ring] at h2
  push_cast at h4 h2
  linear_combination h4/24 - h2/12

private noncomputable def q := Complex.exp (-(2 * Real.pi : ℂ))
private noncomputable def Q (u : ℂ) (m : ℕ) := (m : ℂ) * (q*u)^m / (1-q^m)

private lemma qp (z u : ℂ) (hu : ‖u‖ = 1)
    (he : Complex.exp (-(2*Real.pi:ℂ)*z) = q*u) :
    qPolyGamma1 (Real.exp (2 * Real.pi)) z =
      (2 * Real.pi : ℂ) + (2 * Real.pi : ℂ)^2 * ∑' m, Q u m ∧ Summable (Q u) := by
  have hq : ‖q‖ < 1 := by
    simpa [q] using exp_neg_norm_lt_one (by positivity : 0 < 2 * Real.pi)
  have h := lambert hq (show ‖q*u‖ < 1 by rwa [norm_mul,hu,mul_one])
  refine ⟨?_, h.summable⟩
  rw [qPolyGamma1, if_pos (Real.one_lt_exp_iff.mpr (by positivity)),Real.log_exp]
  push_cast
  unfold Q
  rw [h.tsum_eq]
  have e (n : ℕ) : Complex.exp (-(2*Real.pi:ℂ)*((n:ℂ)+z)) = q*u*q^n := by
    rw [← he, mul_add,Complex.exp_add,mul_comm]
    unfold q
    rw [← Complex.exp_nat_mul,mul_comm (n:ℂ)]
  simp_rw [e]

private lemma double_L (x : ℝ) (j : ℕ) : L_term x (2*j) = 2 * L_term (2*x) j := by
  unfold L_term
  push_cast
  rw [show -(x:ℂ) * (2*j) = -(2*(x:ℂ))*j by ring]
  ring

private lemma split_sum {f : ℕ → ℂ} (hf : Summable f) :
    ∑' n, f n = (∑' n, f (2*n)) + ∑' n, f (2*n+1) :=
  (tsum_even_add_odd (hf.comp_injective (fun a b h => by omega))
    (hf.comp_injective (fun a b h => by omega))).symm

private noncomputable def gTerm (m : ℕ) : ℂ :=
  L_term (2 * Real.pi) m * (1 + (-1 : ℂ) ^ m - (-Complex.I) ^ m - Complex.I ^ m)

private lemma qPoly_comb_eq :
    qPolyGamma1 (Real.exp (2 * Real.pi)) 1 +
      qPolyGamma1 (Real.exp (2 * Real.pi)) (1 - Complex.I / 2) -
      qPolyGamma1 (Real.exp (2 * Real.pi)) (1 + Complex.I / 4) -
      qPolyGamma1 (Real.exp (2 * Real.pi)) (1 - Complex.I / 4) =
    32 * (Real.pi : ℂ) ^ 2 * (L_sum (4 * Real.pi) - 2 * L_sum (8 * Real.pi)) := by
  obtain ⟨a,ha⟩ := qp 1 1 (by simp) (by simp [q])
  obtain ⟨b,hb⟩ := qp (1-Complex.I/2) (-1) (by simp) (by
    unfold q
    rw [show -(2*Real.pi:ℂ)*(1-Complex.I/2) =
      -(2*Real.pi:ℂ) + Real.pi*Complex.I by ring,Complex.exp_add,Complex.exp_pi_mul_I])
  obtain ⟨c,hc⟩ := qp (1+Complex.I/4) (-Complex.I) (by simp) (by
    unfold q
    rw [show -(2*Real.pi:ℂ)*(1+Complex.I/4) =
      -(2*Real.pi:ℂ) + -((Real.pi/2:ℂ)*Complex.I) by ring,
      Complex.exp_add,Complex.exp_neg ((Real.pi/2:ℂ)*Complex.I),Complex.exp_pi_div_two_mul_I,inv_I])
  obtain ⟨d,hd⟩ := qp (1-Complex.I/4) Complex.I (by simp) (by
    unfold q
    rw [show -(2*Real.pi:ℂ)*(1-Complex.I/4) =
      -(2*Real.pi:ℂ) + (Real.pi/2:ℂ)*Complex.I by ring,Complex.exp_add,Complex.exp_pi_div_two_mul_I])
  have e (m : ℕ) : Q 1 m + Q (-1) m - Q (-Complex.I) m - Q Complex.I m = gTerm m := by
    simp only [Q,q,gTerm,L_term,mul_pow,one_pow,← Complex.exp_nat_mul]
    push_cast
    rw [mul_comm (m:ℂ) (-(2*Real.pi:ℂ))]
    ring
  have hg : Summable gTerm := (((ha.add hb).sub hc).sub hd).congr e
  have he (m : ℕ) : gTerm (2*m) = 4*L_term (4*Real.pi) m * (1-(-1:ℂ)^m) := by
    rw [gTerm,double_L,show 2*(2*Real.pi) = 4*Real.pi by ring]
    simp only [pow_mul,neg_sq,one_pow,Complex.I_sq]
    ring
  have ho (m : ℕ) : gTerm (2*m+1) = 0 := by
    simp only [gTerm,pow_succ,pow_mul,neg_sq,one_pow,Complex.I_sq]
    ring
  have hg' : Summable (fun m => gTerm (2*m)) :=
    hg.comp_injective (fun a b h => by omega)
  have h4 := summable_nat_of_pnat (summable_L_sum (by positivity : 0 < 4 * Real.pi))
  have hv : ∑' m, gTerm m = 8 * (L_sum (4*Real.pi) - 2*L_sum (8*Real.pi)) := by
    rw [split_sum hg,split_sum hg',L_sum_eq_nat (by positivity),L_sum_eq_nat (by positivity),
      split_sum h4]
    have h0 (j : ℕ) : gTerm (2*(2*j)) = 0 := by simp only [he,pow_mul,neg_sq,one_pow];ring
    have h1 (j : ℕ) : gTerm (2*(2*j+1)) = 8*L_term (4*Real.pi) (2*j+1) := by
      rw [he,pow_succ,pow_mul]; norm_num; ring
    simp only [ho,h0,h1,tsum_zero,
      double_L,show 2*(4*Real.pi) = 8*Real.pi by ring,tsum_mul_left]
    ring
  have ht : (∑' m, Q 1 m) + (∑' m, Q (-1) m) - (∑' m, Q (-Complex.I) m) -
      (∑' m, Q Complex.I m) = 8 * (L_sum (4*Real.pi)-2*L_sum (8*Real.pi)) := by
    rw [← ha.tsum_add hb,← (ha.add hb).tsum_sub hc,← ((ha.add hb).sub hc).tsum_sub hd,
      tsum_congr e,hv]
  rw [a,b,c,d]
  linear_combination (2*(Real.pi:ℂ))^2 * ht

private lemma term_alg (c u : ℂ) (hu0 : u ≠ 0) (h1mu : 1 - u ≠ 0) (h1pu : 1 + u ≠ 0)
    (h1mu2 : 1 - u ^ 2 ≠ 0) :
    c / (u⁻¹ + 1) = c * u / (1 - u) - 2 * (c * u ^ 2 / (1 - u ^ 2)) := by
  field_simp [hu0, h1mu, h1pu, h1mu2]
  ring

end OMA.P_mo_239037

open OMA.P_mo_239037 in
theorem OMA.solution : type_of% @OMA.S_mo_239037.main := by
  have h_lhs : ((∑' k : ℕ, (k : ℝ) / (Real.exp (Real.pi * k / 2) + 1) : ℝ) : ℂ) =
      L_sum (Real.pi / 2) - 2 * L_sum Real.pi := by
    rw [Complex.ofReal_tsum, L_sum_eq_nat (by positivity), L_sum_eq_nat (by positivity)]
    have hs1 : Summable (L_term (Real.pi / 2)) :=
      summable_nat_of_pnat (summable_L_sum (by positivity : (0 : ℝ) < Real.pi / 2))
    have hs2 : Summable fun k : ℕ => 2 * L_term Real.pi k :=
      (summable_nat_of_pnat (summable_L_sum Real.pi_pos)).mul_left 2
    rw [← tsum_mul_left, ← hs1.tsum_sub hs2]
    refine tsum_congr fun k => ?_
    rcases k with _ | k
    · simp [L_term]
    · dsimp only [L_term]
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      set u := Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ))
      have hu_norm : ‖u‖ < 1 := by
        dsimp only [u]
        rw [show -((Real.pi / 2 : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) =
          ((-Real.pi / 2 * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal, Real.exp_lt_one_iff]
        nlinarith [Real.pi_pos]
      have h1mu : 1 - u ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h, norm_one] at hu_norm; linarith)
      have h1pu : 1 + u ≠ 0 := by
        intro h
        have heq : u = -1 := eq_neg_of_add_eq_zero_right h
        rw [heq, norm_neg, norm_one] at hu_norm
        linarith
      have h1mu2 : 1 - u ^ 2 ≠ 0 := by
        rw [show (1 : ℂ) - u ^ 2 = (1 - u) * (1 + u) by ring]
        exact mul_ne_zero h1mu h1pu
      have hu2 : Complex.exp (-(Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ)) = u ^ 2 := by
        dsimp only [u]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have h_exp_pos : (Real.exp (Real.pi * ((k + 1 : ℕ) : ℝ) / 2) : ℂ) = u⁻¹ := by
        dsimp only [u]
        rw [Complex.ofReal_exp, ← Complex.exp_neg]
        congr 1
        push_cast; ring
      rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_natCast, hu2, h_exp_pos]
      simpa using term_alg ((k + 1 : ℕ) : ℂ) u (Complex.exp_ne_zero _) h1mu h1pu h1mu2
  rw [h_lhs, L_sum_relation, qPoly_comb_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring
