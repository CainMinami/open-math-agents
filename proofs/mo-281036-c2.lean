import OMAStatements.S_mo_281036_c2
import Mathlib

/-!
Every k ≠ 0 is uniquely d • p with d = gcd(k) ≥ 1 and p primitive, and the term at d • p is |p| q^d with
q = e^{-s|p|}; summing the geometric series in d gives |p| q / (1 - q) = |p| / (e^{s|p|} - 1).
Absolute convergence: |k| e^{-σ|k|} ≤ 24 / (σ⁴ |k|³) and ∑ ‖k‖^{-3} < ∞ over ℤ².
-/

namespace Regroup

open OMA.S_mo_281036_c2

abbrev Z := {k : ℤ × ℤ // k ≠ 0}
abbrev P := {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1}

lemma absK_nonneg (k : ℤ × ℤ) : 0 ≤ absK k := Real.sqrt_nonneg _

lemma absK_smul (d : ℤ) (k : ℤ × ℤ) : absK (d • k) = |(d : ℝ)| * absK k := by
  unfold absK
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; ring

lemma absK_pos {k : ℤ × ℤ} (hk : k ≠ 0) : 0 < absK k := by
  unfold absK
  apply Real.sqrt_pos.2
  rcases k with ⟨a, b⟩
  have : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact hk (by rw [h.1, h.2]; rfl)
  rcases this with h | h
  · have : (0:ℝ) < (a:ℝ) ^ 2 := by positivity
    simp only; nlinarith [sq_nonneg (b:ℝ)]
  · have : (0:ℝ) < (b:ℝ) ^ 2 := by positivity
    simp only; nlinarith [sq_nonneg (a:ℝ)]

lemma gcd_smul (d : ℤ) (k : ℤ × ℤ) : Int.gcd (d • k).1 (d • k).2 = d.natAbs * Int.gcd k.1 k.2 := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; exact Int.gcd_mul_left _ _ _

lemma P_ne (p : P) : p.1 ≠ 0 := by
  intro h; have := p.2; rw [h] at this; simp at this

def phi (x : P × ℕ) : Z :=
  ⟨((x.2 + 1 : ℕ) : ℤ) • x.1.1, by
    intro h
    rcases smul_eq_zero.1 h with h | h
    · omega
    · exact P_ne x.1 h⟩

lemma phi_bij : Function.Bijective phi := by
  constructor
  · rintro ⟨p, n⟩ ⟨q, m⟩ h
    have h1 : ((n + 1 : ℕ) : ℤ) • p.1 = ((m + 1 : ℕ) : ℤ) • q.1 := congrArg Subtype.val h
    have hg := congrArg (fun k : ℤ × ℤ => Int.gcd k.1 k.2) h1
    simp only [gcd_smul, p.2, q.2, mul_one, Int.natAbs_natCast] at hg
    have hnm : n = m := by omega
    subst hnm
    have : p.1 = q.1 := smul_right_injective (ℤ × ℤ) (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0) h1
    rw [Subtype.ext this]
  · rintro ⟨k, hk⟩
    have hd : 0 < Int.gcd k.1 k.2 := by
      rw [Int.gcd_pos_iff]
      by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
    refine ⟨(⟨(k.1 / (Int.gcd k.1 k.2 : ℤ), k.2 / (Int.gcd k.1 k.2 : ℤ)), Int.gcd_div_gcd_div_gcd hd⟩,
      Int.gcd k.1 k.2 - 1), ?_⟩
    apply Subtype.ext
    simp only [phi]
    rw [show Int.gcd k.1 k.2 - 1 + 1 = Int.gcd k.1 k.2 by omega]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]; exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    · simp only [Prod.smul_snd, smul_eq_mul]; exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

lemma term_phi (s : ℂ) (x : P × ℕ) :
    term s (phi x).1 = (absK x.1.1 : ℂ) * Complex.exp (-s * absK x.1.1) ^ (x.2 + 1) := by
  simp only [phi, term, absK_smul, gcd_smul, x.1.2, mul_one, Int.natAbs_natCast]
  rw [← Complex.exp_nat_mul]
  have h0 : ((x.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ha : |(((x.2 + 1 : ℕ) : ℤ) : ℝ)| = ((x.2 + 1 : ℕ) : ℝ) := by
    rw [Int.cast_natCast]; exact abs_of_nonneg (Nat.cast_nonneg _)
  rw [ha, mul_div_cancel_left₀ _ h0]
  congr 1
  push_cast; ring

lemma norm_exp (s : ℂ) (r : ℝ) : ‖Complex.exp (-s * r)‖ = Real.exp (-s.re * r) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma summable_term (s : ℂ) (hs : 0 < s.re) : Summable (fun k : Z => ‖term s k.1‖) := by
  set σ := s.re
  have hS : Summable fun k : ℤ × ℤ => ‖(finTwoArrowEquiv ℤ).symm k‖ ^ (-(3:ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)).comp_injective
      (finTwoArrowEquiv ℤ).symm.injective
  refine ((hS.subtype _).mul_left (24 / σ ^ 4)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  rintro ⟨k, hk⟩
  have hr := absK_pos hk
  set r := absK k
  have hx : ‖(finTwoArrowEquiv ℤ).symm k‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_
    fin_cases i
    · simp only [finTwoArrowEquiv_symm_apply, Fin.zero_eta, Matrix.cons_val_zero, Int.norm_eq_abs]
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (k.2 : ℝ)])
    · simp only [finTwoArrowEquiv_symm_apply, Fin.mk_one, Matrix.cons_val_one, Int.norm_eq_abs]
      exact Real.abs_le_sqrt (by simp; nlinarith [sq_nonneg (k.1 : ℝ)])
  have hx0 : 0 < ‖(finTwoArrowEquiv ℤ).symm k‖ := by
    rw [norm_pos_iff]; intro h; apply hk
    have := congrArg (finTwoArrowEquiv ℤ) h
    simpa [Prod.zero_eq_mk] using this
  have hg : (1 : ℝ) ≤ Int.gcd k.1 k.2 := by
    have : 0 < Int.gcd k.1 k.2 := by
      rw [Int.gcd_pos_iff]; by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
    exact_mod_cast this
  have e1 : ‖term s k‖ = r / Int.gcd k.1 k.2 * Real.exp (-σ * r) := by
    rw [term, norm_mul, norm_exp, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr.le (by linarith))]
  rw [e1]
  have hexp : (σ * r) ^ 4 / 24 ≤ Real.exp (σ * r) := by
    have := Real.pow_div_factorial_le_exp (x := σ * r) (by positivity) 4
    simpa [Nat.factorial] using this
  have e2 : Real.exp (-σ * r) = 1 / Real.exp (σ * r) := by rw [neg_mul, Real.exp_neg, one_div]
  have hpow : ‖(finTwoArrowEquiv ℤ).symm k‖ ^ (-(3:ℝ)) = 1 / ‖(finTwoArrowEquiv ℤ).symm k‖ ^ 3 := by
    rw [Real.rpow_neg (norm_nonneg _), one_div]; norm_cast
  change _ ≤ 24 / σ ^ 4 * ‖(finTwoArrowEquiv ℤ).symm k‖ ^ (-(3:ℝ))
  rw [hpow, e2]
  calc r / Int.gcd k.1 k.2 * (1 / Real.exp (σ * r)) ≤ r * (1 / ((σ * r) ^ 4 / 24)) := by
        apply mul_le_mul (div_le_self hr.le hg) _ (by positivity) hr.le
        exact one_div_le_one_div_of_le (by positivity) hexp
    _ = 24 / σ ^ 4 * (1 / r ^ 3) := by field_simp
    _ ≤ 24 / σ ^ 4 * (1 / ‖(finTwoArrowEquiv ℤ).symm k‖ ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hx 3)

lemma fiber (s : ℂ) (hs : 0 < s.re) (p : P) :
    HasSum (fun n : ℕ => term s (phi (p, n)).1) (primTerm s p.1) := by
  have hr := absK_pos (P_ne p)
  set r := absK p.1
  set q := Complex.exp (-s * r)
  have hq : ‖q‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]; nlinarith
  simp_rw [term_phi]
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left ((r : ℂ) * q)
  have e : ∀ n : ℕ, (r : ℂ) * q * q ^ n = (r : ℂ) * q ^ (n + 1) := fun n => by ring
  simp_rw [e] at h
  suffices hh : primTerm s p.1 = (r : ℂ) * q * (1 - q)⁻¹ by rw [hh]; exact h
  have hE : Complex.exp (s * r) * q = 1 := by rw [← Complex.exp_add]; simp
  have h1 : Complex.exp (s * r) - 1 ≠ 0 := by
    intro h0
    have : ‖Complex.exp (s * r)‖ = 1 := by rw [sub_eq_zero.1 h0]; simp
    rw [Complex.norm_exp] at this
    simp at this
    rcases this with h | h
    · linarith
    · linarith
  have h2 : 1 - q ≠ 0 := by
    intro h0; rw [← sub_eq_zero.1 h0] at hq; simp at hq
  rw [show primTerm s p.1 = (r : ℂ) / (Complex.exp (s * r) - 1) from rfl]
  rw [div_eq_iff h1, mul_assoc, mul_assoc, inv_mul_eq_div, eq_comm, mul_div_assoc']
  have : q * (Complex.exp (s * r) - 1) = 1 - q := by linear_combination hE
  rw [this, div_self h2, mul_one]

end Regroup

open Regroup OMA.S_mo_281036_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_281036_c2.main := by
  intro s hs
  have hN := summable_term s hs
  let e := Equiv.ofBijective phi phi_bij
  have hN' : Summable (fun x : P × ℕ => ‖term s (phi x).1‖) :=
    (e.summable_iff (f := fun k : Z => ‖term s k.1‖)).2 hN
  have hT := hN.of_norm.hasSum
  have hT' : HasSum (fun x : P × ℕ => term s (phi x).1) (∑' k : Z, term s k.1) :=
    (e.hasSum_iff (f := fun k : Z => term s k.1)).2 hT
  have hP := hT'.prod_fiberwise (fun p => fiber s hs p)
  have hG := hN'.hasSum.prod_fiberwise (fun p => (hN'.prod_factor p).hasSum)
  refine ⟨hN, ?_, hP.tsum_eq.symm⟩
  refine hG.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  rw [← (fiber s hs p).tsum_eq]
  exact norm_tsum_le_tsum_norm (hN'.prod_factor p)
