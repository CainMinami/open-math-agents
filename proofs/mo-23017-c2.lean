import OMAStatements.S_mo_23017_c2
import Mathlib

namespace P23017
open OMA.S_mo_23017_c2

lemma dot_pos {v : Fin 3 → ℝ} (h : v ≠ 0) : 0 < v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
  have h1 : v ⬝ᵥ v ≠ 0 := fun e => h (dotProduct_self_eq_zero.mp e)
  rw [dotProduct, Fin.sum_univ_three] at h1
  have h2 := add_nonneg (add_nonneg (mul_self_nonneg (v 0)) (mul_self_nonneg (v 1)))
    (mul_self_nonneg (v 2))
  exact lt_of_le_of_ne h2 h1.symm

/-- Three nonzero pairwise orthogonal vectors: a vector orthogonal to all of them is zero. -/
lemma orth_zero {a b c x : Fin 3 → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0)
    (xa : x ⬝ᵥ a = 0) (xb : x ⬝ᵥ b = 0) (xc : x ⬝ᵥ c = 0) : x = 0 := by
  have pa := dot_pos ha
  have pb := dot_pos hb
  have pc := dot_pos hc
  simp only [dotProduct, Fin.sum_univ_three] at *
  set D := a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0)
    + a 2 * (b 0 * c 1 - b 1 * c 0) with hD
  set A := a 0 * a 0 + a 1 * a 1 + a 2 * a 2 with hA
  set B := b 0 * b 0 + b 1 * b 1 + b 2 * b 2 with hB
  set C := c 0 * c 0 + c 1 * c 1 + c 2 * c 2 with hC
  have hG : D ^ 2 = A * B * C := by
    have : D ^ 2 = A * (B * C - (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) ^ 2)
      - (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * C
          - (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) * (a 0 * c 0 + a 1 * c 1 + a 2 * c 2))
      + (a 0 * c 0 + a 1 * c 1 + a 2 * c 2) * ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2)
          * (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) - B * (a 0 * c 0 + a 1 * c 1 + a 2 * c 2)) := by
      rw [hD, hA, hB, hC]; ring
    rw [this, hab, hac, hbc]; ring
  have hD0 : D ≠ 0 := by
    intro h
    rw [h] at hG
    have := mul_pos (mul_pos pa pb) pc
    rw [← hG] at this
    norm_num at this
  funext i
  have hi : D * x i = 0 := by
    fin_cases i
    · change D * x 0 = 0
      rw [hD]
      linear_combination (b 1 * c 2 - b 2 * c 1) * xa + (c 1 * a 2 - c 2 * a 1) * xb
        + (a 1 * b 2 - a 2 * b 1) * xc
    · change D * x 1 = 0
      rw [hD]
      linear_combination (b 2 * c 0 - b 0 * c 2) * xa + (c 2 * a 0 - c 0 * a 2) * xb
        + (a 2 * b 0 - a 0 * b 2) * xc
    · change D * x 2 = 0
      rw [hD]
      linear_combination (b 0 * c 1 - b 1 * c 0) * xa + (c 0 * a 1 - c 1 * a 0) * xb
        + (a 0 * b 1 - a 1 * b 0) * xc
  exact (mul_eq_zero.mp hi).resolve_left hD0

lemma hasDerivAt_dot (w : Fin 3 → ℝ) {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun s => w ⬝ᵥ f s) (w ⬝ᵥ f') t := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp h i).const_mul (w i)

lemma dot_const_zero (w : Fin 3 → ℝ) {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t c : ℝ}
    (h : HasDerivAt f f' t) (hc : ∀ s, w ⬝ᵥ f s = c) : w ⬝ᵥ f' = 0 := by
  have h1 := hasDerivAt_dot w h
  have h2 : (fun s => w ⬝ᵥ f s) = fun _ => c := funext hc
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const t c)

/-- Derivative of `a b' - ...` type expressions divided by the norm of `n` vanishes. -/
lemma quot_deriv {W q : ℝ → ℝ} {m t : ℝ} (hW : HasDerivAt W (m * W t) t)
    (hq : HasDerivAt q (2 * m * q t) t) (pos : 0 < q t) :
    HasDerivAt (fun s => W s / √(q s)) 0 t := by
  have hs : √(q t) ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  have h := hW.div (hq.sqrt pos.ne') hs
  refine h.congr_deriv ?_
  have e : q t = √(q t) * √(q t) := (Real.mul_self_sqrt pos.le).symm
  have : 2 * m * q t / (2 * √(q t)) = m * √(q t) := by
    rw [div_eq_iff (by positivity)]
    linear_combination (2 * m) * e
  rw [this]
  have : m * W t * √(q t) - W t * (m * √(q t)) = 0 := by ring
  rw [this, zero_div]

end P23017

open P23017 OMA.S_mo_23017_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_23017_c2.main := by
  rintro F r ⟨hF, hr, hS⟩ hgeo
  have hr1 : ∀ t, HasDerivAt r (deriv r t) t := fun t =>
    (hr.differentiable (by norm_num) t).hasDerivAt
  have hr2 : ∀ t, HasDerivAt (deriv r) (deriv (deriv r) t) t := fun t =>
    ((hr.differentiable_deriv_two) t).hasDerivAt
  have hN : ∀ t, HasDerivAt (fun s => grad F (r s)) (deriv (fun s => grad F (r s)) t) t := by
    intro t
    have h1 : Differentiable ℝ (fderiv ℝ F) :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have h2 : Differentiable ℝ (fun s => grad F (r s)) := by
      rw [differentiable_pi]
      intro i
      exact (h1.comp (hr.differentiable (by norm_num))).clm_apply (differentiable_const _)
    exact (h2 t).hasDerivAt
  have horth : ∀ t, grad F (r t) ⬝ᵥ deriv r t = 0 := by
    intro t
    have h1 := ((hF.differentiable (by norm_num) (r t)).hasFDerivAt).comp_hasDerivAt t (hr1 t)
    have h2 : (F ∘ r) = fun _ => 0 := funext fun s => (hS s).1
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const t (0 : ℝ))
    rw [← h3]
    conv_rhs => rw [← Finset.univ_sum_single (deriv r t), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (deriv r t i) : Fin 3 → ℝ) = deriv r t i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
    rfl
  have part1 : IsCurvatureLine F r → IsPlanar r := by
    intro hcl
    set N := fun s => grad F (r s) with hNdef
    set T := deriv r with hT
    let q : ℝ → ℝ := fun s => N s 0 * N s 0 + N s 1 * N s 1 + N s 2 * N s 2
    have qpos : ∀ s, 0 < q s := fun s => dot_pos (hS s).2.1
    let W : Fin 3 → ℝ → ℝ := ![fun s => T s 1 * N s 2 - T s 2 * N s 1,
      fun s => T s 2 * N s 0 - T s 0 * N s 2, fun s => T s 0 * N s 1 - T s 1 * N s 0]
    have hB : ∀ i t, HasDerivAt (fun s => W i s / √(q s)) 0 t := by
      intro i t
      obtain ⟨k, hk⟩ := hgeo t
      obtain ⟨l, m, hlm⟩ := hcl t
      have dT : ∀ j, HasDerivAt (fun s => T s j) (k * N t j) t := fun j => by
        have := hasDerivAt_pi.mp (hr2 t) j
        rwa [hk] at this
      have dN : ∀ j, HasDerivAt (fun s => N s j) (l * T t j + m * N t j) t := fun j => by
        have := hasDerivAt_pi.mp (hN t) j
        rwa [hlm] at this
      have ho := horth t
      rw [dotProduct, Fin.sum_univ_three] at ho
      change N t 0 * T t 0 + N t 1 * T t 1 + N t 2 * T t 2 = 0 at ho
      refine quot_deriv (m := m) ?_ ?_ (qpos t)
      · fin_cases i
        · refine (((dT 1).mul (dN 2)).sub ((dT 2).mul (dN 1))).congr_deriv ?_
          change _ = m * (T t 1 * N t 2 - T t 2 * N t 1); ring
        · refine (((dT 2).mul (dN 0)).sub ((dT 0).mul (dN 2))).congr_deriv ?_
          change _ = m * (T t 2 * N t 0 - T t 0 * N t 2); ring
        · refine (((dT 0).mul (dN 1)).sub ((dT 1).mul (dN 0))).congr_deriv ?_
          change _ = m * (T t 0 * N t 1 - T t 1 * N t 0); ring
      · refine ((((dN 0).mul (dN 0)).add ((dN 1).mul (dN 1))).add
          ((dN 2).mul (dN 2))).congr_deriv ?_
        change _ = 2 * m * (N t 0 * N t 0 + N t 1 * N t 1 + N t 2 * N t 2)
        linear_combination (2 * l) * ho
    have hconst : ∀ i t, W i t / √(q t) = W i 0 / √(q 0) := fun i t =>
      is_const_of_deriv_eq_zero (fun s => (hB i s).differentiableAt) (fun s => (hB i s).deriv) t 0
    let w : Fin 3 → ℝ := fun i => W i 0 / √(q 0)
    have hw0 : ∀ t, w ⬝ᵥ T t = 0 := by
      intro t
      have : ∀ i, w i = W i t / √(q t) := fun i => (hconst i t).symm
      rw [dotProduct, Fin.sum_univ_three, this, this, this]
      change (T t 1 * N t 2 - T t 2 * N t 1) / _ * _ + (T t 2 * N t 0 - T t 0 * N t 2) / _ * _
        + (T t 0 * N t 1 - T t 1 * N t 0) / _ * _ = 0
      ring
    refine ⟨w, ?_, ?_⟩
    · intro h
      have hW0 : ∀ i, W i 0 = 0 := fun i => by
        have := congrFun h i
        exact (div_eq_zero_iff.mp this).resolve_right (Real.sqrt_pos.mpr (qpos 0)).ne'
      have h0 : T 0 1 * N 0 2 - T 0 2 * N 0 1 = 0 := hW0 0
      have h1 : T 0 2 * N 0 0 - T 0 0 * N 0 2 = 0 := hW0 1
      have h2 : T 0 0 * N 0 1 - T 0 1 * N 0 0 = 0 := hW0 2
      have ho := horth 0
      rw [dotProduct, Fin.sum_univ_three] at ho
      change N 0 0 * T 0 0 + N 0 1 * T 0 1 + N 0 2 * T 0 2 = 0 at ho
      have pT := dot_pos (hS 0).2.2
      have pN := qpos 0
      have : (T 0 0 * T 0 0 + T 0 1 * T 0 1 + T 0 2 * T 0 2) * q 0 = 0 := by
        change _ * (N 0 0 * N 0 0 + N 0 1 * N 0 1 + N 0 2 * N 0 2) = 0
        linear_combination (T 0 1 * N 0 2 - T 0 2 * N 0 1) * h0
          + (T 0 2 * N 0 0 - T 0 0 * N 0 2) * h1 + (T 0 0 * N 0 1 - T 0 1 * N 0 0) * h2
          + (N 0 0 * T 0 0 + N 0 1 * T 0 1 + N 0 2 * T 0 2) * ho
      exact (mul_pos pT pN).ne' this
    · intro t
      have hd : ∀ s, HasDerivAt (fun s => w ⬝ᵥ r s) 0 s := fun s => by
        rw [← hw0 s]; exact hasDerivAt_dot w (hr1 s)
      exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0
  refine ⟨part1, fun hne => ⟨part1, ?_⟩⟩
  rintro ⟨w, hw, hpl⟩ t
  have h1 : ∀ s, w ⬝ᵥ deriv r s = 0 := fun s => dot_const_zero w (hr1 s) hpl
  have h2 : ∀ s, w ⬝ᵥ grad F (r s) = 0 := by
    intro s
    have h3 := dot_const_zero w (hr2 s) h1
    obtain ⟨k, hk⟩ := hgeo s
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hne s (by rw [hk, zero_smul])
    rw [hk, dotProduct_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_left hk0
  have h3 := dot_const_zero w (hN t) h2
  set N := grad F (r t)
  set T := deriv r t
  set N' := deriv (fun s => grad F (r s)) t
  have hTT : T ⬝ᵥ T ≠ 0 := fun e => (hS t).2.2 (dotProduct_self_eq_zero.mp e)
  have hNN : N ⬝ᵥ N ≠ 0 := fun e => (hS t).2.1 (dotProduct_self_eq_zero.mp e)
  have hNT : N ⬝ᵥ T = 0 := horth t
  have hTN : T ⬝ᵥ N = 0 := by rw [dotProduct_comm]; exact hNT
  refine ⟨N' ⬝ᵥ T / T ⬝ᵥ T, N' ⬝ᵥ N / N ⬝ᵥ N, ?_⟩
  have key : N' - ((N' ⬝ᵥ T / T ⬝ᵥ T) • T + (N' ⬝ᵥ N / N ⬝ᵥ N) • N) = 0 := by
    have hT0 : T ≠ 0 := (hS t).2.2
    have hN0 : N ≠ 0 := (hS t).2.1
    have hTw : T ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact h1 t
    have hNw : N ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact h2 t
    refine orth_zero hT0 hN0 hw hTN hTw hNw ?_ ?_ ?_
    · rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hNT]
      simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hTT, sub_self]
    · rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hTN]
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hNN, sub_self]
    · rw [dotProduct_comm, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, h3,
        dotProduct_comm w T, dotProduct_comm w N, hTw, hNw]
      simp
  exact sub_eq_zero.mp key
