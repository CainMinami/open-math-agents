import OMAStatements.S_arxiv_1802_08750_c2
import Mathlib

namespace P1802
open OMA.S_arxiv_1802_08750_c2 Filter Topology

lemma dU {U : ℝ → ℝ} (h : ContDiff ℝ 2 U) (y : ℝ) : HasDerivAt U (deriv U y) y :=
  (h.differentiable (by norm_num) y).hasDerivAt

lemma ddU {U : ℝ → ℝ} (h : ContDiff ℝ 2 U) (y : ℝ) :
    HasDerivAt (deriv U) (deriv (deriv U) y) y := by
  have : ContDiff ℝ 1 (deriv U) := by
    have h' : ContDiff ℝ (1 + 1) U := by simpa [one_add_one_eq_two] using h
    exact (contDiff_succ_iff_deriv.1 h').2.2
  exact (this.differentiable (by norm_num) y).hasDerivAt

lemma dt {V : ℝ → ℝ} {V' : ℝ} (x c h t : ℝ) (hV : HasDerivAt V V' (x - c * t + h)) :
    HasDerivAt (fun s => V (x - c * s + h)) (-c * V') t := by
  have h1 : HasDerivAt (fun s : ℝ => x - c * s + h) (-c) t := by
    have := (((hasDerivAt_id t).const_mul c).const_sub x).add_const h
    simpa using this
  have := HasDerivAt.comp t hV h1
  rw [mul_comm]; exact this

lemma dx {V : ℝ → ℝ} {V' : ℝ} (x c h t : ℝ) (hV : HasDerivAt V V' (x - c * t + h)) :
    HasDerivAt (fun y => V (y - c * t + h)) V' x := by
  have h1 : HasDerivAt (fun y : ℝ => y - c * t + h) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const (c * t)).add_const h
  have := HasDerivAt.comp x hV h1
  rw [mul_one] at this; exact this

lemma dtf {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (x c h : ℝ) :
    deriv (fun s => U (x - c * s + h)) = fun s => -c * deriv U (x - c * s + h) := by
  funext s; exact (dt x c h s (dU hU _)).deriv

lemma dxf {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (t c h : ℝ) :
    deriv (fun y => U (y - c * t + h)) = fun y => deriv U (y - c * t + h) := by
  funext s; exact (dx s c h t (dU hU _)).deriv

lemma sol {τ : ℝ} {g f : ℝ → ℝ} {c : ℝ} {U : ℝ → ℝ} (H : IsFront τ g f c U) (h : ℝ) :
    IsSolution τ g f (fun x t => U (x - c * t + h)) := by
  obtain ⟨hU, he, -, -⟩ := H
  refine ⟨hU.comp (by fun_prop), fun x t => ?_⟩
  have h1 := ((dt x c h t (ddU hU _)).const_mul (-c)).deriv
  have h2 := (dx x c h t (ddU hU _)).deriv
  simp only [dtf hU, dxf hU]
  rw [h1, h2]
  have := he (x - c * t + h)
  linear_combination (-1) * this

lemma mvt {V : ℝ → ℝ} {M : ℝ} (hd : Differentiable ℝ V) (hM : ∀ y, |deriv V y| ≤ M) (x h : ℝ)
    (hh : 0 < h) : |V (x + h) - V x| ≤ M * h := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := V) (C := M)
    (fun y _ => hd y) (fun y _ => hM y) convex_univ (Set.mem_univ x) (Set.mem_univ (x + h))
  simpa [Real.norm_eq_abs, abs_of_pos hh] using this

lemma notper {U : ℝ → ℝ} (h0 : Tendsto U atBot (𝓝 0)) (h1 : Tendsto U atTop (𝓝 1)) {h : ℝ}
    (hh : 0 < h) : ∃ y, U (y + h) ≠ U y := by
  by_contra hc
  push Not at hc
  have hp : ∀ n : ℕ, U (n * h) = U 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, ← hc (n * h)]; congr 1; push_cast; ring
  have hm : ∀ n : ℕ, U (-(n * h)) = U 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, ← hc (-((n + 1 : ℕ) * h))]; congr 1; push_cast; ring
  have t : Tendsto (fun n : ℕ => (n : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have a := (h1.comp t).congr hp
  have b := (h0.comp (tendsto_neg_atTop_atBot.comp t)).congr hm
  have a' := tendsto_nhds_unique a tendsto_const_nhds
  have b' := tendsto_nhds_unique b tendsto_const_nhds
  rw [← b'] at a'
  exact one_ne_zero a'

lemma notstable {τ : ℝ} {g f : ℝ → ℝ} {c : ℝ} {U : ℝ → ℝ} (H : IsFront τ g f c U)
    (hb : BoundedDerivs U) : ¬ NaivelyStable τ g f c U := by
  rintro ⟨ε, hε, hs⟩
  obtain ⟨M, hM⟩ := hb
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
  have hU := H.1
  set D := (M + 1) * (|c| + 1) with hD
  have hc := abs_nonneg c
  have hDp : 0 < D := by positivity
  set h := ε / (2 * D) with hh
  have hhp : 0 < h := by positivity
  have hDh : D * h = ε / 2 := by rw [hh]; field_simp
  have hMh : M * h ≤ ε / 2 := by
    rw [← hDh]; refine mul_le_mul_of_nonneg_right ?_ hhp.le
    nlinarith
  have hcMh : |c| * (M * h) ≤ ε / 2 := by
    rw [← hDh, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hhp.le
    nlinarith
  have e1 := mvt (hU.differentiable (by norm_num)) (fun y => (hM y).1)
  have e2 := mvt (fun y => (ddU hU y).differentiableAt) (fun y => (hM y).2)
  obtain ⟨y, hy⟩ := notper H.2.2.1 H.2.2.2 hhp
  have hd : 0 < |U (y + h) - U y| := abs_pos.2 (sub_ne_zero.2 hy)
  obtain ⟨T, hT⟩ := hs _ (sol H h) (by
    intro x
    have q := dtf hU x c h
    have q0 := dtf hU x c 0
    have q' := dxf hU 0 c h
    simp only [add_zero] at q0
    rw [q, q0, q']
    simp only [mul_zero, sub_zero]
    refine ⟨(e1 x h hhp).trans_lt (by linarith), (e2 x h hhp).trans_lt (by linarith), ?_⟩
    have : -c * deriv U (x + h) - -c * deriv U x = -c * (deriv U (x + h) - deriv U x) := by ring
    rw [this, abs_mul, abs_neg]
    have := mul_le_mul_of_nonneg_left (e2 x h hhp) hc
    linarith) _ hd
  have := hT T le_rfl (y + c * T)
  simp at this

lemma ld (k y : ℝ) : HasDerivAt (logistic k) (k * (logistic k y * (1 - logistic k y))) y := by
  have hp : 0 < 1 + Real.exp (-(k * y)) := by positivity
  have h1 : HasDerivAt (fun y => 1 + Real.exp (-(k * y))) (Real.exp (-(k * y)) * (-k)) y := by
    have : HasDerivAt (fun y => -(k * y)) (-k) y := by
      have := ((hasDerivAt_id y).const_mul k).fun_neg
      simpa using this
    exact this.exp.const_add 1
  have h2 := (hasDerivAt_const y (1 : ℝ)).div h1 hp.ne'
  refine h2.congr_deriv ?_
  unfold logistic
  field_simp
  ring

lemma ldf (k : ℝ) : deriv (logistic k) = fun y => k * (logistic k y * (1 - logistic k y)) :=
  funext fun y => (ld k y).deriv

lemma lddf (k : ℝ) : deriv (deriv (logistic k)) = fun y =>
    k ^ 2 * (logistic k y * (1 - logistic k y) * (1 - 2 * logistic k y)) := by
  rw [ldf]
  funext y
  have := ((ld k y).mul ((ld k y).const_sub 1)).const_mul k
  refine Eq.trans this.deriv ?_
  ring

lemma lpos (k y : ℝ) : 0 < logistic k y := by unfold logistic; positivity

lemma lone (k y : ℝ) : 1 - logistic k y = logistic k y * Real.exp (-(k * y)) := by
  have hp : 0 < 1 + Real.exp (-(k * y)) := by positivity
  unfold logistic; field_simp; ring

lemma llt (k y : ℝ) : logistic k y < 1 := by
  have := mul_pos (lpos k y) (Real.exp_pos (-(k * y)))
  linarith [lone k y]

lemma lbd (k : ℝ) (hk : 0 < k) : BoundedDerivs (logistic k) := by
  refine ⟨k + k ^ 2, fun y => ?_⟩
  have a := lpos k y
  have b := llt k y
  rw [lddf, ldf]
  have c1 : 0 < logistic k y * (1 - logistic k y) := mul_pos a (by linarith)
  have c2 : logistic k y * (1 - logistic k y) ≤ 1 := by nlinarith
  constructor
  · simp only
    rw [abs_of_pos (mul_pos hk c1)]
    nlinarith
  · simp only
    rw [abs_mul, abs_mul, abs_of_pos c1, abs_of_pos (by positivity : 0 < k ^ 2)]
    have c3 : |1 - 2 * logistic k y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have c4 := mul_le_one₀ c2 (abs_nonneg _) c3
    nlinarith [sq_nonneg k, sq_pos_of_pos hk]

lemma part3 (τ κ α : ℝ) (hτ : 0 ≤ τ) (hκ : 0 < κ) :
    0 < rate τ κ α ∧ speed τ κ α ^ 2 * τ < 1 ∧
      IsFront τ (fun _ => 1) (cubic κ α) (speed τ κ α) (logistic (rate τ κ α)) := by
  have hp : 0 < κ / 2 + τ * κ ^ 2 * (α - 1 / 2) ^ 2 := by positivity
  have hk : 0 < rate τ κ α := Real.sqrt_pos.2 hp
  have hk2 : rate τ κ α ^ 2 = κ / 2 + τ * κ ^ 2 * (α - 1 / 2) ^ 2 := Real.sq_sqrt hp.le
  have hck : speed τ κ α * rate τ κ α = κ * (α - 1 / 2) := by
    unfold speed; field_simp
  generalize rate τ κ α = k at *
  generalize speed τ κ α = c at *
  have key : (1 - c ^ 2 * τ) * k ^ 2 = κ / 2 := by
    have : c ^ 2 * k ^ 2 = (κ * (α - 1 / 2)) ^ 2 := by rw [← hck]; ring
    linear_combination hk2 - τ * this
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < (1 - c ^ 2 * τ) * k ^ 2 := by rw [key]; positivity
    have := pos_of_mul_pos_left this (by positivity)
    linarith
  · have : logistic k = fun y => 1 / (1 + Real.exp (-(k * y))) := rfl
    rw [this]
    exact contDiff_const.div (by fun_prop) (fun y => by positivity)
  · intro y
    rw [lddf, ldf]
    simp only [cubic]
    generalize logistic k y = u
    linear_combination (u * (1 - u) * (1 - 2 * u)) * key + (u * (1 - u)) * hck
  · have t : Tendsto (fun y : ℝ => 1 + Real.exp (-(k * y))) atBot atTop := by
      refine tendsto_atTop_add_const_left _ _ (Real.tendsto_exp_atTop.comp ?_)
      exact tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot hk)
    have := t.inv_tendsto_atTop
    refine this.congr fun y => ?_
    simp [logistic]
  · have t : Tendsto (fun y : ℝ => 1 + Real.exp (-(k * y))) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp ?_)
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)
    have := (tendsto_const_nhds (x := (1 : ℝ))).div t (by norm_num)
    rw [add_zero, div_one] at this
    exact this

end P1802

open OMA.S_arxiv_1802_08750_c2 P1802

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08750_c2.main := by
  refine ⟨fun τ g f c U H => ⟨sol H, notstable H⟩, fun τ κ α hτ hκ _ _ => ?_⟩
  obtain ⟨hk, hc, hF⟩ := part3 τ κ α hτ hκ
  have hb := lbd _ hk
  refine ⟨hF, hc, ?_, fun y => ⟨lpos _ y, llt _ y, ?_, ?_⟩, hb, notstable hF hb⟩
  · refine strictMono_of_deriv_pos fun y => ?_
    rw [ldf]
    exact mul_pos hk (mul_pos (lpos _ y) (by linarith [llt (rate τ κ α) y]))
  · have h1 := lone (rate τ κ α) y
    have h2 := lpos (rate τ κ α) y
    have h3 : logistic (rate τ κ α) y * Real.exp (-(rate τ κ α * y)) ≤ 1 := by linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h3
    exact h3
  · rw [lone]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (llt _ y).le
