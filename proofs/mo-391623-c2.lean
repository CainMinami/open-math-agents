import OMAStatements.S_mo_391623_c2

open Real Set Filter
open scoped Topology
namespace Counterexample
noncomputable section

def s (x : ℝ) := 2 + cos x
def F (x : ℝ) := 2 * x + sin x

lemma pos (x : ℝ) : 0 < s x := by
  unfold s
  linarith [neg_one_le_cos x]

lemma nz (x : ℝ) : s x ≠ 0 := (pos x).ne'

lemma dF (x : ℝ) : HasDerivAt F (s x) x := by
  have h := ((hasDerivAt_id' x).const_mul (2 : ℝ)).add (hasDerivAt_sin x)
  rw [mul_one] at h
  exact h

lemma inj : Function.Injective F :=
  (strictMono_of_deriv_pos (f := F) fun x => by rw [(dF x).deriv]; exact pos x).injective

lemma onto (a : ℝ) : ∃ x, F x = a := by
  let u := -|a| - 1
  let v := |a| + 1
  have huv : u ≤ v := by unfold u v; linarith [abs_nonneg a]
  have ha : a ∈ Icc (F u) (F v) := by
    constructor
    · unfold F
      linarith [sin_le_one u, neg_abs_le a, show u = -|a| - 1 from rfl, abs_nonneg a]
    · unfold F
      linarith [neg_one_le_sin v, le_abs_self a, show v = |a| + 1 from rfl, abs_nonneg a]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc huv
    (show ContinuousOn F (Icc u v) from (show Continuous F by unfold F; fun_prop).continuousOn) ha
  exact ⟨x, hx⟩

lemma shift (x : ℝ) (n : ℤ) : F (x + n * (2 * π)) = F x + 4 * n * π := by
  unfold F
  rw [sin_add_int_mul_two_pi]
  ring

lemma negF (x : ℝ) : F (-x) = -F x := by simp [F]; ring

lemma phase (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (he : ∀ x, deriv f x = s x / s (f x)) (x : ℝ) :
    F (f x) - F x = F (f 0) - F 0 := by
  have hd (z : ℝ) : HasDerivAt (fun t => F (f t) - F t) 0 z := by
    have h := ((dF (f z)).comp z (hf z).hasDerivAt).sub (dF z)
    rw [he, mul_div_cancel₀ _ (nz _), sub_self] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) x 0


lemma distinct (x y C : ℝ) (hx : F x = -C / 2) (hy : F y = 2 * π - C / 2)
    (hn : sin (C / 2) ≠ 0) : s x ≠ s y := by
  intro h
  obtain ⟨n, h | h⟩ := cos_eq_cos_iff.mp (show cos x = cos y by unfold s at h; linarith)
  · have e : F y = F x + 4 * n * π := by
      rw [← shift, h]
      congr 1
      ring
    by_cases h0 : n ≤ 0
    · have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast h0
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hn0 pi_pos.le, pi_pos]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [mul_le_mul_of_nonneg_right hn1 pi_pos.le, pi_pos]
  · have e : F y = F (-x) + 4 * n * π := by
      rw [← shift, h]
      congr 1
      ring
    rw [negF] at e
    apply hn
    rw [show C / 2 = π + (↑(-n) : ℝ) * (2 * π) by push_cast; linarith, sin_add_int_mul_two_pi]
    simp

lemma energy {a b r v K : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (a / b)^2 + 1 / (a / b)^2 +
      (r * v + b⁻¹ - a⁻¹ * (a / b))^2 / a^2 = K) :
    (a^2 - b^2)^2 + (r * (b * v))^2 = (K - 2) * a^2 * b^2 := by
  rw [show a⁻¹ * (a / b) = b⁻¹ by field_simp, add_sub_cancel_right] at h
  field_simp at h
  linarith only [h]

end
end Counterexample
open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391623_c2.main) := by
  intro H
  have hp : Function.Periodic s (2 * π) := fun x => by simp [s]
  have hs : ContDiff ℝ ⊤ s := by unfold s; fun_prop
  have hne : s 0 ≠ s π := by norm_num [s]
  obtain ⟨h, K, ⟨r, hr, θ, hn⟩, he⟩ := H s (fun x => (s x)⁻¹) hp
    (fun x => congrArg Inv.inv (hp x)) hs (hs.inv nz) ⟨0, π, hne⟩
    ⟨0, π, fun e => hne (inv_injective e)⟩ nz
  let C := fun t => F (h t 0) - F 0
  have ph (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
      F (h t x) - F x = C t :=
    phase _ ((he t ht).1.1.differentiable (by simp)) (fun z => ((he t ht).2 z).2.1) x
  let V := fun t x => s (h t x) * deriv (fun u => h u x) t
  have dC (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
      HasDerivAt C (V t x) t := by
    have hd := ((dF (h t x)).comp t ((he t ht).2 x).1.hasDerivAt).sub_const (F x)
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (ph u hu x).symm
  have E (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
      (s x ^ 2 - s (h t x) ^ 2)^2 + (t * V t 0)^2 =
        (K - 2) * s x ^ 2 * s (h t x) ^ 2 := by
    rw [(dC t ht 0).unique (dC t ht x)]
    obtain ⟨_, hd, hk⟩ := (he t ht).2 x
    rw [hd] at hk
    exact energy (nz _) (nz _) hk
  have k : K - 2 ≠ 0 := by
    intro hk
    have e := E r hr 0
    rw [hk, zero_mul, zero_mul] at e
    have eq : s 0 ^ 2 - s (h r 0) ^ 2 = 0 := by
      nlinarith only [e, sq_nonneg (r * V r 0)]
    have eq' := (pow_left_inj₀ (pos 0).le (pos (h r 0)).le (by decide : 2 ≠ 0)).mp
      (sub_eq_zero.mp eq)
    unfold s at eq'
    rw [cos_zero] at eq'
    obtain ⟨n, en⟩ := (cos_eq_one_iff (h r 0)).mp (by linarith)
    apply hn n
    apply inj
    have e0 := shift 0 n
    rw [zero_add, en] at e0
    rw [shift]
    have ep := ph r hr θ
    unfold C at ep
    linarith [ph r hr θ]
  have first (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) (hx : F x = -C t / 2) :
      (t * V t 0)^2 = (K - 2) * s x ^ 4 := by
    have ex : h t x = -x := inj (by rw [negF]; linarith [ph t ht x])
    have e := E t ht x
    rw [ex, show s (-x) = s x by simp [s], sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add] at e
    rw [e]
    ring
  have z (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : sin (C t / 2) = 0 := by
    by_contra hz
    obtain ⟨x, hx⟩ := onto (-C t / 2)
    obtain ⟨y, hy⟩ := onto (2 * π - C t / 2)
    have ey : h t y = -y + (1 : ℤ) * (2 * π) := by
      apply inj
      rw [shift, negF, Int.cast_one]
      linarith [ph t ht y]
    have e := E t ht y
    rw [ey, show s (-y + (1 : ℤ) * (2 * π)) = s y by
          unfold s; rw [cos_add_int_mul_two_pi, cos_neg],
        sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, first t ht x hx] at e
    apply distinct x y (C t) hx hy hz
    apply (pow_left_inj₀ (pos x).le (pos y).le (by decide : 4 ≠ 0)).mp
    apply mul_left_cancel₀ k
    linarith only [e]
  have hd := ((dC r hr 0).div_const 2).sin
  have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (cos (C r / 2) * (V r 0 / 2)) r := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact (z t ht).symm
  have hc : cos (C r / 2) ≠ 0 := by
    intro hh
    have e := sin_sq_add_cos_sq (C r / 2)
    rw [z r hr, hh] at e
    norm_num at e
  have hv := (mul_eq_zero.mp (hzero.unique (hasDerivAt_const r (0 : ℝ)))).resolve_left hc
  obtain ⟨x, hx⟩ := onto (-C r / 2)
  have e := first r hr x hx
  rw [show V r 0 = 0 by linarith only [hv], mul_zero, zero_pow (by decide : 2 ≠ 0)] at e
  exact mul_ne_zero k (pow_ne_zero 4 (nz x)) e.symm
