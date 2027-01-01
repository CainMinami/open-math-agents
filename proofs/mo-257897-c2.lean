import OMAStatements.S_mo_257897_c2
import Mathlib

namespace Dirichlet257897

open Real Set

theorem hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun x => Real.sin (k * x)) (k * Real.cos (k * x)) x := by
  have := ((hasDerivAt_id x).const_mul k).sin
  simpa [mul_comm] using this

theorem hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun x => Real.cos (k * x)) (-(k * Real.sin (k * x))) x := by
  have := ((hasDerivAt_id x).const_mul k).cos
  simpa [mul_comm] using this

/-- No eigenfunction for `u'' = μ u` with `μ ≥ 0` vanishing at `0` and `π`. -/
theorem no_nonpos (u : ℝ → ℝ) (μ : ℝ) (hμ : 0 ≤ μ) (h1 : Differentiable ℝ u)
    (h2 : Differentiable ℝ (deriv u)) (he : ∀ x, deriv (deriv u) x = μ * u x)
    (h0 : u 0 = 0) (hπ : u π = 0) : ∀ x ∈ Ioo 0 π, u x = 0 := by
  set G : ℝ → ℝ := fun x => u x * deriv u x
  have hG : ∀ x, HasDerivAt G (deriv u x * deriv u x + u x * (μ * u x)) x := by
    intro x
    have := (h1 x).hasDerivAt.mul (h2 x).hasDerivAt
    rw [he x] at this; exact this
  have hGd : Differentiable ℝ G := fun x => (hG x).differentiableAt
  have hmono : Monotone G := by
    apply monotone_of_deriv_nonneg hGd
    intro x; rw [(hG x).deriv]; nlinarith [sq_nonneg (deriv u x), sq_nonneg (u x)]
  have hG0 : ∀ y ∈ Icc 0 π, G y = 0 := by
    intro y hy
    have a := hmono hy.1
    have b := hmono hy.2
    simp only [G, h0, hπ, zero_mul] at a b
    exact le_antisymm b a
  intro x hx
  have hsq : ∀ y, HasDerivAt (fun y => u y * u y) (2 * G y) y := by
    intro y
    have := (h1 y).hasDerivAt.mul (h1 y).hasDerivAt
    have e : deriv u y * u y + u y * deriv u y = 2 * G y := by simp only [G]; ring
    rw [e] at this; exact this
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun y => u y * u y) (fun y => 2 * G y) hx.1
    ((h1.continuous.mul h1.continuous).continuousOn) (fun y _ => hsq y)
  rw [hG0 c ⟨hc.1.le, hc.2.le.trans hx.2.le⟩, h0] at hc'
  have hx0 : x - 0 ≠ 0 := by linarith [hx.1]
  field_simp at hc'
  nlinarith [sq_nonneg (u x)]

end Dirichlet257897

open Dirichlet257897 Real Set OMA.S_mo_257897_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_257897_c2.main := by
  intro κ hκ
  refine ⟨?_, ?_⟩
  · intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have d1 : deriv (fun x => Real.sin (m * x)) = fun x => m * Real.cos (m * x) := by
      ext x; exact (hasDerivAt_sin_mul m x).deriv
    have d2 : ∀ x, HasDerivAt (fun x => (m : ℝ) * Real.cos (m * x)) (m * -(m * Real.sin (m * x))) x :=
      fun x => (hasDerivAt_cos_mul m x).const_mul _
    refine ⟨fun x => (hasDerivAt_sin_mul m x).differentiableAt, ?_, ?_, by simp, ?_, ?_⟩
    · rw [d1]; exact fun x => (d2 x).differentiableAt
    · intro x; rw [d1, (d2 x).deriv]; ring
    · simp only; rw [Real.sin_nat_mul_pi]
    · refine ⟨π / (2 * m), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [Real.pi_pos]
      · simp only
        rw [show (m : ℝ) * (π / (2 * m)) = π / 2 by field_simp, Real.sin_pi_div_two]
        norm_num
  · rintro a u ⟨h1, h2, he, h0, hπ, x₀, hx₀, hux₀⟩
    set lam := a / κ
    have he' : ∀ x, deriv (deriv u) x = -lam * u x := by
      intro x; have := he x; simp only [lam]; field_simp; linarith
    by_cases hl : 0 < lam
    · set k := Real.sqrt lam
      have hk : 0 < k := Real.sqrt_pos.mpr hl
      have hkk : k * k = lam := Real.mul_self_sqrt hl.le
      set c := deriv u 0 / k
      set v : ℝ → ℝ := fun x => u x - c * Real.sin (k * x)
      set w : ℝ → ℝ := fun x => deriv u x - c * (k * Real.cos (k * x))
      have hv : ∀ x, HasDerivAt v (w x) x :=
        fun x => (h1 x).hasDerivAt.sub ((hasDerivAt_sin_mul k x).const_mul c)
      have hw : ∀ x, HasDerivAt w (-lam * u x - c * (k * -(k * Real.sin (k * x)))) x := by
        intro x
        have := (h2 x).hasDerivAt.sub (((hasDerivAt_cos_mul k x).const_mul k).const_mul c)
        rw [he' x] at this; exact this
      set E : ℝ → ℝ := fun x => w x * w x + lam * (v x * v x)
      have hE : ∀ x, HasDerivAt E 0 x := by
        intro x
        have := ((hw x).mul (hw x)).add (((hv x).mul (hv x)).const_mul lam)
        have e : (-lam * u x - c * (k * -(k * Real.sin (k * x)))) * w x +
            w x * (-lam * u x - c * (k * -(k * Real.sin (k * x)))) +
            lam * (w x * v x + v x * w x) = 0 := by
          simp only [v, w]; rw [← hkk]; ring
        rw [e] at this; exact this
      have hEc : ∀ x, E x = E 0 :=
        fun x => is_const_of_deriv_eq_zero (fun y => (hE y).differentiableAt)
          (fun y => (hE y).deriv) x 0
      have hE0 : E 0 = 0 := by
        simp only [E, v, w, h0, mul_zero, Real.sin_zero, Real.cos_zero, c]
        field_simp; ring
      have hv0 : ∀ x, v x = 0 := by
        intro x
        have := hEc x; rw [hE0] at this
        simp only [E] at this
        have : lam * (v x * v x) = 0 := by nlinarith [mul_self_nonneg (w x), mul_self_nonneg (v x)]
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hl.ne'
        · exact mul_self_eq_zero.mp h
      have hu : ∀ x, u x = c * Real.sin (k * x) := by
        intro x; have := hv0 x; simp only [v] at this; linarith
      have hc : c ≠ 0 := by
        intro hc; apply hux₀; rw [hu, hc, zero_mul]
      have hs : Real.sin (k * π) = 0 := by
        have := hπ; rw [hu] at this
        exact (mul_eq_zero.mp this).resolve_left hc
      rw [show k * π = π * k by ring] at hs
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
      have hkn : k = n := by
        have := Real.pi_pos
        nlinarith
      have hnpos : 0 < n := by
        have : (0 : ℝ) < n := hkn ▸ hk
        exact_mod_cast this
      refine ⟨n.toNat, by omega, ?_, c, ?_⟩
      · have hcast : ((n.toNat : ℕ) : ℝ) = k := by
          rw [hkn]; exact_mod_cast Int.toNat_of_nonneg hnpos.le
        rw [hcast, sq, hkk]; simp only [lam]; field_simp
      · intro x
        have hcast : ((n.toNat : ℕ) : ℝ) = k := by
          rw [hkn]; exact_mod_cast Int.toNat_of_nonneg hnpos.le
        rw [hcast]; exact hu x
    · exfalso
      push Not at hl
      have := no_nonpos u (-lam) (by linarith) h1 h2 (fun x => by rw [he' x]) h0 hπ x₀ hx₀
      exact hux₀ this
