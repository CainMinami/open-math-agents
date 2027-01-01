import OMAStatements.S_mo_235975_c2
import Mathlib

namespace MO235975K
open OMA.S_mo_235975_c2

/-- Radii used by the section: the prescribed ones at `i, j, k`, larger distinct ones elsewhere. -/
noncomputable def rad {n : ℕ} (i j k : Fin n) (r : ℝ × ℝ × ℝ) (l : Fin n) : ℝ :=
  if l = i then r.1 else if l = j then r.2.1 else if l = k then r.2.2
  else r.1 + r.2.1 + r.2.2 + (l : ℕ) + 1

lemma rad_pos {n : ℕ} (i j k : Fin n) (r : Radii) (l : Fin n) : 0 < rad i j k r.1 l := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := r.2
  unfold rad; split_ifs <;> first | assumption | positivity

lemma rad_triple {n : ℕ} {i j k : Fin n} (r : Radii) (a b c : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ (rad i j k r.1 a = rad i j k r.1 b ∧ rad i j k r.1 b = rad i j k r.1 c) := by
  obtain ⟨⟨h1, h2, h3⟩, h⟩ := r.2
  have big : ∀ l : Fin n, (0:ℝ) ≤ (l : ℕ) := fun l => Nat.cast_nonneg _
  have inj : ∀ l l' : Fin n, ((l : ℕ) : ℝ) = (l' : ℕ) → l = l' := fun l l' e =>
    Fin.ext (by exact_mod_cast e)
  have ba := big a; have bb := big b; have bc := big c
  have iab := inj a b; have ibc := inj b c
  rintro ⟨e1, e2⟩
  unfold rad at e1 e2
  split_ifs at e1 e2 <;>
    first
    | (subst_vars; exact absurd rfl ‹_›)
    | (exfalso; linarith)
    | (exact hab (iab (by linarith)))
    | (exact hbc (ibc (by linarith)))
    | (subst_vars; exact h ⟨by linarith, by linarith⟩)

noncomputable def sec {n : ℕ} (i j k : Fin n) (r : Radii) : RestrictedConf n :=
  ⟨fun l => ((rad i j k r.1 l : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ (l : ℕ),
    by
    have hn : n ≠ 0 := by have := i.2; omega
    have hp := Complex.isPrimitiveRoot_exp n hn
    have hnorm : ∀ l : Fin n, ‖((rad i j k r.1 l : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ (l : ℕ)‖ = rad i j k r.1 l := by
      intro l
      rw [norm_mul, norm_pow, hp.norm'_eq_one hn, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (rad_pos i j k r l).le]
    refine ⟨fun l => ?_, fun a b hab => ?_, fun a b c hab hbc hac => ?_⟩
    · rw [← norm_pos_iff, hnorm]; exact rad_pos i j k r l
    · have h1 := congrArg norm hab
      simp only [hnorm] at h1
      simp only [h1] at hab
      have h2 : ((rad i j k r.1 b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (rad_pos i j k r b).ne'
      exact Fin.ext (hp.pow_inj a.2 b.2 (mul_left_cancel₀ h2 hab))
    · simp only [hnorm]; exact rad_triple r a b c hab hbc hac⟩

lemma sec_cont {n : ℕ} (i j k : Fin n) : Continuous (sec i j k) := by
  refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
  have hv : Continuous (fun r : Radii => r.1) := continuous_subtype_val
  refine Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_const
  unfold rad
  split_ifs <;> fun_prop

lemma sec_norm {n : ℕ} (i j k : Fin n) (r : Radii) (l : Fin n) :
    ‖(sec i j k r).1 l‖ = rad i j k r.1 l := by
  have hn : n ≠ 0 := by have := i.2; omega
  show ‖((rad i j k r.1 l : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ (l : ℕ)‖ = _
  rw [norm_mul, norm_pow, (Complex.isPrimitiveRoot_exp n hn).norm'_eq_one hn, one_pow, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (rad_pos i j k r l).le]

lemma moment_cont {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Continuous (momentMap hij hjk hik) := by
  have hv : Continuous (fun z : RestrictedConf n => z.1) := continuous_subtype_val
  have h : ∀ l, Continuous (fun z : RestrictedConf n => ‖z.1 l‖) := fun l =>
    ((continuous_apply l).comp hv).norm
  exact Continuous.subtype_mk ((h i).prodMk ((h j).prodMk (h k))) _

noncomputable def radiiHomeo : Radii ≃ₜ ℝ × {c : ℂ // c ≠ 0} where
  toFun r := (Real.log r.1.2.2,
    ⟨⟨Real.log r.1.1 - Real.log r.1.2.2, Real.log r.1.2.1 - Real.log r.1.2.2⟩, by
      obtain ⟨⟨h1, h2, h3⟩, h⟩ := r.2
      intro h0
      have a := congrArg Complex.re h0
      have b := congrArg Complex.im h0
      simp only [Complex.zero_re, Complex.zero_im] at a b
      have a' := Real.log_injOn_pos h1 h3 (by linarith)
      have b' := Real.log_injOn_pos h2 h3 (by linarith)
      exact h ⟨a'.trans b'.symm, b'⟩⟩)
  invFun p := ⟨(Real.exp (p.1 + p.2.1.re), Real.exp (p.1 + p.2.1.im), Real.exp p.1),
    ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩, by
      rintro ⟨a, b⟩
      have a' := Real.exp_injective a
      have b' := Real.exp_injective b
      apply p.2.2
      apply Complex.ext
      · simp; linarith
      · simp; linarith⟩
  left_inv r := by
    obtain ⟨⟨h1, h2, h3⟩, h⟩ := r.2
    apply Subtype.ext
    simp [Real.exp_log h1, Real.exp_log h2, Real.exp_log h3]
  right_inv p := by
    refine Prod.ext (by simp) (Subtype.ext (Complex.ext (by simp) (by simp)))
  continuous_toFun := by
    have hv : Continuous (fun r : Radii => r.1) := continuous_subtype_val
    have c1 : Continuous fun r : Radii => Real.log r.1.1 :=
      Continuous.log (by fun_prop) fun r => r.2.1.1.ne'
    have c2 : Continuous fun r : Radii => Real.log r.1.2.1 :=
      Continuous.log (by fun_prop) fun r => r.2.1.2.1.ne'
    have c3 : Continuous fun r : Radii => Real.log r.1.2.2 :=
      Continuous.log (by fun_prop) fun r => r.2.1.2.2.ne'
    refine c3.prodMk (Continuous.subtype_mk ?_ _)
    exact Complex.equivRealProdCLM.symm.continuous.comp ((c1.sub c3).prodMk (c2.sub c3))
  continuous_invFun := by
    exact Continuous.subtype_mk (by fun_prop) _

end MO235975K

open MO235975K OMA.S_mo_235975_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_235975_c2.main := by
  refine ⟨fun n i j k hij hjk hik => ?_, ⟨radiiHomeo⟩⟩
  have hs : ∀ r, momentMap hij hjk hik (sec i j k r) = r := by
    intro r
    apply Subtype.ext
    simp only [momentMap, sec_norm]
    simp [rad, hij.symm, hjk.symm, hik.symm]
  refine ⟨⟨_, moment_cont hij hjk hik⟩, fun _ => rfl, ⟨⟨_, sec_cont i j k⟩, hs⟩, ?_⟩
  intro Y _ g g'
  constructor
  · intro h
    have := h.comp (ContinuousMap.Homotopic.refl (⟨_, sec_cont i j k⟩ : C(Radii, RestrictedConf n)))
    have e : ∀ u : C(Radii, Y), (u.comp ⟨_, moment_cont hij hjk hik⟩).comp
        (⟨_, sec_cont i j k⟩ : C(Radii, RestrictedConf n)) = u := by
      intro u; ext r; exact congrArg u (hs r)
    rwa [e, e] at this
  · intro h
    exact h.comp (ContinuousMap.Homotopic.refl _)
