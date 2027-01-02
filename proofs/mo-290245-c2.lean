import OMAStatements.S_mo_290245_c2
import Mathlib

open Set

namespace AbelODE
open OMA.S_mo_290245_c2

lemma M_pos {B C D F t : ℝ} (h1 : 0 < t) (h2 : 0 < B * t + C) : 0 < M B C D F t :=
  mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

lemma M_deriv {B C D F t : ℝ} (hB : B ≠ 0) (hC : C ≠ 0) (h1 : 0 < t) (h2 : 0 < B * t + C) :
    HasDerivAt (M B C D F) (M B C D F t * ((D * t + F) / (t * (B * t + C)))) t := by
  have e1 : HasDerivAt (fun t : ℝ => t ^ (F / C)) (F / C * t ^ (F / C - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl h1.ne')
  have e2 : HasDerivAt (fun t : ℝ => B * t + C) B t := by
    simpa using ((hasDerivAt_id t).const_mul B).add_const C
  have e3 := e2.rpow_const (p := D / B - F / C) (Or.inl h2.ne')
  refine (e1.mul e3).congr_deriv ?_
  rw [Real.rpow_sub_one h1.ne', Real.rpow_sub_one h2.ne', M]
  have a := h1.ne'
  have b := h2.ne'
  have e : (D * t + F) / (t * (B * t + C)) = F / C / t + (D / B - F / C) * B / (B * t + C) := by
    rw [div_add_div _ _ a b]
    congr 1
    field_simp
    ring
  rw [e]
  ring

lemma alg2 {B C D F E G x Y d m : ℝ} (h1 : Y ≠ 0) (h2 : B * Y + C ≠ 0) (h3 : m ≠ 0) :
    (1 * m - x * (m * ((D * Y + F) / (Y * (B * Y + C))) * d)) / m ^ 2 -
      (E * Y + G) / (Y * (B * Y + C) * m) * d =
    (B * Y ^ 2 + C * Y - d * (D * x * Y + E * Y + F * x + G)) / (Y * (B * Y + C) * m) := by
  have e : B * Y ^ 2 + C * Y = Y * (B * Y + C) := by ring
  rw [e]
  generalize B * Y + C = u at *
  field_simp
  ring

/-- The integral has the expected derivative: the positivity region is convex. -/
lemma int_deriv {B C D E F G s t : ℝ} (hs : 0 < s ∧ 0 < B * s + C) (ht : 0 < t ∧ 0 < B * t + C)
    (hB : B ≠ 0) (hC : C ≠ 0) :
    HasDerivAt (fun u => ∫ t in s..u, (E * t + G) / (t * (B * t + C) * M B C D F t))
      ((E * t + G) / (t * (B * t + C) * M B C D F t)) t := by
  have hopen : IsOpen {t : ℝ | 0 < t ∧ 0 < B * t + C} :=
    
    (isOpen_lt (f := fun _ : ℝ => (0:ℝ)) (g := fun t : ℝ => t) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun _ : ℝ => (0:ℝ)) (g := fun t : ℝ => B * t + C) (by fun_prop) (by fun_prop))
  have hcont : ContinuousOn (fun t => (E * t + G) / (t * (B * t + C) * M B C D F t))
      {t : ℝ | 0 < t ∧ 0 < B * t + C} := by
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div (by fun_prop) ?_ ?_
    · exact ContinuousAt.mul (by fun_prop) (M_deriv hB hC hu.1 hu.2).continuousAt
    · exact (mul_pos (mul_pos hu.1 hu.2) (M_pos hu.1 hu.2)).ne'
  have hconv : Convex ℝ {t : ℝ | 0 < t ∧ 0 < B * t + C} := by
    intro u hu v hv a b ha hb hab
    have hh : ∀ p q : ℝ, 0 < p → 0 < q → 0 < a * p + b * q := by
      intro p q hp hq
      rcases ha.eq_or_lt with h | h
      · subst h; have : b = 1 := by linarith
        subst this; linarith
      · have := mul_pos h hp; have := mul_nonneg hb hq.le; linarith
    refine ⟨by simpa using hh _ _ hu.1 hv.1, ?_⟩
    have := hh _ _ hu.2 hv.2
    have e : B * (a • u + b • v) + C = a * (B * u + C) + b * (B * v + C) := by
      simp only [smul_eq_mul]
      linear_combination -C * hab
    rw [e]; exact this
  have hsub : uIcc s t ⊆ {t : ℝ | 0 < t ∧ 0 < B * t + C} := by
    rw [← segment_eq_uIcc]; exact hconv.segment_subset hs ht
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · exact (hcont.mono hsub).intervalIntegrable
  · exact hcont.stronglyMeasurableAtFilter hopen t ht
  · exact (hcont t ht).continuousAt (hopen.mem_nhds ht)

lemma part1 (B C D E F G a b x₀ : ℝ) (y : ℝ → ℝ) (hB : B ≠ 0) (hC : C ≠ 0) (hx₀ : x₀ ∈ Ioo a b)
    (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x ∧ 0 < y x ∧ 0 < B * y x + C) :
    (∀ x ∈ Ioo a b, SolvesAt 0 B C D E F G y x) ↔
        ∀ x ∈ Ioo a b, x = M B C D F (y x) *
          (x₀ / M B C D F (y x₀) +
            ∫ t in (y x₀)..(y x), (E * t + G) / (t * (B * t + C) * M B C D F t)) := by
  let H : ℝ → ℝ := fun x => x / M B C D F (y x) -
    ∫ t in (y x₀)..(y x), (E * t + G) / (t * (B * t + C) * M B C D F t)
  have hH : ∀ x ∈ Ioo a b, HasDerivAt H
      ((B * y x ^ 2 + C * y x - deriv y x * (D * x * y x + E * y x + F * x + G)) /
        (y x * (B * y x + C) * M B C D F (y x))) x := by
    intro x hx
    obtain ⟨d, p, q⟩ := hy x hx
    have hM := M_pos (D := D) (F := F) p q
    have e1 := (hasDerivAt_id x).div ((M_deriv (D := D) (F := F) hB hC p q).comp x d.hasDerivAt) hM.ne'
    have e2 := (int_deriv (D := D) (F := F) (E := E) (G := G) (hy x₀ hx₀).2 ⟨p, q⟩ hB hC).comp x d.hasDerivAt
    refine (e1.sub e2).congr_deriv ?_
    exact alg2 p.ne' q.ne' hM.ne'
  have key : (∀ x ∈ Ioo a b, x = M B C D F (y x) *
          (x₀ / M B C D F (y x₀) +
            ∫ t in (y x₀)..(y x), (E * t + G) / (t * (B * t + C) * M B C D F t))) ↔
      ∀ x ∈ Ioo a b, H x = H x₀ := by
    refine forall₂_congr fun x hx => ?_
    have hM := (M_pos (D := D) (F := F) (hy x hx).2.1 (hy x hx).2.2).ne'
    simp only [H, intervalIntegral.integral_same, sub_zero]
    rw [sub_eq_iff_eq_add, div_eq_iff hM, mul_comm]
  have zero : ∀ x ∈ Ioo a b, (SolvesAt 0 B C D E F G y x ↔
      (B * y x ^ 2 + C * y x - deriv y x * (D * x * y x + E * y x + F * x + G)) /
        (y x * (B * y x + C) * M B C D F (y x)) = 0) := by
    intro x hx
    obtain ⟨-, p, q⟩ := hy x hx
    have hM := M_pos (D := D) (F := F) p q
    rw [div_eq_zero_iff, or_iff_left (mul_pos (mul_pos p q) hM).ne', SolvesAt, sub_eq_zero]
    constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · intro h x hx
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (hH z hz).differentiableAt.differentiableWithinAt) (fun z hz => ?_) hx hx₀
    rw [(hH z hz).deriv]
    exact (zero z hz).1 (h z hz)
  · intro h x hx
    rw [zero x hx, ← (hH x hx).deriv]
    have : H =ᶠ[nhds x] fun _ => H x₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using h z hz
    rw [this.deriv_eq]; simp

lemma part2 (A B C D E F G k m : ℝ) :
      (∀ x : ℝ, SolvesAt A B C D E F G (fun x => k * x + m) x) ↔
        k * (k * D) = k * (A + B * k) ∧
        k * (D * m + E * k + F) = m * (A + B * k) + k * (B * m + C) ∧
        k * (E * m + G) = m * (B * m + C) := by
  have hd : ∀ x, deriv (fun x : ℝ => k * x + m) x = k := by
    intro x
    have : HasDerivAt (fun x : ℝ => k * x + m) k x := by
      simpa using ((hasDerivAt_id x).const_mul k).add_const m
    exact this.deriv
  simp only [SolvesAt, hd]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h (-1)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩ x
    linear_combination x ^ 2 * h1 + x * h2 + h3

end AbelODE

theorem OMA.solution : type_of% @OMA.S_mo_290245_c2.main :=
  ⟨AbelODE.part1, AbelODE.part2⟩
