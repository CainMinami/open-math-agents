import OMAStatements.S_mo_466305_c2
import Mathlib

namespace P466305
open Polynomial OMA.S_mo_466305_c2

/-- Membership in V 2 is the three coefficient equations. -/
private lemma mem_iff (P : Pt 2) : P ∈ V 2 ↔ P.x₁ + P.x₂ = 1 ∧
    P.x₁ * (P.y 0 + P.y 1) + P.x₂ * (P.z 0 + P.z 1) = P.w 0 + P.w 1 ∧
    P.x₁ * (P.y 0 * P.y 1) + P.x₂ * (P.z 0 * P.z 1) = P.w 0 * P.w 1 := by
  simp only [V, Set.mem_setOf_eq, Fin.prod_univ_two]
  constructor
  · intro h
    have e : ∀ t : ℂ, P.x₁ * ((t - P.y 0) * (t - P.y 1)) + P.x₂ * ((t - P.z 0) * (t - P.z 1))
        = (t - P.w 0) * (t - P.w 1) := by
      intro t
      simpa using congrArg (eval t) h
    have h0 := e 0
    have h1 := e 1
    have h2 := e (-1)
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (h1 + h2) / 2 - h0
    · linear_combination (h2 - h1) / 2
    · linear_combination h0
  · rintro ⟨h1, h2, h3⟩
    have h1' := congrArg (C : ℂ → ℂ[X]) h1
    have h2' := congrArg (C : ℂ → ℂ[X]) h2
    have h3' := congrArg (C : ℂ → ℂ[X]) h3
    simp only [map_add, map_mul, map_one] at h1' h2' h3'
    linear_combination X ^ 2 * h1' - X * h2' + h3'

private lemma two_ext {f : Fin 2 → ℂ} {a b : ℂ} (h0 : f 0 = a) (h1 : f 1 = b) : f = ![a, b] := by
  funext i; fin_cases i <;> simp [h0, h1]

/-- Two split monic quadratics with equal coefficients have the same roots. -/
private lemma roots_eq {f g : Fin 2 → ℂ} (s : f 0 + f 1 = g 0 + g 1) (p : f 0 * f 1 = g 0 * g 1) :
    f = g ∨ f = ![g 1, g 0] := by
  have h : (f 0 - g 0) * (f 0 - g 1) = 0 := by linear_combination f 0 * s - p
  rcases mul_eq_zero.1 h with h | h
  · left
    have h0 : f 0 = g 0 := by linear_combination h
    have h1 : f 1 = g 1 := by linear_combination s - h
    funext i; fin_cases i
    · exact h0
    · exact h1
  · right
    exact two_ext (by linear_combination h) (by linear_combination s - h)

private lemma forward (q) (hq : q ∈ Dom) : par q ∈ V 2 ∩ U ∧ coord (par q) = q := by
  obtain ⟨a, y, z, u, v⟩ := q
  obtain ⟨h0, h1, h2⟩ := hq
  simp only at h0 h1 h2
  have h1' : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h3 : y - z ≠ 0 := sub_ne_zero.2 h2
  have h4 : z - y ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  refine ⟨⟨(mem_iff _).2 ?_, h0, h1', h2⟩, by simp [coord, par]⟩
  simp only [par, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e : ∀ s : ℂ, a * (s / (a * (z - y))) = s / (z - y) := by intro s; field_simp
  have e' : ∀ s : ℂ, (1 - a) * (s / ((1 - a) * (y - z))) = -(s / (z - y)) := by
    intro s; rw [← neg_sub z y]; field_simp
  have k : ∀ s t : ℂ, s = t * (z - y) → s / (z - y) = t := fun s t h => by
    rw [h]; field_simp
  refine ⟨by ring, ?_, ?_⟩
  · have E := k ((z - u) * (z - v) - (y - u) * (y - v)) (z + y - u - v) (by ring)
    rw [sub_div] at E
    linear_combination -(e ((z - u) * (z - v))) - e' ((y - u) * (y - v)) - E
  · have E := k (y * ((z - u) * (z - v)) - z * ((y - u) * (y - v))) (y * z - u * v) (by ring)
    rw [sub_div, mul_div_assoc, mul_div_assoc] at E
    linear_combination -y * (e ((z - u) * (z - v))) - z * e' ((y - u) * (y - v)) - E

private lemma backward (P : Pt 2) (hP : P ∈ V 2 ∩ U) : coord P ∈ Dom ∧ par (coord P) = P := by
  obtain ⟨hV, h1, h2, h3⟩ := hP
  obtain ⟨e1, e2, e3⟩ := (mem_iff P).1 hV
  obtain ⟨x₁, x₂, y, z, w⟩ := P
  simp only at h1 h2 h3 e1 e2 e3
  have hx : x₂ = 1 - x₁ := by linear_combination e1
  subst hx
  have h4 : y 0 - z 0 ≠ 0 := sub_ne_zero.2 h3
  have h5 : z 0 - y 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  refine ⟨⟨h1, fun h => h2 (by simp only [coord] at h; rw [h]; ring), h3⟩, ?_⟩
  have hy : ![y 0, z 0 - (z 0 - w 0) * (z 0 - w 1) / (x₁ * (z 0 - y 0))] = y := by
    refine (two_ext rfl ?_).symm
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff (mul_ne_zero h1 h5)]
    linear_combination z 0 * e2 - e3
  have hz : ![z 0, y 0 - (y 0 - w 0) * (y 0 - w 1) / ((1 - x₁) * (y 0 - z 0))] = z := by
    refine (two_ext rfl ?_).symm
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff (mul_ne_zero h2 h4)]
    linear_combination y 0 * e2 - e3
  have hw : ![w 0, w 1] = w := (two_ext rfl rfl).symm
  simp only [par, coord, hy, hz, hw]

private lemma rest (P : Pt 2) (hV : P ∈ V 2) (hU : P ∉ U) :
    (P.y 0 = P.z 0 ∧ (P.y 0 = P.w 0 ∨ P.y 0 = P.w 1)) ∨
    (P.x₁ = 0 ∧ P.x₂ = 1 ∧ (P.z = P.w ∨ P.z = ![P.w 1, P.w 0])) ∨
    (P.x₂ = 0 ∧ P.x₁ = 1 ∧ (P.y = P.w ∨ P.y = ![P.w 1, P.w 0])) := by
  obtain ⟨e1, e2, e3⟩ := (mem_iff P).1 hV
  by_cases h1 : P.x₁ = 0
  · right; left
    rw [h1] at e1 e2 e3
    have h2 : P.x₂ = 1 := by linear_combination e1
    rw [h2] at e2 e3
    exact ⟨h1, h2, roots_eq (by linear_combination e2) (by linear_combination e3)⟩
  by_cases h2 : P.x₂ = 0
  · right; right
    rw [h2] at e1 e2 e3
    have h3 : P.x₁ = 1 := by linear_combination e1
    rw [h3] at e2 e3
    exact ⟨h2, h3, roots_eq (by linear_combination e2) (by linear_combination e3)⟩
  left
  have h3 : P.y 0 = P.z 0 := by
    by_contra h; exact hU ⟨h1, h2, h⟩
  refine ⟨h3, ?_⟩
  have h : (P.y 0 - P.w 0) * (P.y 0 - P.w 1) = 0 := by
    rw [← h3] at e2 e3
    linear_combination P.y 0 * e2 - e3 - P.y 0 ^ 2 * e1
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

end P466305

theorem OMA.solution : type_of% @OMA.S_mo_466305_c2.main :=
  ⟨P466305.forward, P466305.backward, P466305.rest⟩
