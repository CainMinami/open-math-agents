import OMAStatements.S_mo_450236_c2

open OMA.S_mo_450236_c2

namespace Tripod

private def d : Distances := fun i j =>
  if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2

private theorem metric : IsFourMetric d := by
  refine ⟨fun i => by simp [d], ?_, ?_, ?_⟩
  · intro i j h
    unfold d
    split_ifs <;> first | contradiction | norm_num
  · intro i j
    simp [d, eq_comm, or_comm]
  · intro i j k
    by_cases h : i = j
    · subst j
      simp [d]
    by_cases h' : j = k
    · subst k
      simp [d]
    simp only [d, if_neg h, if_neg h']
    split_ifs <;> norm_num

private theorem noFlat : ¬ flatModel d := by
  rintro ⟨x, y, h⟩
  have h01 := h 0 1
  have h02 := h 0 2
  have h03 := h 0 3
  have h12 := h 1 2
  have h13 := h 1 3
  have h23 := h 2 3
  norm_num [Fin.ext_iff, d] at h01 h02 h03 h12 h13 h23
  have bad : (x 1 + x 2 + x 3 - 3 * x 0)^2 + (y 1 + y 2 + y 3 - 3 * y 0)^2 = -3 := by
    linear_combination 3 * (h01 + h02 + h03) - h12 - h13 - h23
  nlinarith only [bad, sq_nonneg (x 1 + x 2 + x 3 - 3 * x 0), sq_nonneg (y 1 + y 2 + y 3 - 3 * y 0)]

private theorem noSphere {s : ℝ} (hs : 0 < s) : ¬ sphereModel d s := by
  rintro ⟨x, y, z, h⟩
  have bound := (h 1 2).1
  norm_num [Fin.ext_iff, d] at bound
  have hp := Real.sin_pos_of_pos_of_lt_pi hs (by linarith)
  have h00 := (h 0 0).2
  have h11 := (h 1 1).2
  have h22 := (h 2 2).2
  have h33 := (h 3 3).2
  have h01 := (h 0 1).2
  have h02 := (h 0 2).2
  have h03 := (h 0 3).2
  have h12 := (h 1 2).2
  have h13 := (h 1 3).2
  have h23 := (h 2 3).2
  norm_num [Fin.ext_iff, d, show s * 2 = 2 * s by ring, Real.cos_two_mul] at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  let X := (x 1 + x 2 + x 3 - 3 * Real.cos s * x 0)
  let Y := (y 1 + y 2 + y 3 - 3 * Real.cos s * y 0)
  let Z := (z 1 + z 2 + z 3 - 3 * Real.cos s * z 0)
  have bad : X^2 + Y^2 + Z^2 = 3 * ((Real.cos s)^2 - 1) := by
    dsimp [X, Y, Z]
    linear_combination h11 + h22 + h33 + 2 * h12 + 2 * h13 + 2 * h23 -
      6 * Real.cos s * (h01 + h02 + h03) + 9 * (Real.cos s)^2 * h00
  nlinarith only [bad, sq_nonneg X, sq_nonneg Y, sq_nonneg Z,
    Real.sin_sq_add_cos_sq s, pow_pos hp 2]

-- The orthogonal complement of a unit timelike vector is negative definite.
private theorem orthogonal (t x y T X Y : ℝ)
    (unit : t*t - x*x - y*y = 1) (orth : t*T - x*X - y*Y = 0) :
    T^2 - X^2 - Y^2 ≤ 0 := by
  by_contra! hp
  have ht : 0 < t^2 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have e : t^2 * (T^2 - X^2 - Y^2) + (x*Y - y*X)^2 + X^2 + Y^2 = 0 := by
    linear_combination (t*T + x*X + y*Y) * orth - (X^2 + Y^2) * unit
  nlinarith only [e, mul_pos ht hp, sq_nonneg (x*Y - y*X), sq_nonneg X, sq_nonneg Y]

private theorem noHyper {s : ℝ} (hs : 0 < s) : ¬ hyperbolicModel d s := by
  rintro ⟨t, x, y, _, h⟩
  have h00 := h 0 0
  have h11 := h 1 1
  have h22 := h 2 2
  have h33 := h 3 3
  have h01 := h 0 1
  have h02 := h 0 2
  have h03 := h 0 3
  have h12 := h 1 2
  have h13 := h 1 3
  have h23 := h 2 3
  norm_num [Fin.ext_iff, d, show s * 2 = 2 * s by ring, Real.cosh_two_mul] at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  let T := (t 1 + t 2 + t 3 - 3 * Real.cosh s * t 0)
  let X := (x 1 + x 2 + x 3 - 3 * Real.cosh s * x 0)
  let Y := (y 1 + y 2 + y 3 - 3 * Real.cosh s * y 0)
  have orth : t 0*T - x 0*X - y 0*Y = 0 := by
    dsimp [T, X, Y]
    linear_combination h01 + h02 + h03 - 3 * Real.cosh s * h00
  have bound := orthogonal _ _ _ _ _ _ h00 orth
  have e : T^2 - X^2 - Y^2 = 3 - 3 * (Real.cosh s)^2 + 6 * (Real.sinh s)^2 := by
    dsimp [T, X, Y]
    linear_combination h11 + h22 + h33 + 2 * h12 + 2 * h13 + 2 * h23 -
      6 * Real.cosh s * (h01 + h02 + h03) + 9 * (Real.cosh s)^2 * h00
  nlinarith only [e, bound, Real.cosh_sq_sub_sinh_sq s, Real.one_lt_cosh.mpr hs.ne']

theorem onlyTree {K : WithBot ℝ} (h : embeds d K) : K = ⊥ := by
  rcases h with ⟨hk, _⟩ | ⟨_, hf⟩ | ⟨s, hs, _, hp⟩ | ⟨s, hs, _, hn⟩
  · exact hk
  · exact (noFlat hf).elim
  · exact (noSphere hs hp).elim
  · exact (noHyper hs hn).elim

end Tripod

open Tripod in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450236_c2.main) := by
  rintro ⟨f, g, h⟩
  obtain ⟨hne, hf, hg⟩ := h d metric
  exact hne ((onlyTree hf).trans (onlyTree hg).symm)
