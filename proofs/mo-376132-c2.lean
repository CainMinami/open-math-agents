import OMAStatements.S_mo_376132_c2

namespace CubicExample

noncomputable def t (x : ℝ) := 1 - x^2
noncomputable def u (x : ℝ) :=
  (64*t x + 16*t x^2 + 8*t x^3 + 5*t x^4) * 27 / 280

private theorem dt (x : ℝ) : HasDerivAt t (-2*x) x := by
  unfold t
  have h := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_sub (1 : ℝ)
  simpa only [pow_two, one_mul, mul_one, neg_mul, two_mul, Pi.mul_apply] using! h

private theorem du : deriv u = fun x =>
    (-128*x + 128*x^3 - 384/5*x^5 + 128/7*x^7) * (27/128) := by
  funext x
  unfold u
  have hd := ((((((dt x).const_mul 64).add (((dt x).pow 2).const_mul 16)).add
    (((dt x).pow 3).const_mul 8)).add (((dt x).pow 4).const_mul 5)).mul_const 27
    |>.div_const 280).deriv
  refine hd.trans ?_
  unfold t
  ring

private theorem eqn (x : ℝ) : -deriv (deriv u) x = (3*t x)^3 := by
  rw [du]
  have h := hasDerivAt_id' x
  have hd := ((((h.const_mul (-128)).add ((h.pow 3).const_mul 128)).sub
    ((h.pow 5).const_mul (384/5))).add ((h.pow 7).const_mul (128/7))
    |>.mul_const (27/128)).deriv
  refine (congrArg Neg.neg hd).trans ?_
  unfold t
  ring

private theorem pos (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < t x := by
  unfold t
  nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]

end CubicExample

open CubicExample

theorem OMA.solution : type_of% @OMA.S_mo_376132_c2.main := by
  let D := Set.Ioo (-(1/2) : ℝ) (1/2)
  refine ⟨u, fun x => if x ∈ D then 3*t x else u x - 3*t x,
    fun x => if x ∈ D then u x - 3*t x else 3*t x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold u t
    fun_prop
  · norm_num [u,t]
  · norm_num [u,t]
  · intro x hx
    have ht := pos x hx
    have hu : 0 < u x := by unfold u; positivity
    have hr : 0 ≤ u x - 3*t x := by
      unfold u
      linarith [sq_nonneg (t x), pow_pos ht 3, pow_pos ht 4]
    dsimp only
    split_ifs <;> exact ⟨hu, by first | exact hr | positivity,
      by first | exact hr | positivity, by ring⟩
  · intro x hx
    have ht := pos x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [if_pos (show x ∈ D from hx)]
    exact ⟨by positivity, eqn x⟩
  · intro x hx
    have ht := pos x hx.1
    have hn : x ∉ D := fun h => hx.2 (Set.Ioo_subset_Icc_self h)
    simp only [if_neg hn]
    exact ⟨by positivity, eqn x⟩
  · intro he
    have h : (3/4 : ℝ) ∈ D := by
      unfold D
      rw [he]
      norm_num [u,t]
    norm_num [D] at h
