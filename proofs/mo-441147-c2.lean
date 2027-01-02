import OMAStatements.S_mo_441147_c2

open OMA.S_mo_441147_c2
open scoped Matrix

private theorem work_iff {E V : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : E →ₗ[ℝ] V) (u : E) (w : V) : virtual B u w ↔ w = B u := by
  constructor
  · intro hw
    by_contra hn
    obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.mpr hn)
    let D : (E × V) →ₗ[ℝ] V := LinearMap.snd ℝ E V - B.comp (LinearMap.fst ℝ E V)
    apply hf
    exact hw (f.toLinearMap.comp D) (by intro v; simp [D])
  · rintro rfl R hR
    exact hR u

private theorem contrast : familyContrast := by
  refine ⟨fun s t => !![1 + s * t ^ 2, s * t; t, 1],
    fun s t => !![1, -(s * t); -t, 1 + s * t ^ 2],
    fun s t => ![s * t ^ 2 / 2, t], ![1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · intro i
    fin_cases i <;> simp <;> fun_prop
  · intro s t
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro s
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · ext i
      fin_cases i <;> simp
  · intro s t _ i
    have h := (hasDerivAt_id' t).pow 2
    have h1 := (h.const_mul s).const_add 1
    have h2 := (hasDerivAt_id' t).const_mul s
    have h3 := (h.const_mul s).div_const 2
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        h1.deriv, h2.deriv, h3.deriv] <;> ring
  · intro he
    have h := congrFun he 0
    norm_num [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      deriv_div_const, deriv_const_add] at h

theorem OMA.solution : type_of% @OMA.S_mo_441147_c2.main := by
  refine ⟨?_, contrast⟩
  intro E H G V _ _ _ I _ _ _ _ _ _ _ _ _ a g y dg h0 hm
  constructor
  · intro t ht
    exact (work_iff _ _ _).2 (hm t ht).2.deriv
  · intro dy
    constructor
    · intro h
      have he := fun t ht => (work_iff _ _ _).1 (h t ht)
      exact ⟨by simpa [h0] using he 0 le_rfl, he⟩
    · intro h t ht
      exact (work_iff _ _ _).2 (h.2 t ht)
