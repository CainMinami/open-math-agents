import OMAStatements.S_mo_427973_c2

open OMA.S_mo_427973_c2

private lemma coords (q l : ℝ) (z : ℂ) :
    Witness q l z ↔ z.re * z.re + z.im * z.im = q ∧
      2 * z.re = q + 1 - l := by
  simp only [Witness, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im]
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h, by nlinarith⟩

private lemma geom (q l : ℝ) (hq : 0 ≤ q) :
    Band q l ↔ ∃ z, Witness q l z := by
  have hs := Real.sq_sqrt hq
  have hn := Real.sqrt_nonneg q
  constructor
  · rintro ⟨a,b⟩
    let x := (q + 1 - l) / 2
    have hx : 0 ≤ q - x * x := by
      dsimp [x]
      nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
    refine ⟨⟨x, Real.sqrt (q - x * x)⟩, (coords _ _ _).2 ?_⟩
    change x * x + Real.sqrt (q - x * x) * Real.sqrt (q - x * x) = q ∧
      2 * x = q + 1 - l
    exact ⟨by nlinarith [Real.sq_sqrt hx], by dsimp [x]; ring⟩
  · rintro ⟨z,h⟩
    obtain ⟨a,b⟩ := (coords _ _ _).1 h
    have he : |z.re| ≤ Real.sqrt q := by
      apply le_of_sq_le_sq _ hn
      rw [sq_abs]
      nlinarith [sq_nonneg z.im]
    obtain ⟨u,v⟩ := abs_le.mp he
    constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_427973_c2.main := by
  refine ⟨geom, ?_, ?_, ?_⟩
  · intro q l z
    simp only [Witness, sub_sub_cancel, and_comm]
  · intro q l z
    constructor
    · intro h t
      obtain ⟨a,b⟩ := (coords _ _ _).1 h
      have hsum : (q : ℂ) + 1 - l = z + star z := by
        apply Complex.ext <;> simp <;> linarith
      have hprod : (q : ℂ) = z * star z := by
        apply Complex.ext <;> simp <;> nlinarith
      rw [hsum, hprod]
      ring
    · intro h
      have a := congrArg Complex.re (h 0)
      have b := congrArg Complex.re (h 1)
      simp at a b
      apply (coords _ _ _).2
      constructor <;> nlinarith
  · intro V inst G dec q _ reg
    constructor
    · intro h l hl hn
      obtain ⟨z,hz⟩ := (geom q l (by positivity)).1 (h l hl hn)
      obtain ⟨f,hf,e⟩ := hl
      refine ⟨z,hz,f,hf,?_⟩
      intro v
      have hv := e v
      rw [reg v, Nat.cast_add, Nat.cast_one] at hv
      rw [((coords _ _ _).1 hz).2]
      linarith
    · intro h l hl hn
      obtain ⟨z,hz,_⟩ := h l hl hn
      exact (geom q l (by positivity)).2 ⟨z,hz⟩
