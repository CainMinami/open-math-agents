import OMAStatements.S_mo_445293_c2

open OMA.S_mo_445293_c2

private theorem product_deriv {p : Period} {n : ℕ} (f : Family p n) (x u v : W n) :
    dJ (productJ f ∘ cover p) x u v =
      (0, fderiv ℝ (fun w : ℂ => f.A ↑w) x.1 u.1 v.2) := by
  have h := (f.smooth.differentiable (by simp) x.1).hasFDerivAt
  have hc := (h.comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) v.2 x)
  have hd := (hasFDerivAt_const (𝕜 := ℝ) (Complex.I * v.1) x).prodMk hc
  unfold dJ
  exact (congrArg (fun L : W n →L[ℝ] W n => L u) hd.fderiv).trans (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_445293_c2.main := by
  intro p n f
  constructor
  · intro h z a b
    have hm := congrArg Prod.snd (h.2 (z, 0) (a, 0) (0, b))
    simp only [nijenhuis, product_deriv] at hm
    simpa [productJ, cover, sub_eq_zero] using hm
  · intro h
    constructor
    · intro y u
      apply Prod.ext
      · simp [productJ, ← mul_assoc, Complex.I_mul_I]
      · exact f.square y.1 u.2
    · intro x u v
      simp only [nijenhuis, product_deriv]
      apply Prod.ext
      · simp [productJ]
      · simp only [Prod.snd_sub, Prod.snd_add, Function.comp_apply, productJ, cover,
          Prod.snd_zero]
        rw [h x.1 u.1 v.2, h x.1 v.1 u.2]
        abel
