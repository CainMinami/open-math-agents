import OMAStatements.S_mo_232888_c2

open OMA.S_mo_232888_c2 Complex
noncomputable section

private def A (h x : ℝ) : ℝ := 2 * (h^2 + 2 - 2*x)

private def B (h k x y U S : ℝ) : ℂ :=
  ↑(A h x + k*h*h*S) + ↑(k*h*(1+U)*y) * I

private def C (h k x y U S : ℝ) : ℂ :=
  ↑(A h x - k*h*h*S) - ↑(k*h*(1+U)*y) * I

private theorem symbol (h k x y U S : ℝ) (g : ℂ) :
    L h k U S (mode x y 1) (mode x y g) = 0 ↔
      B h k x y U S * g = C h k x y U S := by
  suffices L h k U S (mode x y 1) (mode x y g) =
      B h k x y U S * g - C h k x y U S by rw [this, sub_eq_zero]
  simp [L, mass, mid, mode, B, C, A]
  ring

private theorem solveMode (h k x y U S : ℝ) (hb : B h k x y U S ≠ 0) :
    ∃! g : ℂ, L h k U S (mode x y 1) (mode x y g) = 0 := by
  simp only [symbol]
  exact ⟨C h k x y U S / B h k x y U S, mul_div_cancel₀ _ hb,
    fun g hg => (eq_div_iff hb).2 ((mul_comm _ _).trans hg)⟩

private theorem energy (h k x y U S : ℝ) (g : ℂ)
    (hg : L h k U S (mode x y 1) (mode x y g) = 0) :
    normSq (B h k x y U S) * (1 - ‖g‖^2) = 4 * A h x * k*h*h*S := by
  rw [mul_sub, mul_one, Complex.sq_norm, ← normSq_mul, (symbol _ _ _ _ _ _ _).mp hg]
  simp [normSq_apply, B, C]
  ring

private theorem expansion (h k : ℝ) (hh : 0 < h) (p q v w : Grid) (t : ℂ) :
    R h k (p + t • v) (q + t • w) =
        R h k p q + t * L h k (mid p q 1) (dx h (mid p q)) v w +
        t^2 * k * h * mid v w 1 * (mid v w 2 - mid v w 0) := by
  have hn : (2:ℂ) * h ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hh.ne')
  have hd : 2 * (h:ℂ) * dx h (mid p q) = mid p q 2 - mid p q 0 :=
    mul_div_cancel₀ _ hn
  unfold R L
  rw [hd]
  simp only [mid, mass, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem branches (h k : ℝ) (hh : 0 < h) (hk : 0 < k) :
    let p : Grid := fun _ => -1
    step h k p p ∧ ∃ q : Grid, q ≠ p ∧ step h k p q ∧ ∀ i, (q i).im = 0 := by
  let a := 4 * (h^2 + 3) / (k*h)
  have ha : 0 < a := by unfold a; positivity
  have he : (k:ℂ)*h*a = 4*((h:ℂ)^2+3) := by
    exact_mod_cast (show k*h*a = 4*(h^2+3) from mul_div_cancel₀ _ (by positivity : k*h ≠ 0))
  dsimp only
  refine ⟨?_, ![-1, -1 + 2*(a:ℂ), -1 - 2*(a:ℂ)], ?_, ?_, ?_⟩
  · intro j
    simp [R, mid, mass]
  · intro e
    have e1 := congrFun e 1
    simp at e1
    exact ha.ne' e1
  · intro j
    have val2 : (![-1, -1 + 2*(a:ℂ), -1 - 2*(a:ℂ)] : Grid) 2 = -1 - 2*(a:ℂ) := rfl
    fin_cases j <;> norm_num [R, mid, mass, Fin.add_def, val2]
    all_goals first | ring1 | linear_combination -(a:ℂ) * he | linear_combination (a:ℂ) * he
  · intro i
    fin_cases i <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_232888_c2.main := by
  intro h k hh hk
  refine ⟨expansion h k hh, ?_, ?_, branches h k hh hk⟩
  · intro x y hxy
    have hx : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x-1)]
    have ha : 0 < A h x := by unfold A; nlinarith [sq_pos_of_pos hh]
    have hb (U : ℝ) : B h k x y U 0 ≠ 0 := by
      intro e
      have er := congrArg Complex.re e
      simp [B] at er
      exact ha.ne' er
    refine ⟨fun U => solveMode h k x y U 0 (hb U), ?_, ?_, ?_⟩
    · intro U g hg
      have e := energy h k x y U 0 g hg
      rw [mul_zero] at e
      have en := (mul_eq_zero.mp e).resolve_left (normSq_pos.mpr (hb U)).ne'
      nlinarith [norm_nonneg g]
    · intro S hs
      apply solveMode
      intro e
      have er := congrArg Complex.re e
      simp [B] at er
      exact (show 0 < A h x + k*h*h*S by positivity).ne' er
    · intro S g hg
      have e := energy h k x y 0 S g hg
      have hp : 0 < 4 * A h x * k*h*h := by positivity
      constructor
      · intro hle
        have hn : 0 ≤ 1 - ‖g‖^2 := by nlinarith [norm_nonneg g]
        exact nonneg_of_mul_nonneg_right (e ▸ mul_nonneg (normSq_nonneg _) hn) hp
      · intro hs
        rcases hs.eq_or_lt with h0 | hs'
        · subst S
          rw [mul_zero] at e
          have en := (mul_eq_zero.mp e).resolve_left (normSq_pos.mpr (hb 0)).ne'
          nlinarith [norm_nonneg g]
        · have hn := pos_of_mul_pos_right (e.symm ▸ mul_pos hp hs' :
              0 < normSq (B h k x y 0 S) * (1 - ‖g‖^2)) (normSq_nonneg _)
          nlinarith
  · intro S hs
    have hb : B h k 0 1 0 S ≠ 0 := by
      intro e
      have ei := congrArg Complex.im e
      simp [B, hh.ne', hk.ne'] at ei
    obtain ⟨g, hg, _⟩ := solveMode h k 0 1 0 S hb
    refine ⟨g, by simpa using hg, ?_⟩
    have e := energy h k 0 1 0 S g hg
    have ha : 0 < A h 0 := by unfold A; norm_num; positivity
    by_contra! hn
    have hl : 0 ≤ 1 - ‖g‖^2 := by nlinarith [norm_nonneg g]
    have hp : 0 < 4 * A h 0 * k*h*h := by positivity
    exact (mul_neg_of_pos_of_neg hp hs).not_ge (e ▸ mul_nonneg (normSq_nonneg _) hl)

end
