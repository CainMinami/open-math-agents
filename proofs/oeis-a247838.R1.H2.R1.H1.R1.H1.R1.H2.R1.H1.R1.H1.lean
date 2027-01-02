import OMAReductions.R_oeis_a247838_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

private def step (p : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((2*p-1)*z.1 + 2*(p-1)*z.2, 2*p*z.1 + (2*p-1)*z.2)

private lemma lower (p x y : ℤ) (hp : 5 ≤ p) (hx : 1 < x) (hy : 0 < y)
    (h : p*x^2 = (p-1)*y^2+1) :
    ∃ u v : ℤ, 0 < u ∧ u < x ∧ 0 < v ∧
      p*u^2 = (p-1)*v^2+1 ∧ step p (u,v) = (x,y) := by
  have hxy : x < y := by
    by_contra! he
    nlinarith only [h,mul_nonneg (show 0 ≤ p-1 by omega) (show 0 ≤ x^2-y^2 by
      nlinarith),show 1 < x^2 by nlinarith]
  let u := (2*p-1)*x - 2*(p-1)*y
  let v := (2*p-1)*y - 2*p*x
  have hu : 0 < u := by
    have he : ((2*p-1)*x)^2 - (2*(p-1)*y)^2 = x^2+4*(p-1) := by
      linear_combination 4*(p-1)*h
    have h₁ : 0 < (2*p-1)*x := mul_pos (by omega) (by omega)
    have h₂ : 0 < 2*(p-1)*y := mul_pos (by nlinarith) hy
    unfold u
    by_contra! bad
    nlinarith only [he,hp,sq_nonneg x,mul_nonneg (show 0 ≤ 2*(p-1)*y-(2*p-1)*x by linarith)
      (add_pos h₂ h₁).le]
  have lt : u < x := by
    unfold u
    nlinarith only [mul_pos (show 0 < p-1 by omega) (sub_pos.mpr hxy)]
  have red : p*u^2 = (p-1)*v^2+1 := by
    unfold u v
    linear_combination h
  have hv : 0 < v := by
    by_contra! bad
    have hvu : -v < u := by unfold u v; linarith
    have hh : v^2 < u^2 := by nlinarith
    nlinarith only [red,mul_pos (show 0 < p-1 by omega) (sub_pos.mpr hh),
      show 1 ≤ u^2 by nlinarith]
  refine ⟨u,v,hu,lt,hv,red,?_⟩
  simp only [step,u,v,Prod.mk.injEq]
  constructor <;> ring

private lemma orbit (p : ℤ) (hp : 5 ≤ p) (N : ℕ) :
    ∀ x y : ℤ, 0 < x → x ≤ N → 0 < y → p*x^2 = (p-1)*y^2+1 →
      ∃ j : ℕ, (step p)^[j] (1,1) = (x,y) := by
  induction N with
  | zero => intros; omega
  | succ n ih =>
    intro x y hx hx' hy h
    by_cases he : x = 1
    · subst x
      have hy1 : y = 1 := by
        by_contra bad
        have hy2 : 2 ≤ y := by omega
        nlinarith only [h,mul_pos (show 0 < p-1 by omega) (show 0 < y^2-1 by nlinarith)]
      exact ⟨0,by rw [hy1]; rfl⟩
    obtain ⟨u,v,hu,lt,hv,hr,heq⟩ := lower p x y hp (by omega) hy h
    obtain ⟨j,hj⟩ := ih u v hu (by omega) hv hr
    exact ⟨j+1,by rw [Function.iterate_succ_apply',hj,heq]⟩

theorem OMA.solution : OMA.R_oeis_a247838_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p x y hp hx hy h
  obtain ⟨j,hj⟩ := orbit p hp x.toNat x y hx (by omega) hy h
  refine ⟨fun n => ((step p)^[n] (1,1)).1,rfl,?_,?_,j,congrArg Prod.fst hj⟩
  · change (2*p-1)*1 + 2*(p-1)*1 = 4*p-3
    ring
  · intro n
    dsimp only
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp only [step]
    ring
