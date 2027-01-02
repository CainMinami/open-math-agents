import OMAStatements.S_mo_246793_c2

open OMA.S_mo_246793_c2

private theorem obstruction {A : Type} [Ring A] [Nontrivial A] (c x b : A)
    (q : c * c + (c + c) = -1)
    (dq : x * c + c * x + (x + x + c) = 0)
    (op : c * (x + b) + b * c + (x + b + (x + b)) = 0) : False := by
  let N := c + 1
  have sq : N * N = 0 := by
    calc
      _ = c * c + (c + c) + 1 := by dsimp [N]; noncomm_ring
      _ = 0 := by rw [q, neg_add_cancel]
  have rel : x * N + N * x + N = 1 := by
    calc
      _ = x * c + c * x + (x + x + c) + 1 := by dsimp [N]; noncomm_ring
      _ = 1 := by rw [dq, zero_add]
  have eq : (N + 1) * x + N * b + b * N = 0 := by
    calc
      _ = c * (x + b) + b * c + (x + b + (x + b)) := by dsimp [N]; noncomm_ring
      _ = 0 := op
  -- Multiply the operator identity on both sides by the square-zero N.
  have sandwich : N * x * N = 0 := by
    calc
      _ = N * ((N + 1) * x + N * b + b * N) * N -
          (N * N) * (x + b) * N - N * b * (N * N) := by noncomm_ring
      _ = 0 := by rw [eq, sq]; simp
  have hn : N = 0 := by
    calc
      N = (x * N + N * x + N) * N := by rw [rel, one_mul]
      _ = x * (N * N) + N * x * N + N * N := by noncomm_ring
      _ = 0 := by rw [sandwich, sq]; simp
  simp [hn] at rel

private theorem testSection {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    (C B : ℝ → A) (hC : ContDiff ℝ ⊤ C) (hB : ContDiff ℝ ⊤ B)
    (q : ∀ t, C t * C t + (2 + Real.sin t) • C t = -1)
    (op : ∀ s : ℝ → A, ContDiff ℝ ⊤ s → Function.Periodic s (2 * Real.pi) →
      let d := fun t => C t * deriv s t + B t * s t
      C 0 * deriv d 0 + B 0 * d 0 + (2 + Real.sin 0) • deriv d 0 =
        -deriv (deriv s) 0) [Nontrivial A] : False := by
  have hc := (hC.differentiable (by simp) 0).hasDerivAt
  have hb := (hB.differentiable (by simp) 0).hasDerivAt
  have ha : HasDerivAt (fun t => 2 + Real.sin t) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_add (2 : ℝ)
  have hd := (hc.mul hc).add (ha.smul hc)
  have hfun : C * C + (fun t => 2 + Real.sin t) • C = fun _ => -1 := funext q
  rw [hfun] at hd
  have dq := hd.unique (hasDerivAt_const (0 : ℝ) (-1 : A))
  apply obstruction (C 0) (deriv C 0) (B 0)
  · simpa [two_smul] using q 0
  · simpa [two_smul] using dq
  let s : ℝ → A := fun t => Real.sin t • (1 : A)
  have ds : deriv s = fun t => Real.cos t • (1 : A) := by
    funext t
    exact ((Real.hasDerivAt_sin t).smul_const (1 : A)).deriv
  have hs : HasDerivAt s 1 0 := by
    simpa [s] using (Real.hasDerivAt_sin 0).smul_const (1 : A)
  have hds : HasDerivAt (deriv s) 0 0 := by
    rw [ds]
    simpa using (Real.hasDerivAt_cos 0).smul_const (1 : A)
  have hd' : HasDerivAt (fun t => C t * deriv s t + B t * s t)
      (deriv C 0 + B 0) 0 := by
    have aux := (hc.mul hds).add (hb.mul hs)
    simp only [hs.deriv, show s 0 = 0 by simp [s], mul_one, mul_zero, add_zero, zero_add] at aux
    exact aux
  have e := op s (by unfold s; fun_prop) (by intro t; unfold s; rw [Real.sin_periodic t])
  dsimp only at e
  rw [hd'.deriv, hds.deriv, hs.deriv] at e
  simpa only [s, Real.sin_zero, zero_smul, mul_zero, add_zero, mul_one, two_smul, neg_zero] using e

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246793_c2.main) := by
  intro h
  obtain ⟨n, C, B, hc, hb, _, _, q, op⟩ :=
    h (fun t => 2 + Real.sin t) (by fun_prop) (by intro t; simp only [Real.sin_periodic t])
  exact testSection C B hc hb q (fun s hs hp => op s hs hp 0)
