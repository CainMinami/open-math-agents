import OMAStatements.S_mo_152299_c2

open Filter Real OMA.S_mo_152299_c2
open scoped Topology

private theorem stepPsi (x : ℝ) (hx : ∀ k : ℕ, x ≠ - (k : ℝ)) :
    psi (x + 1) = psi x + x⁻¹ := by
  have h : x ≠ 0 := by simpa using hx 0
  have d := Real.differentiableAt_Gamma hx
  have e : (fun t : ℝ => (log ∘ Gamma) (t + 1)) =ᶠ[𝓝 x]
      (fun t => (log ∘ Gamma) t + log t) := by
    filter_upwards [eventually_ne_nhds h, d.continuousAt.eventually_ne (Real.Gamma_ne_zero hx)]
      with t ht hg
    simp only [Function.comp_apply, Real.Gamma_add_one ht, Real.log_mul ht hg, add_comm]
  have a : DifferentiableAt ℝ (log ∘ Gamma) x := d.log (Real.Gamma_ne_zero hx)
  have b : DifferentiableAt ℝ log x := Real.differentiableAt_log h
  have E := e.deriv_eq
  rw [deriv_comp_add_const] at E
  change deriv (log ∘ Gamma) (x + 1) = deriv ((log ∘ Gamma) + log) x at E
  rw [deriv_add a b, Real.deriv_log] at E
  exact E

private theorem shiftPsi {x : ℝ} (hx : ∀ k : ℕ, x ≠ - (k : ℝ)) (n : ℕ) :
    psi (x + n) = psi x + ∑ k ∈ Finset.range n, (x + k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h (k : ℕ) : x + n ≠ - (k : ℝ) := by
      intro he
      apply hx (n+k)
      push_cast
      linarith
    rw [Nat.cast_succ, ← add_assoc, stepPsi _ h, ih, Finset.sum_range_succ, add_assoc]

private theorem smallStep (x y : ℝ) (h : x ≤ y) :
    Tendsto (fun n : ℕ => psi (y+n) - psi (x+n)) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (y-x)
  have mono : MonotoneOn psi (Set.Ioi 0) := by
    apply Real.convexOn_log_Gamma.monotoneOn_deriv
    intro z hz
    change 0 < z at hz
    exact (Real.differentiableAt_Gamma (s := z) (by intro k; bound)).log
      (Real.Gamma_pos_of_pos hz).ne'
  have tx : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range m, (x + (n : ℝ) + k)⁻¹)
      atTop (𝓝 0) := by
    have L (k : ℕ) : Tendsto (fun n : ℕ => (x + (n : ℝ) + k)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ tx).inv_tendsto_atTop
    simpa using tendsto_finsetSum (Finset.range m) (fun k _ => L k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [tx.eventually (eventually_gt_atTop 0)] with n hn
    change 0 < x + (n : ℝ) at hn
    exact sub_nonneg.mpr (mono hn (show 0 < y + (n : ℝ) by linarith) (by linarith))
  · filter_upwards [tx.eventually (eventually_gt_atTop 0)] with n hn
    change 0 < x + (n : ℝ) at hn
    apply sub_le_iff_le_add.mpr
    rw [add_comm _ (psi (x + (n : ℝ))), ← shiftPsi (x := x + (n : ℝ)) (by intro k; bound)]
    exact mono (show 0 < y + (n : ℝ) by linarith)
      (show 0 < x + (n : ℝ) + m by positivity) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_152299_c2.main := by
  intro x r hx hy
  let y := x + (r : ℝ)
  have L : Tendsto (fun n : ℕ => psi (x+n) - psi (y+n)) atTop (𝓝 0) := by
    rcases le_total y x with h | h
    · exact smallStep y x h
    · simpa using (smallStep x y h).neg
  have T := L.add (tendsto_const_nhds (x := psi y))
  rw [zero_add] at T
  refine T.congr' (Eventually.of_forall fun n => ?_)
  dsimp [y]
  rw [shiftPsi hx, shiftPsi hy, Finset.sum_sub_distrib]
  ring
