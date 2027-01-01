import OMAStatements.S_oeis_a278992_c2

open OMA.S_oeis_a278992_c2 Filter
open scoped ContDiff Topology
noncomputable section
namespace Chord

private def s (x : ℝ) := Real.sqrt (1-2*x)
private def u (x : ℝ) := Real.exp (-1-x+s x)
private def v (x : ℝ) := u x / s x
private def w (x : ℝ) := Real.exp (-x)
private def e (x : ℝ) := (2-x)*w x
private abbrev J (f : ℝ → ℝ) (n : ℕ) := iteratedDeriv n f

private lemma dj {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    HasDerivAt (J f n) (J f (n+1) x) x := by
  have h' : ContDiffAt ℝ ∞ (J f n) x := by
    induction n with
    | zero => simpa [J] using h
    | succ n ih =>
      unfold J
      rw [iteratedDeriv_succ]
      exact ih.derivWithin (by simp)
  unfold J
  rw [iteratedDeriv_succ]
  exact (h'.differentiableAt (by simp)).hasDerivAt

private lemma eqd {f g : ℝ → ℝ} {x a b : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) (h : ∀ᶠ y in 𝓝 x, f y = g y) : a = b :=
  (hf.congr_of_eventuallyEq (show g =ᶠ[𝓝 x] f from
    (show f =ᶠ[𝓝 x] g from h).symm)).unique hg

set_option maxHeartbeats 1200000 in
private lemma jets (n : ℕ) (x : ℝ) (hx : 0 < 1-2*x) :
    J egf n x = J u n x + J v n x - J e n x ∧
    J u (n+1) x = -J u n x - J v n x ∧
    J w (n+1) x = -J w n x ∧
    J e (n+1) x = -J w n x - J e n x ∧
    (1-2*x)*(J v (n+1) x + J v n x) =
      J v n x - J u n x + 2*n*(J v n x + J v (n-1) x) := by
  induction n generalizing x with
  | zero =>
    have hs : 0 < s x := Real.sqrt_pos.2 hx
    have sq : s x ^ 2 = 1-2*x := Real.sq_sqrt hx.le
    have dx := hasDerivAt_id' x
    have ds : HasDerivAt s (-1 / s x) x := by
      convert ((dx.const_mul 2).const_sub 1).sqrt hx.ne' using 1 <;> try rfl
      change -1 / s x = -(2 * 1) / (2 * s x)
      field_simp
    have du : HasDerivAt u (-u x - v x) x := by
      convert ((dx.const_sub (-1)).add ds).exp using 1 <;> try rfl
      change -u x - v x = u x * _
      unfold v
      field_simp
      ring
    have dv := du.div ds hs.ne'
    have dw : HasDerivAt w (-w x) x := by
      convert dx.neg.exp using 1 <;> try rfl
      change -w x = w x * -1
      ring
    have de := (dx.const_sub 2).mul dw
    simp only [J, iteratedDeriv_succ, iteratedDeriv_zero, Nat.cast_zero, mul_zero, zero_mul,
      add_zero]
    refine ⟨rfl, du.deriv, dw.deriv, ?_, ?_⟩
    · change deriv ((fun y : ℝ => 2-y) * w) x = _
      unfold e
      rw [de.deriv]
      ring
    · change (1-2*x)*(deriv (u / s) x + v x) = _
      rw [dv.deriv, ← sq]
      unfold v
      field_simp
      ring
  | succ n ih =>
    have hs : s x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    have cs : ContDiffAt ℝ ∞ s x := by
      unfold s
      exact (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sqrt hx.ne'
    have cu : ContDiffAt ℝ ∞ u x := (contDiffAt_const.sub contDiffAt_id |>.add cs).exp
    have cv : ContDiffAt ℝ ∞ v x := cu.div cs hs
    have cw : ContDiffAt ℝ ∞ w x := contDiffAt_id.neg.exp
    have ce : ContDiffAt ℝ ∞ e x := (contDiffAt_const.sub contDiffAt_id).mul cw
    have cf : ContDiffAt ℝ ∞ egf x := (cu.add cv).sub ce
    have H := (show ∀ᶠ y in 𝓝 x, 0 < 1-2*y from
      (show Continuous (fun y : ℝ => 1-2*y) by fun_prop).continuousAt.eventually
        (lt_mem_nhds hx)).mono (fun y hy => ih y hy)
    refine ⟨eqd (dj cf n) (((dj cu n).add (dj cv n)).sub (dj ce n))
      (H.mono fun _ h => h.1), eqd (dj cu (n+1)) ((dj cu n).neg.sub (dj cv n))
      (H.mono fun _ h => h.2.1), eqd (dj cw (n+1)) (dj cw n).neg
      (H.mono fun _ h => h.2.2.1), eqd (dj ce (n+1)) ((dj cw n).neg.sub (dj ce n))
      (H.mono fun _ h => h.2.2.2.1), ?_⟩
    have d := eqd ((((hasDerivAt_id' x).const_mul 2).const_sub 1).mul
      ((dj cv (n+1)).add (dj cv n))) (((dj cv n).sub (dj cu n)).add
        (((dj cv n).add (dj cv (n-1))).const_mul (2*(n : ℝ))))
      (H.mono fun _ h => h.2.2.2.2)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    simp only [Pi.add_apply] at d
    cases n with
    | zero => simp only [Nat.cast_zero] at d ⊢; linear_combination d
    | succ k => rw [Nat.add_sub_cancel] at d; linear_combination d

end Chord

open Chord

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a278992_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
  have H (m : ℕ) := jets m 0 (by norm_num)
  have V (m : ℕ) : J v (m+1+1) 0 =
      -J u (m+1) 0 + 2*((m : ℝ)+1)*(J v (m+1) 0 + J v m 0) := by
    have d := (H (m+1)).2.2.2.2
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_zero, sub_zero, one_mul] at d
    linear_combination d
  rw [show k+4-1 = k+3 by omega, show k+4-2 = k+2 by omega,
      show k+4-3 = k+1 by omega, show k+4-4 = k by omega]
  have A (m : ℕ) : a m = J u m 0 + J v m 0 - J e m 0 := (H m).1
  simp only [A]
  rw [(H (k+3)).2.1, (H (k+3)).2.2.2.1, V (k+2)]
  rw [(H (k+2)).2.1, (H (k+2)).2.2.2.1, (H (k+2)).2.2.1, V (k+1)]
  rw [(H (k+1)).2.1, (H (k+1)).2.2.2.1, (H (k+1)).2.2.1, V k]
  rw [(H k).2.1, (H k).2.2.2.1, (H k).2.2.1]
  have E (j : ℕ) : J e j 0 = ((j : ℝ)+2)*J w j 0 := by
    induction j with
    | zero => simp [J, e]
    | succ j ih =>
      rw [(H j).2.2.2.1, (H j).2.2.1, ih, Nat.cast_succ]
      ring
  rw [E k]
  push_cast
  ring
