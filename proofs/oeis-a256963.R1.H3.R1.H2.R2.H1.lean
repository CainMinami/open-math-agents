import OMAReductions.R_oeis_a256963_R1_H3_R1_H2_R2

open Filter Finset
open scoped Topology

private theorem shift_mean (v : ℕ → ℝ)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ range n, v i) / (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, v (i+1)) / (n:ℝ)) atTop (𝓝 0) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr h
  have h2 : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => v 0 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have z := (h1.mul (h2.add_const 1)).sub h3
  rw [zero_mul,sub_zero] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [sum_range_succ']
  push_cast
  have nz : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem OMA.solution : OMA.R_oeis_a256963_R1_H3_R1_H2_R2.H1 := by
  classical
  intro s sign reverse d
  induction d with
  | zero =>
    intro u hu
    exact reverse 0 u (fun i j _ => hu i j (by intro a ha; omega))
  | succ d ih =>
    intro u hu
    let B : ℕ → Fin d → ℝ := fun i a => s (i+a.val)
    let F : ℝ → (Fin d → ℝ) → ℝ := fun t b =>
      if h : ∃ j, s j = t ∧ B (j+1) = b then u h.choose else 0
    have rep (i : ℕ) : F (s i) (B (i+1)) = u i := by
      have h : ∃ j, s j = s i ∧ B (j+1) = B (i+1) := ⟨i, rfl, rfl⟩
      dsimp only [F]
      rw [dif_pos h]
      apply hu
      intro a ha
      cases a with
      | zero => exact h.choose_spec.1
      | succ a =>
        have e := congrFun h.choose_spec.2 ⟨a, by omega⟩
        change s (h.choose + 1 + a) = s (i + 1 + a) at e
        rwa [show h.choose + a.succ = h.choose + 1 + a by omega,
             show i + a.succ = i + 1 + a by omega]
    let A := fun b => (F 1 b + F (-1) b) / 2
    let D := fun b => (F 1 b - F (-1) b) / 2
    have hm := ih (fun j => A (B j)) (by
      intro i j e
      exact congrArg A (funext fun a => e a.val a.isLt))
    have hshift := shift_mean (fun j => s (j+d) * A (B j)) hm
    have hr := reverse (d+1) (fun i => s (i+1+d) * D (B (i+1))) (by
      intro i j e
      have he : B (i+1) = B (j+1) := funext fun a => e a.val (by omega)
      rw [he, e d (by omega)])
    have z := hshift.add hr
    rw [add_zero] at z
    refine z.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← add_div, ← sum_add_distrib]
    apply congrArg (fun t : ℝ => t / n)
    apply sum_congr rfl
    intro i _
    rw [← rep i, show i + (d+1) = i + 1 + d by omega]
    dsimp only [A, D]
    rcases sign i with hi | hi <;> rw [hi] <;> ring

