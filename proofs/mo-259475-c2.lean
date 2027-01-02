import OMAStatements.S_mo_259475_c2

open OMA.S_mo_259475_c2 Filter Topology
open scoped RealInnerProductSpace

private theorem shiftLimit {A : Type} [TopologicalSpace A] {a : A} {x : ℕ → A}
    (k : ℕ) : Tendsto (fun n => x (n+k)) atTop (𝓝 a) ↔ Tendsto x atTop (𝓝 a) := by
  constructor
  · intro h
    apply (h.comp (tendsto_sub_atTop_nat k)).congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [Function.comp, Nat.sub_add_cancel hn]
  · intro h
    exact h.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n k) tendsto_id)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem limits {F G : E → E} {g : E → ℝ} (hg : Continuous g)
    (hF : Continuous F) (hG : Continuous G) {α p i d : ℝ} (ha : 0 < α) (hi : i ≠ 0)
    {x : ℕ → E} {μ : ℕ → ℝ} {z : E} {m : ℝ}
    (h : PID F g G α p i d x μ) (hx : Tendsto x atTop (𝓝 z))
    (hm : Tendsto μ atTop (𝓝 m)) : g z = 0 ∧ F z + m • G z = 0 := by
  have hx' := (shiftLimit 1).mpr hx
  have hm' := (shiftLimit 1).mpr hm
  have hG' := (hG.tendsto z).comp hx
  have hg' := (hg.tendsto z).comp hx
  constructor
  · let S := fun n => i * ∑ j ∈ Finset.range n, g (x j)
    have hs : Tendsto S atTop (𝓝 (m - p * g z - d * ⟪G z, z - z⟫)) := by
      apply ((hm'.sub (hg'.const_mul p)).sub
        ((hG'.inner (hx'.sub hx)).const_mul d)).congr'
      filter_upwards with n
      simp only [S, Function.comp_apply, (h n).2]
      ring
    have ht : Tendsto (fun n => S (n+1) - S n) atTop (𝓝 (i * g z)) := by
      apply (hg'.const_mul i).congr'
      filter_upwards with n
      simp only [S, Finset.sum_range_succ, Function.comp_apply]
      ring
    have he := tendsto_nhds_unique ht (((shiftLimit 1).mpr hs).sub hs)
    rw [sub_self] at he
    exact (mul_eq_zero.mp he).resolve_left hi
  · have ht : Tendsto (fun n => x n - x (n+1)) atTop (𝓝 (α • (F z + m • G z))) := by
      apply ((((hF.tendsto z).comp hx).add (hm.smul hG')).const_smul α).congr'
      filter_upwards with n
      simp [(h n).1]
    have he := tendsto_nhds_unique ht (hx.sub hx')
    rw [sub_self] at he
    exact (smul_eq_zero.mp he).resolve_left ha.ne'

private theorem runPID (F : E → E) (g : E → ℝ) (G : E → E) (α p i d : ℝ)
    (y : E) (v : ℝ) : ∃ (x : ℕ → E) (μ : ℕ → ℝ),
      x 0 = y ∧ μ 0 = v ∧ PID F g G α p i d x μ := by
  let step := fun s : E × ℝ × ℝ =>
    let z := s.1 - α • (F s.1 + s.2.1 • G s.1)
    (z, p * g s.1 + i * s.2.2 + d * ⟪G s.1, z - s.1⟫, s.2.2 + g s.1)
  let s : ℕ → E × ℝ × ℝ := Nat.rec (y,v,0) (fun _ t => step t)
  have hs (n : ℕ) : (s n).2.2 = ∑ k ∈ Finset.range n, g (s k).1 := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
  refine ⟨fun n => (s n).1, fun n => (s n).2.1, rfl, rfl, fun n => ⟨rfl, ?_⟩⟩
  rw [← hs]

private theorem objective (u : E) (c b : ℝ) :
    Grad (fun y : E => c / 2 * ‖y‖ ^ 2 + b * ⟪u, y⟫) (fun y => c • y + b • u) := by
  intro y
  have h := (((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq).const_mul (c/2)).add
    (((innerSL ℝ u).hasFDerivAt (x := y)).const_mul b)
  convert h using 1 <;> try rfl
  ext w
  simp
  ring

private theorem settle (u : E) (hu : ‖u‖ = 1) (c b α : ℝ) (ha : 0 < α)
    (x : ℕ → E) (μ : ℕ → ℝ)
    (h : PID (fun y => c • y + b • u) (fun y => ⟪u, y⟫) (fun _ => u)
      α ((3-α*c)/α) (1/α) ((2-α*c)/α) x μ) :
    ∀ n : ℕ, ⟪u, x (n+3)⟫ = 0 ∧ μ (n+3) = -b := by
  let r := 1 - α*c
  let e := fun n => ⟪u, x n⟫
  let t := fun n => (∑ j ∈ Finset.range n, e j) + α*b
  have ht (n : ℕ) : t (n+1) = t n + e n := by
    simp only [t, Finset.sum_range_succ]
    ring
  have he (n : ℕ) : e (n+1) = r * e n - α * (μ n + b) := by
    simp only [e, r, (h n).1, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
    ring
  have hm (n : ℕ) : α * (μ (n+1) + b) = (1+r) * e (n+1) + t (n+1) := by
    rw [(h n).2, ht]
    simp only [inner_sub_right, t, e, r]
    field_simp
    ring
  have h2 (n : ℕ) : e (n+2) = -e (n+1) - t (n+1) := by
    rw [he (n+1), hm n]
    ring
  have h3 (n : ℕ) : e (n+3) = 0 := by
    rw [h2 (n+1), ht (n+1), h2 n]
    ring
  intro n
  refine ⟨h3 n, ?_⟩
  have hh := he (n+3)
  rw [h3 n, show n+3+1 = n+1+3 by omega, h3 (n+1), mul_zero, zero_sub] at hh
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (neg_eq_zero.mp hh.symm)).resolve_left ha.ne')

theorem OMA.solution : type_of% @OMA.S_mo_259475_c2.main := by
  intro E _ _ _
  constructor
  · intro f g F G _ hg _ _ hF hG α p i d ha hi x μ z m h hx hm
    exact limits hg.continuous hF hG ha hi h hx hm
  intro u hu c b α hc ha hac
  dsimp only
  have hg : ContDiff ℝ ⊤ (fun y : E => ⟪u, y⟫) := (innerSL ℝ u).contDiff
  refine ⟨(contDiff_const.mul (contDiff_id.norm_sq ℝ)).add (contDiff_const.mul hg),
    hg, objective u c b, fun y => (innerSL ℝ u).hasFDerivAt, inner_zero_right _, ?_,
    (3-α*c)/α, 1/α, (2-α*c)/α, div_pos (by linarith) ha, by positivity,
    div_pos (by linarith) ha, ?_⟩
  · intro y hy hn
    simp only [hy, norm_zero, inner_zero_right, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    have := norm_pos_iff.mpr hn
    positivity
  intro y v
  obtain ⟨x, μ, hx, hm, h⟩ := runPID (fun y => c • y + b • u) (fun y => ⟪u, y⟫)
    (fun _ => u) α ((3-α*c)/α) (1/α) ((2-α*c)/α) y v
  have hs := settle u hu c b α ha x μ h
  refine ⟨x, μ, hx, hm, h, hs, (shiftLimit 3).mp ?_, (shiftLimit 3).mp ?_⟩
  · have hp (n : ℕ) : x (n+3) = (1-α*c)^n • x 3 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show n.succ+3 = n+3+1 by omega, (h (n+3)).1, (hs n).2, ih, pow_succ]
        module
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-α*c)
      (by nlinarith)
    have hl := ht.smul (tendsto_const_nhds (x := x 3))
    rw [zero_smul] at hl
    exact hl.congr' (Eventually.of_forall fun n => (hp n).symm)
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hs n).2.symm)
