import OMAStatements.S_mo_433613_c2
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_433613_c2
open scoped RealInnerProductSpace

namespace Robustness
variable {m n : ℕ}

private theorem gram (X E : Data m n) (r : ℝ) (hE : ‖E‖ ≤ r)
    (x y : Vec n) (hx : ‖x‖ = 1) :
    |⟪(X + E) x, (X + E) y⟫ - ⟪X x, X y⟫| ≤
      r * (2 * ‖X‖ + r) * ‖y‖ := by
  have hr := (norm_nonneg E).trans hE
  have h₁ : ‖(X + E) x‖ ≤ ‖X‖ + r := by
    apply ((X + E).le_opNorm x).trans
    rw [hx, mul_one]
    exact (norm_add_le X E).trans (by gcongr)
  have h₂ : ‖E x‖ ≤ r := by
    apply (E.le_opNorm x).trans
    rwa [hx, mul_one]
  have h₃ : ‖E y‖ ≤ r * ‖y‖ :=
    (E.le_opNorm y).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg y))
  rw [show ⟪(X + E) x, (X + E) y⟫ - ⟪X x, X y⟫ =
      ⟪(X + E) x, E y⟫ + ⟪E x, X y⟫ by
        simp only [show ∀ p : Vec n, (X + E) p = X p + E p from fun _ => rfl, inner_add_left, inner_add_right]
        ring]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ ‖(X + E) x‖ * ‖E y‖ + ‖E x‖ * ‖X y‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (‖X‖ + r) * (r * ‖y‖) + r * (‖X‖ * ‖y‖) := by
      have := X.le_opNorm y
      gcongr
    _ = _ := by ring

private theorem noise_cont : Continuous (noise (m := m) (n := n)) := by
  let L : Entries m n →ₗ[ℝ] Data m n := {
    toFun := noise
    map_add' := by
      intro x y
      unfold noise
      rw [show Matrix.of (fun i j => (x + y) (i,j)) =
        Matrix.of (fun i j => x (i,j)) + Matrix.of (fun i j => y (i,j)) from rfl, map_add, map_add]
    map_smul' := by
      intro c x
      unfold noise
      rw [show Matrix.of (fun i j => (c • x) (i,j)) =
        c • Matrix.of (fun i j => x (i,j)) from rfl, map_smul, map_smul]
      rfl }
  exact L.continuous_of_finiteDimensional

private theorem perturb (X E : Data m n) (r : ℝ) (hE : ‖E‖ ≤ r)
    (S : Submodule ℝ (Vec n)) (k : ℕ) (hd : Module.finrank ℝ S = k)
    (a b : ℝ) (h : Gap X S a b) (v : Vec n) (t : ℝ) (hv : Leading (X + E) k v t) :
    let d := r * (2 * ‖X‖ + r)
    (a - b - d) * ‖v - S.starProjection v‖ ≤ d := by
  let d := r * (2 * ‖X‖ + r)
  obtain ⟨_, hlo, hhi, hcross⟩ := h
  obtain ⟨hv, heig, hmin⟩ := hv
  obtain ⟨x, hx, hx1, hxt⟩ := hmin S hd
  have ht : a - d ≤ t := by
    have hxx := (abs_le.mp (gram X E r hE x x hx1)).1
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx1, mul_one] at hxx
    have hl := hlo x hx
    rw [hx1, one_pow, mul_one] at hl
    unfold d
    linarith
  let u := S.starProjection v
  let w := v - u
  have hu : u ∈ S := S.starProjection_apply_mem v
  have hw : w ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hsum : v = u + w := by unfold w; abel
  have h₁ : ⟪v, w⟫ = ‖w‖^2 := by
    rw [hsum, inner_add_left, hw u hu, zero_add, real_inner_self_eq_norm_sq]
  have h₂ : ⟪X v, X w⟫ = ‖X w‖^2 := by
    rw [hsum, map_add, inner_add_left, hcross u hu w hw, zero_add, real_inner_self_eq_norm_sq]
  have hb := (abs_le.mp (gram X E r hE v w hv)).2
  rw [heig, h₁, h₂] at hb
  change (a - b - d) * ‖w‖ ≤ d
  rcases (norm_nonneg w).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    have hr := (norm_nonneg E).trans hE
    unfold d
    positivity
  apply le_of_mul_le_mul_right _ hz
  change t * ‖w‖^2 - ‖X w‖^2 ≤ d * ‖w‖ at hb
  linarith only [hb, hhi w hw, mul_le_mul_of_nonneg_right ht (sq_nonneg ‖w‖)]

end Robustness

theorem OMA.solution : type_of% @OMA.S_mo_433613_c2.main := by
  intro m n q hq
  let μ : Measure (Entries m n) :=
    Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1
  let A : ℕ → Set (Entries m n) := fun i => {z | ‖noise z‖ ≤ (i : ℝ) + 1}
  have hm : Monotone A := by
    intro i j hij z hz
    exact le_trans (show ‖noise z‖ ≤ (i : ℝ) + 1 from hz)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)
  have hu : (⋃ i, A i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i, hi⟩ := exists_nat_gt ‖noise z‖
    exact Set.mem_iUnion.mpr ⟨i, show ‖noise z‖ ≤ (i : ℝ) + 1 by linarith⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hm
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  rw [hu, measure_univ] at hlim
  obtain ⟨i, hi⟩ := (hlim.eventually (lt_mem_nhds hq)).exists
  refine ⟨(i : ℝ) + 1, by positivity, A i, ?_, hi, ?_⟩
  · exact measurableSet_le Robustness.noise_cont.norm.measurable measurable_const
  intro k _ _ X S hd a b hg z hz σ hσ v t hv
  apply Robustness.perturb X (σ • noise z) (σ * ((i : ℝ) + 1)) _ S k hd a b hg v t hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
  exact mul_le_mul_of_nonneg_left hz hσ
