import OMAStatements.S_mo_282749_c2

-- Upstream: lefttosolve statements/mo-282749-c2.lean (declaration OMA.S_mo_282749_c2.main)
-- Credit: @TataSatyaPratheek
-- Counterexample with the descent sign. n = 1, F(x, y) = ψ(x - 2y) with ψ(s) = s²/(1 + s²):
-- nonnegative, differentiable, not convex in x nor in y (ψ(2) = 4/5 > (ψ(1) + ψ(3))/2 = 7/10).
-- ∇₁F(x, y) = ψ'(x - 2y) with ψ'(s) = 2s/(1 + s²)², which vanishes only at s = 0; so the only
-- diagonal stationary point is θ = 0 (it exists). Steps α_t = 1/2, β_t = 1/(2(t+1)), so
-- β_t/α_t = 1/(t+1) → 0 (and Σβ_t = ∞). From (x₀, y₀) = (1, 1) the region {x ≥ 1, y ≥ 1} is
-- invariant: if x - 2y ≤ 0 the descent step does not decrease x; if s = x - 2y > 0 then
-- α ψ'(s) ≤ s, so x_{t+1} ≥ 2y_t ≥ 2; y_{t+1} is a convex combination of x_t, y_t ≥ 1.
-- Hence y_t ≥ 1 for all t, and (x_t, y_t) cannot converge to (0, 0).

open Filter Topology OMA.S_mo_282749_c2

namespace OMA.P_mo_282749_c2

noncomputable def psi (s : ℝ) : ℝ := s ^ 2 / (1 + s ^ 2)

noncomputable def dpsi (s : ℝ) : ℝ := 2 * s / (1 + s ^ 2) ^ 2

theorem hasDerivAt_psi (s : ℝ) : HasDerivAt psi (dpsi s) s := by
  have hne : (1 + s ^ 2) ≠ 0 := by positivity
  have h := (hasDerivAt_pow 2 s).div ((hasDerivAt_pow 2 s).const_add 1) hne
  refine h.congr_deriv ?_
  simp only [dpsi]
  field_simp
  ring

noncomputable def F (x y : Space 1) : ℝ := psi (x 0 - 2 * y 0)

theorem grad_eq (x y : Space 1) (i : Fin 1) : grad₁ F x y i = dpsi (x 0 - 2 * y 0) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  unfold grad₁
  have hfun : (fun t : ℝ => F (x + Pi.single 0 t) y) = fun t => psi (x 0 - 2 * y 0 + t) := by
    funext t
    simp only [F, Pi.add_apply, Pi.single_eq_same]
    ring_nf
  rw [hfun]
  have h := (hasDerivAt_psi (x 0 - 2 * y 0 + 0)).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_add (x 0 - 2 * y 0))
  simp only [add_zero, mul_one] at h
  exact h.deriv

theorem F_nonneg (x y : Space 1) : 0 ≤ F x y := by
  unfold F psi
  positivity

theorem nonconvex_x : ¬ ∀ y, ConvexOn ℝ Set.univ (fun x => F x y) := by
  intro h
  have hm := (h 0).2 (Set.mem_univ (fun _ : Fin 1 => (1 : ℝ)))
    (Set.mem_univ (fun _ : Fin 1 => (3 : ℝ)))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  norm_num [F, psi, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm

theorem nonconvex_y : ¬ ∀ x, ConvexOn ℝ Set.univ (F x) := by
  intro h
  have hm := (h 0).2 (Set.mem_univ (fun _ : Fin 1 => (-1 / 2 : ℝ)))
    (Set.mem_univ (fun _ : Fin 1 => (-3 / 2 : ℝ)))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  norm_num [F, psi, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm

theorem diff (y : Space 1) : Differentiable ℝ (fun x => F x y) := by
  intro x
  have h1 : DifferentiableAt ℝ (fun x : Space 1 => x 0 - 2 * y 0) x :=
    (differentiableAt_apply (0 : Fin 1) x).sub_const _
  have h2 : DifferentiableAt ℝ psi (x 0 - 2 * y 0) := (hasDerivAt_psi _).differentiableAt
  exact h2.comp x h1

theorem grad_zero : grad₁ F 0 0 = 0 := by
  funext i
  rw [grad_eq]
  simp [dpsi]

noncomputable def α : ℕ → ℝ := fun _ => 1 / 2

noncomputable def β : ℕ → ℝ := fun t => 1 / (2 * ((t : ℝ) + 1))

theorem β_pos (t : ℕ) : 0 < β t := by
  unfold β
  positivity

theorem β_le_one (t : ℕ) : β t ≤ 1 := by
  unfold β
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  linarith

theorem ratio : Tendsto (fun t => β t / α t) atTop (𝓝 0) := by
  have h : (fun t => β t / α t) = fun t : ℕ => 1 / ((t : ℝ) + 1) := by
    funext t
    unfold α β
    have : ((t : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [h]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

def init : Space 1 × Space 1 := (fun _ => 1, fun _ => 1)

theorem step_x (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x - 1 / 2 * dpsi (x - 2 * y) := by
  unfold dpsi
  set s := x - 2 * y with hs
  have hden : 0 < (1 + s ^ 2) ^ 2 := by positivity
  rcases le_or_gt s 0 with h | h
  · have : 2 * s / (1 + s ^ 2) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    linarith
  · have h1 : (1 : ℝ) ≤ (1 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
    have : 2 * s / (1 + s ^ 2) ^ 2 ≤ 2 * s := div_le_self (by linarith) h1
    linarith

theorem invariant (t : ℕ) :
    1 ≤ (iterate F α β init t).1 0 ∧ 1 ≤ (iterate F α β init t).2 0 := by
  induction t with
  | zero => simp [iterate, init]
  | succ t ih =>
    rcases hp : iterate F α β init t with ⟨x, y⟩
    rw [hp] at ih
    obtain ⟨hx, hy⟩ := ih
    simp only [iterate, hp, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, grad_eq]
    refine ⟨?_, ?_⟩
    · have := step_x (x 0) (y 0) hx hy
      simpa [α] using this
    · have hb0 := (β_pos t).le
      have hb1 := β_le_one t
      nlinarith [mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hy), mul_nonneg hb0 (sub_nonneg.2 hx)]

end OMA.P_mo_282749_c2

open OMA.P_mo_282749_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282749_c2.main) := by
  intro h
  obtain ⟨θ, hθ, hlim⟩ := h 1 one_pos F F_nonneg nonconvex_x nonconvex_y diff ⟨0, grad_zero⟩
    α β (fun _ => by norm_num [α]) β_pos ratio init
  have hθ0 : θ 0 = 0 := by
    have h0 := congrFun hθ 0
    rw [grad_eq] at h0
    simp only [dpsi, Pi.zero_apply] at h0
    have hden : (1 + (θ 0 - 2 * θ 0) ^ 2) ^ 2 ≠ 0 := by positivity
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · linarith
    · exact absurd h0 hden
  have hy : Tendsto (fun t => (iterate F α β init t).2 0) atTop (𝓝 (θ 0)) :=
    (((continuous_apply (0 : Fin 1)).comp continuous_snd).tendsto (θ, θ)).comp hlim
  have h1 : 1 ≤ θ 0 := ge_of_tendsto hy (Eventually.of_forall fun t => (invariant t).2)
  linarith
