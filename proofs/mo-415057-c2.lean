import OMAStatements.S_mo_415057_c2

open OMA.S_mo_415057_c2
noncomputable section
namespace DiskExample

abbrev E := X 2
def r (x : E) := (x 0 - 1)^2 + (x 1 - 3/2)^2
def U : Set E := {x | r x < 1/4}
def z : E := ![1, 3/2]
def f (x : E) := 2 * x 0 + 3 * x 1 - 3
def g (x : E) := x 0 * x 0 + x 1 * x 1
def u (i : Fin 2) : E → ℝ := if i = 0 then f else fun _ => 0
def v (_ : Fin 2) := g
def P : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else -1

lemma df (i : Fin 2) : D i f = fun _ => if i = 0 then 2 else 3 := by
  funext x
  have a := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have b := hasFDerivAt_apply (𝕜 := ℝ) 1 x
  unfold D f
  erw [(((a.const_mul 2).add (b.const_mul 3)).sub_const 3).fderiv]
  fin_cases i <;> simp

lemma dg (i : Fin 2) : D i g = fun x => 2 * x i := by
  funext x
  have a := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have b := hasFDerivAt_apply (𝕜 := ℝ) 1 x
  unfold D g
  erw [((a.mul' a).add (b.mul' b)).fderiv]
  fin_cases i <;> simp <;> ring

lemma ddg (j i : Fin 2) (x : E) : D j (D i g) x = if i = j then 2 else 0 := by
  rw [dg]
  unfold D
  rw [((hasFDerivAt_apply (𝕜 := ℝ) i x).const_mul 2).fderiv]
  simp [Pi.single_apply, mul_ite]

lemma dc (j : Fin 2) (b : ℝ) (x : E) : D j (fun _ => b) x = 0 := by
  simp [D]

lemma solU : Sol U 1 P (fun _ => 1) u := by
  intro i
  fin_cases i
  · change ContinuousOn f _ ∧ ContDiffOn ℝ 2 f _ ∧ _
    refine ⟨by unfold f; fun_prop, by unfold f; fun_prop, ?_⟩
    intro x _
    simp [Fin.sum_univ_two, u, P, df, dc, Matrix.one_apply]
    ring
  · have dz (j : Fin 2) : D j (fun _ : E => 0) = fun _ => 0 := funext (dc j 0)
    simp [u, dz, continuousOn_const, contDiffOn_const]

lemma solV : Sol U 1 P (fun _ => 1) v := by
  intro i
  refine ⟨by unfold v g; fun_prop, by unfold v g; fun_prop, ?_⟩
  intro x _
  simp only [v, Fin.sum_univ_two, ddg]
  simp [P, dg, g]
  ring

lemma bounds (x : E) (h : r x ≤ 1/4) :
    1/2 ≤ x 0 ∧ x 0 ≤ 3/2 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2 := by
  unfold r at h
  constructor
  · nlinarith [sq_nonneg (x 1 - 3/2), sq_nonneg (x 0 - 1/2)]
  constructor
  · nlinarith [sq_nonneg (x 1 - 3/2), sq_nonneg (x 0 - 3/2)]
  constructor
  · nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
  · nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 2)]

lemma bounded : Bornology.IsBounded U := by
  refine (isCompact_Icc (a := (0 : E)) (b := fun _ => 2)).isBounded.subset ?_
  intro x hx
  obtain ⟨a,b,c,d⟩ := bounds x (le_of_lt hx)
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

lemma convexU : Convex ℝ U := by
  intro x hx y hy a b ha hb hab
  change r x < 1/4 at hx
  change r y < 1/4 at hy
  change r (a • x + b • y) < 1/4
  have h : a * r x + b * r y < 1/4 := by
    rcases ha.eq_or_lt with h|h
    · have : b = 1 := by linarith
      simpa [← h, this] using hy
    nlinarith [mul_lt_mul_of_pos_left hx h, mul_le_mul_of_nonneg_left hy.le hb]
  have e : b = 1 - a := by linarith
  subst b
  simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linarith [mul_nonneg (mul_nonneg ha hb)
    (add_nonneg (sq_nonneg (x 0 - y 0)) (sq_nonneg (x 1 - y 1)))]

end DiskExample

open DiskExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415057_c2.main) := by
  intro compare
  have hz : z ∈ U := by norm_num [U, r, z]
  have hr : Continuous r := by unfold r; fun_prop
  have positive : ∀ x ∈ U, ∀ i, 0 < x i := by
    intro x hx i
    obtain ⟨a,b,c,d⟩ := bounds x (le_of_lt hx)
    fin_cases i <;> simp <;> linarith
  have boundary : ∃ M : ℝ, ∀ x ∈ frontier U, ∀ i,
      0 ≤ u i x ∧ u i x ≤ v i x ∧ v i x ≤ M := by
    refine ⟨7, ?_⟩
    intro x hx i
    have he : r x = 1/4 :=
      frontier_lt_subset_eq hr (continuous_const (y := (1/4 : ℝ))) hx
    obtain ⟨a,b,c,d⟩ := bounds x he.le
    have eq : f x = g x := by unfold r at he; unfold f g; linarith
    have lo : 0 ≤ g x := by rw [← eq]; unfold f; linarith
    have hi : g x ≤ 7 := by rw [← eq]; unfold f; linarith
    unfold u v
    split
    · exact ⟨eq.symm ▸ lo, eq.le, hi⟩
    · exact ⟨le_rfl, lo, hi⟩
  have h := compare 2 (by decide) U ⟨z,hz⟩ (isOpen_lt hr continuous_const)
    (convexU.isConnected ⟨z,hz⟩) bounded positive 1 P (fun _ => 1)
    Matrix.PosDef.one (by simp [P]) (by intro i j hij; simp [P, hij])
    (by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two, P])
    (by simp) u v solU solV boundary z hz 0
  norm_num [u, v, f, g, z] at h

end
