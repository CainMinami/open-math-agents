import OMAStatements.S_mo_436283_c2

open OMA.S_mo_436283_c2 Filter Topology
noncomputable section
namespace Bending

def modulus (a y : ℝ) := 2 + a * y
def w (x : ℝ) := -(x ^ 2) / 2
def stress (a : ℝ) : Stress := fun y z =>
  !![modulus a y * z, 0, 0; 0, 0, 0; 0, 0, 0]

lemma pos (a : ℝ) (ha : a = 1 ∨ a = -1) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    0 < modulus a y := by
  obtain ⟨h,k⟩ := hy
  unfold modulus
  rcases ha with rfl | rfl <;> linarith

lemma curvature : deriv (deriv w) = fun _ => -1 := by
  have h : deriv w = fun x => -x := by
    funext x
    unfold w
    simp [deriv_div_const]
    ring
  rw [h]
  funext x
  simp

lemma rigidity (a : ℝ) : area (fun y z => modulus a y * z ^ 2) = 8 / 3 := by
  unfold area modulus
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (f := fun _ : ℝ => (2 : ℝ)) (g := fun x => a * x) (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num

lemma beam (a : ℝ) (ha : a = 1 ∨ a = -1) :
    Beam (8 / 3) w (fun _ => 0) (modulus a) (stress a) := by
  refine ⟨by unfold w; fun_prop, by unfold modulus; fun_prop, pos a ha, (rigidity a).symm,
    by simp [curvature], ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp [stress, curvature]
  · intro y z i
    fin_cases i <;> simp [stress]
  · intro y z _ _
    constructor <;> intro _ i <;> fin_cases i <;> simp [stress]
  · dsimp only
    intro y z hy _
    let e := fun u v => stress a u v 0 0 / modulus a u
    have H : ∀ᶠ u in 𝓝 y, e u = fun v => v := by
      filter_upwards [Ioo_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2] with u hu
      funext v
      change modulus a u * v / modulus a u = v
      exact mul_div_cancel_left₀ _ (pos a ha u ⟨hu.1.le,hu.2.le⟩).ne'
    have h₁ : (fun u => e u z) =ᶠ[𝓝 y] fun _ => z :=
      H.mono fun u hu => congrFun hu z
    have h₂ : (fun u => deriv (e u) z) =ᶠ[𝓝 y] fun _ => 1 :=
      H.mono fun u hu => by simp [hu]
    change deriv (deriv (fun u => e u z)) y = 0 ∧
      deriv (fun u => deriv (e u) z) y = 0 ∧ deriv (deriv (e y)) z = 0
    rw [h₁.deriv.deriv_eq, h₂.deriv_eq, H.self_of_nhds]
    simp

lemma linearInt (b : ℝ) : (∫ z in (-1 : ℝ)..1, b * z) = 0 := by
  rw [intervalIntegral.integral_const_mul b (fun x => x), integral_id]
  norm_num

lemma forces (a : ℝ) : force (stress a) = 0 := by
  funext i
  fin_cases i <;> simp [force, area, stress, linearInt]

lemma moments (a : ℝ) : moment (stress a) = ![0, 8/3, 0] := by
  funext i
  fin_cases i
  · simp [moment, area, stress]
  · change area (fun y z => z * (modulus a y * z)) = 8 / 3
    simp_rw [show ∀ b z : ℝ, z * (b * z) = b * z ^ 2 by intros; ring]
    exact rigidity a
  · simp [moment, area, stress, linearInt, intervalIntegral.integral_const_mul]

open MeasureTheory
abbrev I := Set.Icc (-1 : ℝ) 1
abbrev D := I ×ˢ I
abbrev Regular (f : ℝ → ℝ → ℝ) := ContinuousOn (Function.uncurry f) D

lemma toArea (f : ℝ → ℝ → ℝ) (hf : Regular f) :
    area f = ∫ p in D, f p.1 p.2 := by
  have h : IntegrableOn (Function.uncurry f) D :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold IntegrableOn at h
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  change area f = ∫ p in D, Function.uncurry f p
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ h]
  unfold area
  simp_rw [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
    ← integral_Icc_eq_integral_Ioc]
  rfl

lemma compareArea (f g u v : ℝ → ℝ → ℝ)
    (hf : Regular f) (hg : Regular g) (hu : Regular u) (hv : Regular v)
    (he : area u = area v)
    (hle : ∀ y ∈ I, ∀ z ∈ I, f y z + u y z ≤ g y z + v y z) :
    area f ≤ area g := by
  rw [toArea u hu, toArea v hv] at he
  rw [toArea f hf, toArea g hg]
  have hi : ∀ a, Regular a → IntegrableOn (Function.uncurry a) D :=
    fun _ h => h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have H := integral_mono_ae ((hi f hf).add (hi u hu)) ((hi g hg).add (hi v hv))
    (by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
      exact hle p.1 hp.1 p.2 hp.2)
  simp only [Pi.add_apply] at H
  rw [integral_add (hi f hf) (hi u hu), integral_add (hi g hg) (hi v hv)] at H
  simp only [Function.uncurry_def] at H
  linarith

lemma minimal (a : ℝ) (ha : a = 1 ∨ a = -1) : minimizes (modulus a) (stress a) := by
  intro t ht _ hm
  have reg : ∀ r : Stress, (∀ i j, Continuous (fun p : ℝ × ℝ => r p.1 p.2 i j)) →
      Regular (energy (modulus a) r) := by
    intro r hr
    unfold Regular Function.uncurry energy
    apply ContinuousOn.div
    · apply Continuous.continuousOn
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hr i j).pow 2
    · unfold modulus
      fun_prop
    · intro p hp
      exact mul_ne_zero (by norm_num) (pos a ha p.1 hp.1).ne'
  have hs : ∀ i j, Continuous (fun p : ℝ × ℝ => stress a p.1 p.2 i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [stress, modulus] <;> fun_prop
  refine compareArea _ _ (fun y z => z * t y z 0 0) (fun y z => z * stress a y z 0 0)
    (reg _ hs) (reg _ ht) (continuous_snd.mul (ht 0 0)).continuousOn
    (continuous_snd.mul (hs 0 0)).continuousOn (congrFun hm 1) ?_
  intro y hy z _
  have h := pos a ha y hy
  simp [energy, Fin.sum_univ_succ, stress]
  field_simp
  nlinarith only [sq_nonneg (t y z 0 0 - modulus a y * z),
    sq_nonneg (t y z 0 1), sq_nonneg (t y z 0 2), sq_nonneg (t y z 1 0),
    sq_nonneg (t y z 1 1), sq_nonneg (t y z 1 2), sq_nonneg (t y z 2 0),
    sq_nonneg (t y z 2 1), sq_nonneg (t y z 2 2)]

end Bending
open Bending

theorem OMA.solution : type_of% @OMA.S_mo_436283_c2.main := by
  refine ⟨8/3, w, fun _ => 0, modulus 1, modulus (-1), stress 1, stress (-1),
    by norm_num, beam _ (.inl rfl), beam _ (.inr rfl), minimal _ (.inl rfl),
    minimal _ (.inr rfl), by rw [forces, forces], by rw [moments, moments],
    by rw [moments]; norm_num, 1/2, 1/2, by norm_num, by norm_num, ?_⟩
  norm_num [stress, modulus]

end
