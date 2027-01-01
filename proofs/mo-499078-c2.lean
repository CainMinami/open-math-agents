import OMAStatements.S_mo_499078_c2
import Mathlib

namespace Sum499078
open OMA.S_mo_499078_c2 Filter Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    (ι : X ≃ₜ Y) (P : X →L[ℝ] X) (g : X → Y)

/-- `P x` as a point of the range -/
def rg (x : X) : LinearMap.range (P : X →ₗ[ℝ] X) := ⟨P x, LinearMap.mem_range_self (P : X →ₗ[ℝ] X) x⟩

omit [Module ℝ Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] in
/-- a solution gives a fixed point -/
lemma fix_of_sol {x : X} {z : Y} (h : g (P x) + ι x = z) :
    testMap ι P g z (rg P x) = rg P x := by
  apply Subtype.ext
  change P (ι.symm (z - g (P x))) = P x
  rw [← h, add_sub_cancel_left, ι.symm_apply_apply]

omit [Module ℝ Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] in
/-- a fixed point gives a solution -/
lemma sol_of_fix {u : LinearMap.range (P : X →ₗ[ℝ] X)} {z : Y} (h : testMap ι P g z u = u) :
    g (P (ι.symm (z - g u))) + ι (ι.symm (z - g u)) = z := by
  have h' : P (ι.symm (z - g u)) = u := congrArg Subtype.val h
  rw [h', ι.apply_symm_apply, add_sub_cancel]

omit [Module ℝ Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] in
lemma inj_iff : Function.Injective (fun x => g (P x) + ι x) ↔
      ∀ z u v, testMap ι P g z u = u → testMap ι P g z v = v → u = v := by
  constructor
  · intro H z u v hu hv
    have := H ((sol_of_fix ι P g hu).trans (sol_of_fix ι P g hv).symm)
    rw [← hu, ← hv]
    exact Subtype.ext (congrArg P this)
  · intro H x y hxy
    have h := H _ _ _ (fix_of_sol ι P g (x := x) rfl) (fix_of_sol ι P g (x := y) hxy.symm)
    have h' : P x = P y := congrArg Subtype.val h
    have hxy' : g (P x) + ι x = g (P y) + ι y := hxy
    rw [h'] at hxy'
    exact ι.injective (add_left_cancel hxy')

omit [Module ℝ Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] in
lemma surj_iff : Function.Surjective (fun x => g (P x) + ι x) ↔ ∀ z, ∃ u, testMap ι P g z u = u := by
  constructor
  · intro H z
    obtain ⟨x, hx⟩ := H z
    exact ⟨_, fix_of_sol ι P g hx⟩
  · intro H z
    obtain ⟨u, hu⟩ := H z
    exact ⟨_, sol_of_fix ι P g hu⟩

omit [Module ℝ Y] [ContinuousSMul ℝ Y] in
lemma homeo (hfin : FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))) (hg : Continuous g)
    (K : NNReal) (hK : K < 1) (hL : ∀ z, LipschitzWith K (testMap ι P g z)) :
    IsHomeomorph (fun x => g (P x) + ι x) := by
  haveI : CompleteSpace (LinearMap.range (P : X →ₗ[ℝ] X)) := FiniteDimensional.complete ℝ _
  have hc : ∀ z, ContractingWith K (testMap ι P g z) := fun z => ⟨hK, hL z⟩
  choose U hU using fun z => (⟨_, (hc z).fixedPoint_isFixedPt⟩ : ∃ u, testMap ι P g z u = u)
  have hinj : Function.Injective (fun x => g (P x) + ι x) :=
    (inj_iff ι P g).mpr fun z u v hu hv => (hc z).fixedPoint_unique' hu hv
  have hUc : Continuous U := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hb : ∀ z, dist (U z) (U z₀) ≤
        dist (testMap ι P g z (U z₀)) (testMap ι P g z₀ (U z₀)) / (1 - K) := by
      intro z
      have hK' : (0 : ℝ) < 1 - K := sub_pos.mpr (by exact_mod_cast hK)
      rw [le_div_iff₀ hK']
      have h1 := dist_triangle (U z) (testMap ι P g z (U z₀)) (U z₀)
      have h2 := (hL z).dist_le_mul (U z) (U z₀)
      rw [hU z] at h2
      rw [hU z₀]
      linarith
    have hcont : Continuous fun z => testMap ι P g z (U z₀) :=
      Continuous.subtype_mk (by fun_prop) _
    have hlim : Tendsto (fun z => dist (testMap ι P g z (U z₀)) (testMap ι P g z₀ (U z₀)) / (1 - K))
        (𝓝 z₀) (𝓝 0) := by
      have := ((hcont.dist (continuous_const (y := testMap ι P g z₀ (U z₀)))).div_const
        (1 - (K : ℝ))).tendsto z₀
      simpa using this
    exact squeeze_zero (fun _ => dist_nonneg) hb hlim
  let e : X ≃ₜ Y :=
    { toFun := fun x => g (P x) + ι x
      invFun := fun z => ι.symm (z - g (U z))
      left_inv := fun x => hinj (sol_of_fix ι P g (hU (g (P x) + ι x)))
      right_inv := fun z => sol_of_fix ι P g (hU z)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.isHomeomorph

end Sum499078

theorem OMA.solution : type_of% @OMA.S_mo_499078_c2.main := by
  intro X Y _ _ _ _ _ _ _ ι P g hfin hg
  exact ⟨Sum499078.inj_iff ι P g, Sum499078.surj_iff ι P g, Sum499078.homeo ι P g hfin hg⟩
