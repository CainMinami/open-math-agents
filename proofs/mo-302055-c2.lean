import OMAStatements.S_mo_302055_c2

open OMA.S_mo_302055_c2 MeasureTheory
open scoped Manifold ContDiff CompactlySupported ZeroAtInfty

noncomputable section
namespace Counterexample

abbrev Z := Fin 0 → ℝ

local instance : MulAction Unit ℕ where
  smul _ n := n
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma noncompact : ¬ CompactSpace (Quotient (MulAction.orbitRel Unit ℕ)) := by
  intro h
  let f : Quotient (MulAction.orbitRel Unit ℕ) → ℕ :=
    Quotient.lift id (by
      intro a b hab
      obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp hab
      exact hg.symm)
  have hc : Continuous f := continuous_quot_lift _ continuous_of_discreteTopology
  have hs : Function.Surjective f := fun n => ⟨Quotient.mk _ n, rfl⟩
  have hk := isCompact_range hc
  rw [hs.range_eq] at hk
  exact Set.infinite_univ hk.finite_of_discrete

local instance : (Measure.dirac ()).IsHaarMeasure := by
  let : (Measure.dirac ()).IsMulLeftInvariant :=
    ⟨fun g => by
      have e : (g * ·) = (id : Unit → Unit) := funext fun _ => Subsingleton.elim _ _
      rw [e, Measure.map_id]⟩
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ
    isCompact_univ (by simp) (by simp) (by simp)

def delta : C₀(ℕ, ℂ) where
  toFun n := if n = 0 then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply HasCompactSupport.is_zero_at_infty
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_singleton (x := 0))
    intro n hn
    by_contra h
    exact hn (if_neg h)

abbrev μ := Measure.dirac ()
def P (n : ℕ) : Operator μ := if n = 0 then 1 else 0

lemma member : InCrossedProduct μ P := by
  constructor
  · exact ⟨‖(1 : Operator μ)‖, fun n => by unfold P; split <;> simp⟩
  intro ε hε
  let F : C_c(Unit, C₀(ℕ, ℂ)) :=
    ⟨⟨fun _ => delta, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  refine ⟨F, P, ?_, fun n => by simpa using hε.le⟩
  intro n ξ
  filter_upwards [Lp.coeFn_zero ℂ 2 μ] with s hs
  change (P n ξ) s = ∫ g : Unit, (if n = 0 then (1 : ℂ) else 0) * ξ (g⁻¹ * s) ∂Measure.dirac ()
  rw [integral_dirac]
  have e : (() : Unit)⁻¹ * s = s := Subsingleton.elim _ _
  rw [e]
  by_cases h : n = 0
  · simp [P,h]
  · simp [P,h]

lemma ne : P ≠ 0 := by
  intro h
  have hm : MemLp (fun _ : Unit => (1 : ℂ)) 2 μ := memLp_const _
  let ξ := hm.toLp _
  have hz : ξ = 0 := by
    have hx := congrArg (fun T : ℕ → Operator μ => T 0 ξ) h
    simpa [P] using hx
  have he : (fun _ : Unit => (1 : ℂ)) =ᵐ[μ] 0 := by
    refine hm.coeFn_toLp.symm.trans ?_
    change ⇑ξ =ᵐ[μ] 0
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  simp [μ, Filter.EventuallyEq] at he


theorem refutation : ¬ (type_of% @OMA.S_mo_302055_c2.main) := by
  intro h
  letI : ChartedSpace Z Unit := ChartedSpace.ofDiscreteTopology
  letI : ChartedSpace Z ℕ := ChartedSpace.ofDiscreteTopology
  let : LieGroup 𝓘(ℝ, Z) ∞ Unit :=
    { toIsManifold := IsManifold.of_discreteTopology _
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  let : IsManifold 𝓘(ℝ, Z) ∞ ℕ := IsManifold.of_discreteTopology _
  let : ContinuousConstSMul Unit ℕ := ⟨fun _ => continuous_of_discreteTopology⟩
  let : ProperSMul Unit ℕ := properlyDiscontinuousSMul_iff_properSMul.mp
    ⟨fun _ _ => Set.toFinite _⟩
  apply ne
  apply h Z Z Unit ℕ contMDiff_of_discreteTopology noncompact μ P member
  · funext n
    simp only [Pi.mul_apply, P]
    split <;> simp
  · funext n
    simp only [Pi.star_apply, P]
    split <;> simp

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302055_c2.main) :=
  Counterexample.refutation
