import OMAStatements.S_mo_318938_c2

open MeasureTheory Module Representation OMA.S_mo_318938_c2

namespace CompactCharacter

variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]

private theorem hom_cont {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : CoeffContinuous ρ) (hσ : CoeffContinuous σ) :
    CoeffContinuous (ρ.linHom σ) := by
  intro L
  let B : End ℂ V →ₗ[ℂ] End ℂ W →ₗ[ℂ] End ℂ (V →ₗ[ℂ] W) :=
    { toFun := fun a =>
        { toFun := fun b =>
            { toFun := fun f => b ∘ₗ f ∘ₗ a
              map_add' := by intros; simp [LinearMap.add_comp, LinearMap.comp_add]
              map_smul' := by intros; simp [LinearMap.smul_comp, LinearMap.comp_smul] }
          map_add' := by intros; ext; simp
          map_smul' := by intros; ext; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let e := finBasis ℂ (End ℂ V)
  have eq : (fun g => L ((ρ.linHom σ) g)) =
      fun g => ∑ i, e.repr (ρ g⁻¹) i * L (B (e i) (σ g)) := by
    funext g
    change L (B (ρ g⁻¹) (σ g)) = _
    conv_lhs => rw [← e.sum_repr (ρ g⁻¹)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [eq]
  exact continuous_finsetSum _ fun i _ =>
    ((hρ (e.coord i)).comp continuous_inv).mul (hσ (L.comp (B (e i))))

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [Measure.IsHaarMeasure dg] [IsProbabilityMeasure dg]

-- Integrate the representation in its double dual, so no choice of norm is needed.
private theorem mean_trace {ρ : Representation ℂ G V} (hc : CoeffContinuous ρ) :
    (∫ g, ρ.character g ∂dg) = (finrank ℂ ρ.invariants : ℂ) := by
  have hi (L : Dual ℂ (End ℂ V)) : Integrable (fun g => L (ρ g)) dg :=
    (hc L).integrable_of_hasCompactSupport (.of_compactSpace _)
  let m : Dual ℂ (Dual ℂ (End ℂ V)) :=
    { toFun := fun L => ∫ g, L (ρ g) ∂dg
      map_add' := fun L K => by simpa using integral_add (hi L) (hi K)
      map_smul' := fun c L => by simp [integral_const_mul] }
  let P := (evalEquiv ℂ (End ℂ V)).symm m
  have avg (L : Dual ℂ (End ℂ V)) : L P = ∫ g, L (ρ g) ∂dg :=
    apply_evalEquiv_symm_apply ℂ _ L m
  have inv (h : G) : ρ h * P = P := by
    apply (evalEquiv ℂ (End ℂ V)).injective
    apply LinearMap.ext
    intro L
    change (L.comp (LinearMap.mulLeft ℂ (ρ h))) P = L P
    rw [avg, avg]
    simpa only [map_mul, LinearMap.comp_apply, LinearMap.mulLeft_apply] using
      (integral_mul_left_eq_self (μ := dg) (fun g => L (ρ g)) h)
  have proj : LinearMap.IsProj ρ.invariants P := by
    constructor
    · intro v h
      exact DFunLike.congr_fun (inv h) v
    · intro v hv
      apply (evalEquiv ℂ V).injective
      apply LinearMap.ext
      intro L
      let E : End ℂ V →ₗ[ℂ] V :=
        { toFun := fun a => a v
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      change (L.comp E) P = L v
      rw [avg]
      change (∫ g, L (ρ g v) ∂dg) = L v
      simp [(mem_invariants ρ v).mp hv]
  exact (avg (LinearMap.trace ℂ V)).symm.trans proj.trace

end CompactCharacter

open CompactCharacter

theorem OMA.solution : type_of% @OMA.S_mo_318938_c2.main := by
  classical
  intro G _ _ _ _ _ _ _ dg _ _ ι V _ _ _ _ π _ hc sep _ w _
  have orth (i j : ι) :
      (∫ g, (π i).character g⁻¹ * (π j).character g ∂dg) =
        if i = j then (1 : ℂ) else 0 := by
    simp_rw [← Representation.char_linHom]
    rw [mean_trace dg (hom_cont (hc i) (hc j)),
      (invariantsEquivIntertwiningMap (π i) (π j)).finrank_eq]
    by_cases h : i = j
    · subst j
      simp
    · let : IsEmpty (Representation.Equiv (π i) (π j)) :=
        ⟨fun e => h (sep i j ⟨e⟩)⟩
      simp [h, finrank_eq_zero_of_subsingleton]
  have atom (j : ι) : HasSum (fun i => (w i : ℂ) *
      (∫ g, (π i).character g⁻¹ * (π j).character g ∂dg)) (w j : ℂ) := by
    simp_rw [orth]
    convert hasSum_ite_eq j (w j : ℂ) using 1
    funext i
    by_cases h : i = j <;> simp [h]
  constructor
  · constructor
    · intro hinv j
      have eq := (atom j).unique (hinv _ (Submodule.subset_span ⟨j, rfl⟩))
      rw [char_one] at eq
      exact_mod_cast eq
    · intro hw f hf
      have cc (i : ι) : Continuous (π i).character := hc i (LinearMap.trace ℂ (V i))
      have hi (i : ι) {u : G → ℂ} (hu : Continuous u) :
          Integrable (fun g => (π i).character g⁻¹ * u g) dg :=
        (((cc i).comp continuous_inv).mul hu).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      suffices Continuous f ∧ HasSum (fun i => (w i : ℂ) *
          (∫ g, (π i).character g⁻¹ * f g ∂dg)) (f 1) from this.2
      induction hf using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨j, rfl⟩ := hu
        refine ⟨cc j, ?_⟩
        have e : (π j).character 1 = (w j : ℂ) := by simp [hw]
        simpa only [e] using atom j
      | zero => exact ⟨continuous_zero, by simp⟩
      | add u v _ _ ihu ihv =>
        refine ⟨ihu.1.add ihv.1, ?_⟩
        simp only [Pi.add_apply, mul_add, integral_add (hi _ ihu.1) (hi _ ihv.1)]
        exact ihu.2.add ihv.2
      | smul a u _ ihu =>
        refine ⟨continuous_const.smul ihu.1, ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul]
        exact ihu.2.mul_left a
  · intro hw i
    rw [hw]
    have hp : 0 < finrank ℂ (V i) := finrank_pos
    constructor
    · intro he
      have h : (1 : ℝ) ≤ (finrank ℂ (V i) : ℝ) := by exact_mod_cast hp
      have h' := inv_le_one_of_one_le₀ h
      rw [← he] at h'
      exact_mod_cast le_antisymm h' h
    · intro he
      simp [he]
