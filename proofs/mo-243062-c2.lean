import OMAStatements.S_mo_243062_c2

open MeasureTheory ProbabilityTheory Finset Preorder OMA.S_mo_243062_c2
open scoped ENNReal

/-- The next-step mass is constant on the past event once the initial
prefix is fixed. The trajectory law preserves that prefix almost surely. -/
private lemma stepLaw {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (u : (i : Iic 0) → X i) (b : ℕ)
    (D : Set ((i : Iic b) → X i)) (B : Set (X (b+1)))
    (hD : MeasurableSet D) (hB : MeasurableSet B)
    (f : ((i : Iic 0) → X i) → ℝ≥0∞) (hf : Measurable f)
    (h : ∀ x ∈ D, κ b x B = f (frestrictLe₂ (Nat.zero_le b) x)) :
    Kernel.traj κ 0 u (frestrictLe b ⁻¹' D ∩ {x | x (b+1) ∈ B}) =
      Kernel.traj κ 0 u (frestrictLe b ⁻¹' D) * f u := by
  have he := Kernel.partialTraj_compProd_eq_map_traj (κ := κ) (x₀ := u) (Nat.zero_le b)
  rw [← Kernel.traj_map_frestrictLe_apply] at he
  have e := congrArg (fun μ => Measure.toOuterMeasure μ (D ×ˢ B)) he.symm
  change (Measure.map _ _) (D ×ˢ B) = (Measure.compProd _ _) (D ×ˢ B) at e
  rw [Measure.map_apply ((measurable_frestrictLe b).prodMk (measurable_pi_apply _)) (hD.prod hB),
    Measure.compProd_apply_prod hD hB] at e
  refine e.trans ?_
  rw [← Measure.map_apply (measurable_frestrictLe b) hD, mul_comm, ← setLIntegral_const]
  have ha : ∀ᵐ x ∂(Kernel.traj κ 0 u).map (frestrictLe b),
      f (frestrictLe₂ (Nat.zero_le b) x) = f u := by
    apply ae_of_ae_map (measurable_frestrictLe₂ (Nat.zero_le b)).aemeasurable
      (p := fun z => f z = f u)
    rw [Measure.map_map (measurable_frestrictLe₂ _) (measurable_frestrictLe b)]
    change ∀ᵐ z ∂(Kernel.traj κ 0 u).map (frestrictLe 0), f z = f u
    rw [← Kernel.map_apply _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe_of_le le_rfl, Kernel.deterministic_apply,
      ae_dirac_iff (measurableSet_eq_fun hf measurable_const)]
    rfl
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem hD] with x hx hxD
  exact (h x hxD).trans hx

namespace Walk
variable {V : Type} [MeasurableSpace V] {E : V → V → Prop}

/-- Store the environment at time zero and the walk at times one and later. -/
abbrev State (E : V → V → Prop) : ℕ → Type
  | 0 => Environment E
  | _ + 1 => V

instance (E : V → V → Prop) : (n : ℕ) → MeasurableSpace (State E n)
  | 0 => inferInstanceAs (MeasurableSpace (Environment E))
  | _ + 1 => inferInstanceAs (MeasurableSpace V)

abbrev Prefix (E : V → V → Prop) (n : ℕ) := (i : Iic n) → State E i

def seed (ω : Environment E) : Prefix E 0 :=
  fun ⟨i, hi⟩ => by
    have : i = 0 := Nat.eq_zero_of_le_zero (mem_Iic.mp hi)
    subst i
    exact ω

lemma seed_meas : Measurable (seed (E := E)) := by
  apply measurable_pi_lambda
  rintro ⟨i, hi⟩
  have : i = 0 := Nat.eq_zero_of_le_zero (mem_Iic.mp hi)
  subst i
  exact measurable_id

variable [Countable V] [MeasurableSingletonClass V]

lemma trans_meas : Measurable (fun p : Environment E × V => transition p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro v
  have h : Measurable (fun ω : Environment E => ω v) := measurable_pi_apply v
  have g : Measurable (fun ν : ProbabilityMeasure {k : V // E v k} =>
      (ν : Measure {k : V // E v k})) := measurable_subtype_coe
  exact (Measure.measurable_map Subtype.val measurable_subtype_coe).comp (g.comp h)

noncomputable def steps (E : V → V → Prop) (s : V) :
    (n : ℕ) → Kernel (Prefix E n) (State E (n+1))
  | 0 => Kernel.const _ (Measure.dirac s)
  | n+1 => {
    toFun := fun x => transition (x ⟨0, mem_Iic.mpr (Nat.zero_le _)⟩) (x ⟨n+1, mem_Iic.mpr le_rfl⟩)
    measurable' := by
      have h : Measurable (fun x : Prefix E (n+1) => x ⟨0, mem_Iic.mpr (Nat.zero_le _)⟩) :=
        measurable_pi_apply _
      have g : Measurable (fun x : Prefix E (n+1) => x ⟨n+1, mem_Iic.mpr le_rfl⟩) :=
        measurable_pi_apply _
      exact (trans_meas (E := E)).comp (h.prodMk g) }

instance (E : V → V → Prop) (s : V) : ∀ n, IsMarkovKernel (steps E s n)
  | 0 => by simp only [steps]; infer_instance
  | n+1 => by
    constructor
    intro x
    change IsProbabilityMeasure (transition (x ⟨0, mem_Iic.mpr (Nat.zero_le _)⟩) (x ⟨n+1, mem_Iic.mpr le_rfl⟩))
    unfold transition
    exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

end Walk

open Walk
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_243062_c2.main := by
  intro V mV cV dV E s P hP
  refine ⟨fun v => measurable_pi_apply v, fun ω v B hB =>
    Measure.map_apply measurable_subtype_coe hB, fun n => measurable_pi_apply n,
    fun n => (measurable_pi_apply n).comp measurable_snd, ?_⟩
  let T := Kernel.traj (X := State E) (steps E s) 0
  let drop : ((i : ℕ) → State E i) → ℕ → V := fun x n => x (n+1)
  have hd : Measurable drop := measurable_pi_lambda _ fun n => measurable_pi_apply (n+1)
  let Q := (T.map drop).comap seed seed_meas
  have hQ : IsMarkovKernel Q := by
    constructor
    intro ω
    unfold Q
    rw [Kernel.comap_apply, Kernel.map_apply _ hd]
    exact Measure.isProbabilityMeasure_map hd.aemeasurable
  have eq (ω : Environment E) (A : Set (ℕ → V)) (hA : MeasurableSet A) :
      Q ω A = T (seed ω) (drop ⁻¹' A) := by
    unfold Q
    rw [Kernel.comap_apply, Kernel.map_apply _ hd, Measure.map_apply hd hA]
  have mix (A : Set (ℕ → V)) (hA : MeasurableSet A) :
      (P.compProd Q).map Prod.snd A = ∫⁻ ω, Q ω A ∂P := by
    change (P.compProd Q).snd A = _
    rw [Measure.snd_compProd, Measure.bind_apply hA Q.measurable.aemeasurable]
  refine ⟨Q, hQ, ?_, ?_, mix, ?_⟩
  · intro ω
    refine (eq ω {x | x 0 = s} (measurableSet_eq_fun (show Measurable (fun x : ℕ → V => x 0) from measurable_pi_apply 0) measurable_const)).trans ?_
    have h1 : Measurable (fun x : (i : ℕ) → State E i => x (0+1)) :=
      measurable_pi_apply _
    change T (seed ω) ((fun x : (i : ℕ) → State E i => x (0+1)) ⁻¹' {s}) = 1
    rw [← Measure.map_apply h1 (measurableSet_singleton s),
      ← Kernel.map_apply _ h1]
    unfold T
    rw [Kernel.map_traj_succ_self]
    simp [steps]
  · intro ω n v C B hC hB hv
    let proj : Prefix E (n+1) → Fin (n+1) → V :=
      fun x i => x ⟨i.val+1, mem_Iic.mpr i.isLt⟩
    have hp : Measurable proj := measurable_pi_lambda _ fun i =>
      measurable_pi_apply (⟨i.val+1, mem_Iic.mpr i.isLt⟩ : Iic (n+1))
    have hc : MeasurableSet (past n ⁻¹' C) :=
      (measurable_pi_lambda _ fun i => measurable_pi_apply i.val) hC
    rw [eq ω (past n ⁻¹' C ∩ {x | x (n+1) ∈ B})
      (hc.inter ((measurable_pi_apply (n+1)) hB)), eq ω _ hc]
    let f : Prefix E 0 → ℝ≥0∞ := fun z =>
      transition (z ⟨0, mem_Iic.mpr le_rfl⟩) v B
    have hz : Measurable (fun z : Prefix E 0 => z ⟨0, mem_Iic.mpr le_rfl⟩) :=
      measurable_pi_apply _
    have hf : Measurable f := (Measure.measurable_coe hB).comp
      ((trans_meas (E := E)).comp (hz.prodMk (measurable_const (a := v))))
    refine stepLaw (X := State E) (steps E s) (seed ω) (n+1)
      (proj ⁻¹' C) B (hp hC) hB f hf ?_
    intro x hx
    have hvx := hv (proj x) hx
    unfold f
    rw [← hvx]
    rfl
  · intro S mS μ hμ Y
    have iffY : Measurable Y ↔ ∀ v, Measurable (fun t => Y t v) :=
      ⟨fun h v => (measurable_pi_apply v).comp h, fun h => measurable_pi_lambda _ h⟩
    refine ⟨iffY, fun hy law => ⟨?_, ?_⟩⟩
    · intro v
      rw [← law, Measure.map_map (measurable_pi_apply v) (iffY.mpr hy)]
      rfl
    · intro A hA
      rw [mix A hA, ← law, lintegral_map (Q.measurable_coe hA) (iffY.mpr hy)]
