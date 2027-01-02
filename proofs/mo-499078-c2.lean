import OMAStatements.S_mo_499078_c2

open OMA.S_mo_499078_c2

theorem OMA.solution : type_of% @OMA.S_mo_499078_c2.main := by
  classical
  intro X Y _ _ _ _ _ _ _ ι P g hfin hg
  let R := LinearMap.range (P : X →ₗ[ℝ] X)
  let p (x : X) : R := ⟨P x, LinearMap.mem_range_self (P : X →ₗ[ℝ] X) x⟩
  let F (x : X) := g (P x) + ι x
  let A (z : Y) (u : R) := ι.symm (z - g (u : X))
  have fiber (x : X) (z : Y) : F x = z ↔ x = A z (p x) := by
    change g (P x) + ι x = z ↔ x = ι.symm (z - g (P x))
    rw [ι.eq_symm_apply]
    constructor <;> intro h <;> rw [add_comm (g (P x)), ← eq_sub_iff_add_eq] at * <;> exact h
  have fixed (z : Y) (u : R) (hu : testMap ι P g z u = u) :
      p (A z u) = u := hu
  have target (z : Y) (u : R) (hu : testMap ι P g z u = u) : F (A z u) = z :=
    (fiber _ _).2 (by rw [fixed z u hu])
  have inj : Function.Injective F ↔
      ∀ z u v, testMap ι P g z u = u → testMap ι P g z v = v → u = v := by
    constructor
    · intro h z u v hu hv
      have e := h ((target z u hu).trans (target z v hv).symm)
      exact (fixed z u hu).symm.trans ((congrArg p e).trans (fixed z v hv))
    · intro h x y e
      have hx := (fiber x (F y)).1 e
      have hy := (fiber y (F y)).1 rfl
      have hu : testMap ι P g (F y) (p x) = p x := (congrArg p hx).symm
      have hv : testMap ι P g (F y) (p y) = p y := (congrArg p hy).symm
      exact hx.trans ((congrArg (A (F y)) (h _ _ _ hu hv)).trans hy.symm)
  have surj : Function.Surjective F ↔ ∀ z, ∃ u, testMap ι P g z u = u := by
    constructor
    · intro h z
      obtain ⟨x, hx⟩ := h z
      exact ⟨p x, (congrArg p ((fiber x z).1 hx)).symm⟩
    · intro h z
      obtain ⟨u, hu⟩ := h z
      exact ⟨A z u, target z u hu⟩
  refine ⟨inj, surj, ?_⟩
  intro K hK hLip
  letI : FiniteDimensional ℝ R := hfin
  letI : CompleteSpace R := FiniteDimensional.complete ℝ R
  have contract (z : Y) : ContractingWith K (testMap ι P g z) := ⟨hK, hLip z⟩
  let u (z : Y) : R := (contract z).fixedPoint
  have hu (z : Y) : testMap ι P g z (u z) = u z :=
    (contract z).fixedPoint_isFixedPt
  have hdist (z w : Y) :
      (1 - (K : ℝ)) * dist (u z) (u w) ≤ dist (testMap ι P g z (u w)) (u w) := by
    have h₁ := dist_triangle (u z) (testMap ι P g z (u w)) (u w)
    have h₂ := (hLip z).dist_le_mul (u z) (u w)
    rw [hu z] at h₂
    linarith
  have hpos : 0 < 1 - (K : ℝ) := sub_pos.mpr (by exact_mod_cast hK)
  have hA : Continuous (fun q : Y × R => A q.1 q.2) :=
    ι.symm.continuous.comp (continuous_fst.sub (hg.comp (continuous_subtype_val.comp continuous_snd)))
  have hcontu : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro w
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hf : Continuous (fun z => testMap ι P g z (u w)) := by
      apply Continuous.subtype_mk
      exact P.continuous.comp (hA.comp (continuous_id.prodMk continuous_const))
    have ht := Metric.tendsto_nhds.mp (hf.continuousAt (x := w))
      ((1 - (K : ℝ)) * ε) (mul_pos hpos hε)
    dsimp only at ht
    rw [hu w] at ht
    filter_upwards [ht] with z hz
    exact lt_of_mul_lt_mul_left ((hdist z w).trans_lt hz) hpos.le
  have hF : Continuous F := (hg.comp P.continuous).add ι.continuous
  have hinv : Continuous (fun z => A z (u z)) := hA.comp (continuous_id.prodMk hcontu)
  let e : X ≃ₜ Y :=
    { toFun := F
      invFun := fun z => A z (u z)
      left_inv := by
        intro x
        apply inj.mpr (fun z a b ha hb => (contract z).fixedPoint_unique' ha hb)
        exact target (F x) (u (F x)) (hu (F x))
      right_inv := fun z => target z (u z) (hu z)
      continuous_toFun := hF
      continuous_invFun := hinv }
  exact e.isHomeomorph
