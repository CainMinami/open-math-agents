import OMAStatements.S_mo_67553_c2
open OMA.S_mo_67553_c2 MeasureTheory Filter Topology


theorem OMA.solution : type_of% @OMA.S_mo_67553_c2.main := by
  suffices H : ∀ (X : Type) (T : (X → ℝ) → ℝ → Prop), LinearGraph T →
      ∀ (f g : X → ℝ) (a b p q k : ℝ),
      T (fun x => f x - a) p → T (fun x => g x - b) q →
      (T (fun x => (f x - a) * (g x - b)) k ↔
       T (fun x => f x * g x - a * b) (k + a * q + b * p)) by
    refine ⟨H, ?_, ?_⟩
    · intro f g x p q hf hg
      let D := fun (u : ℝ → ℝ) (r : ℝ) => HasDerivAt u r x
      have lin : LinearGraph D := by
        intro u v r s hu hv c
        exact HasDerivAt.add hu (HasDerivAt.const_mul c hv)
      have mixed : HasDerivAt (fun y => (f y - f x) * (g y - g x)) 0 x := by
        rw [hasDerivAt_iff_tendsto_slope]
        have h := (hasDerivAt_iff_tendsto_slope.mp hf).mul
          ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
            (tendsto_const_nhds (x := g x)))
        simp only [sub_self, mul_zero] at h
        convert h using 1
        funext y
        simp [slope_def_field, div_eq_mul_inv]
        ring
      have d : HasDerivAt (fun y => f y * g y - f x * g x)
          (0 + f x * q + g x * p) x :=
        (H ℝ D lin f g (f x) (g x) p q 0 (hf.sub_const _) (hg.sub_const _)).mp mixed
      simpa using d.add_const (f x * g x)
    · intro X m μ prob f g hf hg hfg
      let E := fun (u : X → ℝ) (r : ℝ) => Integrable u μ ∧ (∫ x, u x ∂μ) = r
      have lin : LinearGraph E := by
        intro u v r s hu hv c
        refine ⟨hu.1.add (hv.1.const_mul c), ?_⟩
        rw [integral_add hu.1 (hv.1.const_mul c), integral_const_mul, hu.2, hv.2]
      have center (u : X → ℝ) (hu : Integrable u μ) (a : ℝ) :
          E (fun x => u x - a) ((∫ x, u x ∂μ) - a) := by
        refine ⟨hu.sub (integrable_const a), ?_⟩
        rw [integral_sub hu (integrable_const a)]
        simp
      let a := ∫ x, f x ∂μ
      let b := ∫ x, g x ∂μ
      have ef : E (fun x => f x - a) 0 := by simpa [a] using center f hf a
      have eg : E (fun x => g x - b) 0 := by simpa [b] using center g hg b
      apply ((H X E lin f g a b 0 0 ((∫ x, f x * g x ∂μ) - a * b) ef eg).mpr ?_).2
      simpa using center _ hfg (a * b)
  intro X T lin f g a b p q k hf hg
  constructor
  · intro h
    convert lin (lin h hg a) hf b using 1
    funext x
    ring
  · intro h
    convert lin (lin h hf (-b)) hg (-a) using 1
    · funext x
      ring
    · ring
