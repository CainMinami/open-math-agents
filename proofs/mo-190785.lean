import OMAStatements.S_mo_190785

noncomputable section

open OMA.S_mo_190785

namespace OMA.FaceColimit
universe u v

/- First the positive result. Passing to the compact-open path space
lets us descend along a quotient without any finiteness hypothesis. -/
theorem criterion (J : Type u) (K : J → Type v) [∀ j, TopologicalSpace (K j)]
    (R : Sigma K → Sigma K → Prop) :
    ContractibleSpace (Quot R) ↔ Compatible K R := by
  rw [contractible_iff_id_nullhomotopic]
  constructor
  · rintro ⟨c, ⟨H⟩⟩
    let g : C(Quot R, C(unitInterval, Quot R)) :=
      ContinuousMap.curry ⟨fun p => H (p.2, p.1), H.continuous.comp continuous_swap⟩
    refine ⟨c, fun j => g.comp ⟨fun x => Quot.mk R ⟨j,x⟩,
      continuous_quot_mk.comp continuous_sigmaMk⟩, ?_, ?_, ?_⟩
    · exact fun j x => H.apply_zero (Quot.mk R ⟨j,x⟩)
    · exact fun j x => H.apply_one (Quot.mk R ⟨j,x⟩)
    · intro x y h t
      exact congrArg (fun z => g z t) (Quot.sound h)
  · rintro ⟨c, h, h0, h1, hr⟩
    let f : Sigma K → C(unitInterval, Quot R) := fun x => h x.1 x.2
    have hf : Continuous f := continuous_sigma fun j => (h j).continuous
    have same : ∀ x y, R x y → f x = f y := fun x y a => ContinuousMap.ext (hr x y a)
    let g : C(Quot R, C(unitInterval, Quot R)) :=
      ⟨Quot.lift f same, continuous_quot_lift same hf⟩
    refine ⟨c, ⟨⟨⟨fun z => g z.2 z.1,
      (ContinuousMap.continuous_uncurry_of_continuous g).comp continuous_swap⟩, ?_, ?_⟩⟩⟩
    · intro q
      induction q using Quot.inductionOn with
      | _ x => exact h0 x.1 x.2
    · intro q
      induction q using Quot.inductionOn with
      | _ x => exact h1 x.1 x.2

/- An interval with its endpoints identified cannot contract if we
can read off its parameter modulo one on the whole quotient. -/
theorem detects {Z : Type u} [TopologicalSpace Z] (γ : C(unitInterval, Z))
    (e : γ 0 = γ 1) (f : C(Z, AddCircle (1 : ℝ)))
    (h : ∀ t, f (γ t) = ((t : ℝ) : AddCircle (1 : ℝ))) :
    ¬ ContractibleSpace Z := by
  intro hz
  let p : Path (γ 0) (γ 0) := ⟨γ, rfl, e.symm⟩
  have ht := (SimplyConnectedSpace.paths_homotopic p (Path.refl _)).map f
  let l : C(unitInterval, ℝ) := ⟨fun t => t.val, continuous_subtype_val⟩
  let k : C(unitInterval, ℝ) := ContinuousMap.const _ 0
  let q : C(ℝ, AddCircle (1 : ℝ)) :=
    ⟨_, (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩
  have hγ : (p.map f.continuous).toContinuousMap = q.comp l := ContinuousMap.ext h
  have hc : ((Path.refl (γ 0)).map f.continuous).toContinuousMap = q.comp k :=
    ContinuousMap.ext fun _ => h 0
  change ((p.map f.continuous).toContinuousMap).HomotopicRel
    ((Path.refl (γ 0)).map f.continuous).toContinuousMap {0,1} at ht
  rw [hγ, hc] at ht
  obtain ⟨F⟩ := ((AddCircle.isCoveringMap_coe (1 : ℝ)).homotopicRel_iff_comp
    (f₀ := l) (f₁ := k) (S := {0,1}) ⟨0, Or.inl rfl, rfl⟩).mpr ht
  have hx : (1 : ℝ) = 0 :=
    (F.eq_fst 0 (x := 1) (Or.inr rfl)).symm.trans (F.eq_snd 0 (Or.inr rfl))
  exact one_ne_zero hx

variable {X : Type u} [PartialOrder X] {p : X}

lemma identify (a : Chains p → Chains p → unitInterval) {s t : Chains p}
    (h : Face s t) :
    Quot.mk (Attach a) ⟨s,a s t⟩ = Quot.mk (Attach a) ⟨t,0⟩ :=
  Quot.sound (show Attach a _ _ from ⟨s,t,h,rfl,rfl⟩)

/- Use the same mod-one function on every summand. Its descent only
needs the vertex condition, even far away from the diamond. -/
lemma obstruction (a : Chains p → Chains p → unitInterval)
    (ha : ∀ s t, a s t = 0 ∨ a s t = 1)
    (s : Chains p) (h : Quot.mk (Attach a) ⟨s,0⟩ = Quot.mk (Attach a) ⟨s,1⟩) :
    ¬ ContractibleSpace (Quot (Attach a)) := by
  let γ : C(unitInterval, Quot (Attach a)) :=
    ⟨fun t => Quot.mk (Attach a) ⟨s,t⟩, continuous_quot_mk.comp continuous_sigmaMk⟩
  let g : Pieces p → AddCircle (1 : ℝ) := fun x => ((x.2 : ℝ) : AddCircle (1 : ℝ))
  have cg : Continuous g := continuous_sigma fun _ =>
    (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.comp continuous_subtype_val
  have hg : ∀ x y, Attach a x y → g x = g y := by
    rintro _ _ ⟨u,v,_,rfl,rfl⟩
    dsimp only [g]
    rcases ha u v with h0 | h1
    · rw [h0]
    · rw [h1]
      exact (AddCircle.coe_period (1 : ℝ)).trans (AddCircle.coe_zero _).symm
  exact detects γ h ⟨Quot.lift g hg, continuous_quot_lift hg cg⟩ (fun _ => rfl)

lemma diamond (a b : X) (ha : p < a) (hab : a < b) :
    ∃ (f : Chains p → Chains p → unitInterval),
      (∀ s t, f s t = 0 ∨ f s t = 1) ∧ ¬ ContractibleSpace (Quot (Attach f)) := by
  classical
  let r : Chains p := ⟨∅, by simp⟩
  let u : Chains p := ⟨{a}, by simp [ha]⟩
  let v : Chains p := ⟨{b}, by simp [ha.trans hab]⟩
  let s : Chains p := ⟨{a,b}, by simp [ha, ha.trans hab, hab.le]⟩
  have hu : Face s u := by
    refine ⟨b, by simp [s], ?_⟩
    intro y
    simp only [u, s, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => ⟨Or.inl h, h ▸ hab.ne⟩,
      fun h => h.1.resolve_right h.2⟩
  have hv : Face s v := by
    refine ⟨a, by simp [s], ?_⟩
    intro y
    simp only [v, s, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => ⟨Or.inr h, h ▸ hab.ne'⟩,
      fun h => h.1.resolve_left h.2⟩
  have hru : Face u r := ⟨a, by simp [u], fun y => by simp [u,r]⟩
  have hrv : Face v r := ⟨b, by simp [v], fun y => by simp [v,r]⟩
  let f : Chains p → Chains p → unitInterval := fun _ t => if b ∈ t.val then 1 else 0
  have hf (s t) : f s t = 0 ∨ f s t = 1 := by unfold f; split <;> simp
  refine ⟨f, hf, obstruction f hf s ?_⟩
  have i₁ := identify f hu
  have i₂ := identify f hru
  have i₃ := identify f hrv
  have i₄ := identify f hv
  rw [show f s u = 0 by simp [f,u,hab.ne']] at i₁
  rw [show f u r = 0 by simp [f,r]] at i₂
  rw [show f v r = 0 by simp [f,r]] at i₃
  rw [show f s v = 1 by simp [f,v]] at i₄
  exact i₁.trans (i₂.trans (i₃.symm.trans i₄.symm))

end OMA.FaceColimit

theorem OMA.solution : type_of% @OMA.S_mo_190785.main := by
  refine ⟨?_, OMA.FaceColimit.criterion⟩
  intro X inst p a b ha hab
  obtain ⟨f, hf, h⟩ := OMA.FaceColimit.diamond a b ha hab
  exact ⟨f, hf, (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace
    ⟨0, le_rfl, zero_le_one⟩, fun _ _ _ => ⟨inferInstance, inferInstance⟩, h⟩

end
