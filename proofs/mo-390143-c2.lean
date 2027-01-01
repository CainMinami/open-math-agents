import OMAStatements.S_mo_390143_c2

namespace OMA.S_mo_390143_c2

variable {B E F : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]
  {p : E → B}

private theorem liftReduction {G K : TG} {ρ : G.T →* (F ≃ₜ F)}
    {σ : K.T →* (F ≃ₜ F)} (h : Reduces p G ρ)
    (f : G.T →ₜ* K.T) (hf : ∀ x, σ (f x) = ρ x) : Reduces p K σ := by
  obtain ⟨a,t,ht,hc,ha⟩ := h
  refine ⟨a, fun i j x => f (t i j x), fun i j => f.continuous.comp (ht i j), ?_, ?_⟩
  · intro i j k b hi hj hk
    rw [← map_mul, hc i j k b hi hj hk]
  · intro i j x hi hj
    rw [hf]
    exact ha i j x hi hj

private def twice (s : Symmetry p F) : Symmetry p F where
  G := ⟨s.G.T × s.G.T⟩
  act := s.act.comp (MonoidHom.fst _ _)
  joint := s.joint.comp ((continuous_fst.fst).prodMk continuous_snd)
  reduction := liftReduction s.reduction
    ((ContinuousMonoidHom.id s.G.T).prod (ContinuousMonoidHom.id s.G.T)) (fun _ => rfl)

private theorem cone_one {X : TG} {q : ∀ s : Symmetry p F, X.T →ₜ* s.G.T}
    (hq : (allDiagram p F).Cone X q) (s : Symmetry p F) (x : X.T) :
    q s x = 1 := by
  let d := ContinuousMonoidHom.id s.G.T
  have h := (hq s (twice s) (d.prod d) (fun _ => rfl) x).trans
    (hq s (twice s) (d.prod (1 : s.G.T →ₜ* s.G.T)) (fun _ => rfl) x).symm
  exact congrArg (fun z : s.G.T × s.G.T => z.2) h

private theorem all_iff (p : E → B) (F : Type) [TopologicalSpace F] (G : TG) :
    (allDiagram p F).Limit G ↔ Subsingleton G.T := by
  constructor
  · rintro ⟨l,hl,u⟩
    have he : ContinuousMonoidHom.id G.T = (1 : G.T →ₜ* G.T) :=
      (u G l hl).unique (fun _ _ => rfl)
        (fun i x => (map_one (l i)).trans (cone_one hl i x).symm)
    have h (x : G.T) : x = 1 := DFunLike.congr_fun he x
    exact ⟨fun x y => (h x).trans (h y).symm⟩
  · intro h
    refine ⟨fun _ => 1, fun _ _ f _ _ => map_one f, ?_⟩
    intro X q hq
    exact ⟨1, fun i x => (cone_one hq i x).symm,
      fun _ _ => ContinuousMonoidHom.ext fun _ => h.elim _ _⟩

private theorem limit_iso {D : Diagram} {L : TG} (hL : D.Limit L) (G : TG) :
    D.Limit G ↔ Nonempty (G.T ≃ₜ* L.T) := by
  obtain ⟨l,hl,ul⟩ := hL
  constructor
  · rintro ⟨g,hg,ug⟩
    obtain ⟨f,hf,_⟩ := ul G g hg
    obtain ⟨r,hr,_⟩ := ug L l hl
    have h₁ : r.comp f = ContinuousMonoidHom.id G.T :=
      (ug G g hg).unique (fun i x => (hr i (f x)).trans (hf i x)) (fun _ _ => rfl)
    have h₂ : f.comp r = ContinuousMonoidHom.id L.T :=
      (ul L l hl).unique (fun i x => (hf i (r x)).trans (hr i x)) (fun _ _ => rfl)
    exact ⟨{ toFun := f, invFun := r, map_mul' := map_mul f
             left_inv := fun x => DFunLike.congr_fun h₁ x
             right_inv := fun x => DFunLike.congr_fun h₂ x
             continuous_toFun := f.continuous, continuous_invFun := r.continuous }⟩
  · rintro ⟨e⟩
    let f : G.T →ₜ* L.T := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
    let r : L.T →ₜ* G.T := ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩
    refine ⟨fun i => (l i).comp f, fun i j a ha x => hl i j a ha (e x), ?_⟩
    intro X q hq
    obtain ⟨u,hu,un⟩ := ul X q hq
    refine ⟨r.comp u, ?_, ?_⟩
    · intro i x
      change l i (e (e.symm (u x))) = q i x
      rw [e.apply_symm_apply, hu]
    · intro v hv
      have he := un (f.comp v) hv
      apply ContinuousMonoidHom.ext
      intro x
      change v x = e.symm (u x)
      rw [← he]
      exact (e.symm_apply_apply (v x)).symm

private theorem sub_limit (A : TG) (e : A.T ≃* (F ≃ₜ F))
    (joint : Continuous (fun z : A.T × F => e z.1 z.2))
    (bundle : Reduces p A e.toMonoidHom) :
    (subDiagram p A e).Limit (subTG (sInf (reductions p A e))) := by
  let K := sInf (reductions p A e)
  let T : Subgroup A.T := ⊤
  let up : A.T →ₜ* T :=
    ⟨(MonoidHom.id A.T).codRestrict T (fun _ => Subgroup.mem_top _),
      continuous_id.subtype_mk _⟩
  have ht : T ∈ reductions p A e := by
    refine ⟨?_, liftReduction bundle up (fun _ => rfl)⟩
    exact joint.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let topObj : SubSym p A e := ⟨T, ht⟩
  let l : ∀ s : SubSym p A e, K →ₜ* s.H := fun s =>
    ⟨Subgroup.inclusion (show K ≤ s.H from sInf_le s.valid),
      continuous_subtype_val.subtype_mk _⟩
  refine ⟨l, ?_, ?_⟩
  · intro i j f hf x
    exact Subtype.ext (hf (l i x))
  intro X q hq
  let v : X.T →ₜ* T := q topObj
  have hv (s : SubSym p A e) (x : X.T) : s.H.subtype (q s x) = (v x).val := by
    let inc : s.H →ₜ* T :=
      ⟨Subgroup.inclusion (show s.H ≤ T from le_top), continuous_subtype_val.subtype_mk _⟩
    exact congrArg (fun y : T => y.val) (hq s topObj inc (fun _ => rfl) x)
  have hm (x : X.T) : (v x).val ∈ K := by
    apply Subgroup.mem_sInf.mpr
    intro H hH
    rw [← hv ⟨H,hH⟩ x]
    exact (show H from q (⟨H,hH⟩ : SubSym p A e) x).property
  let u : X.T →ₜ* K :=
    ⟨(T.subtype.comp v.toMonoidHom).codRestrict K hm,
      (continuous_subtype_val.comp v.continuous).subtype_mk hm⟩
  refine ⟨u, fun i x => Subtype.ext (hv i x).symm, ?_⟩
  intro w hw
  apply ContinuousMonoidHom.ext
  intro x
  exact Subtype.ext (congrArg (fun y : T => y.val) (hw topObj x))

end OMA.S_mo_390143_c2

open OMA.S_mo_390143_c2

theorem OMA.solution : type_of% @OMA.S_mo_390143_c2.main := by
  intro B E F _ _ _ p A e joint bundle G
  have hs := sub_limit A e joint bundle
  exact ⟨(all_iff p F trivialTG).mpr (inferInstanceAs (Subsingleton Unit)),
    hs, all_iff p F G, limit_iso hs G⟩
