import OMAStatements.S_mo_424671_c2

namespace OMA.S_mo_424671_c2
open CategoryTheory AlgebraicTopology
open scoped unitInterval
noncomputable section

variable {H G M EG EM BH BG BM : Type}
  [Group H] [Group G] [Group M]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M]
  [IsTopologicalGroup H] [IsTopologicalGroup G] [IsTopologicalGroup M]
  [TopologicalSpace EG] [TopologicalSpace EM] [TopologicalSpace BH]
  [TopologicalSpace BG] [TopologicalSpace BM]
  [MulAction G EG] [ContinuousSMul G EG] [MulAction M EM] [ContinuousSMul M EM]
  [MulAction M BH] [ContinuousSMul M BH]

variable (D : Model H G M EG EM BH BG BM)
variable (R : Type) [Ring R] (n : ℕ)

private theorem pull_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (A : ContinuousMap.Homotopy f g) :
    (cohom R n).map (TopCat.ofHom f) = (cohom R n).map (TopCat.ofHom g) :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) A
    (Opposite.op (AddCommGrpCat.of R)) n

private abbrev LoopAt := Path (D.u D.e) (D.u D.e)

private def Lifts (γ : LoopAt D) (m : M) :=
  ∃ l : Path D.e (m • D.e), ∀ t, D.u (l t) = γ t

private theorem hasLift (γ : LoopAt D) : ∃ m, Lifts D γ m := by
  obtain ⟨L, h₀, hL⟩ := D.liftSquare
    ⟨fun w => γ w.2, γ.continuous.comp continuous_snd⟩ (fun _ => γ.source)
  obtain ⟨d, hd, _⟩ := D.universalM.division
  let z : {w : EM × EM // D.u w.1 = D.u w.2} :=
    ⟨(L (0,1), D.e), (hL (0,1)).trans γ.target⟩
  exact ⟨d z, ⟨⟨fun t => L (0,t), by fun_prop⟩, h₀ 0, (hd z).symm⟩,
    fun t => hL (0,t)⟩

private theorem realize {γ : LoopAt D} {m : M} (h : Lifts D γ m) :
    Transport D γ (translate BH m⁻¹) := by
  obtain ⟨l, hl⟩ := h
  refine ⟨⟨fun w => D.j (l w.1, w.2), by fun_prop⟩, ?_, ?_, ?_⟩
  · intro z
    change D.j (l 0,z) = D.j (D.e,z)
    rw [l.source]
  · intro z
    change D.j (l 1,z) = D.j (D.e, m⁻¹ • z)
    rw [l.target, ← D.diagonal m D.e (m⁻¹ • z), smul_inv_smul]
  · intro w
    exact (D.projection _ _).trans (hl _)

private theorem along {γ : LoopAt D} {m : M} {T : C(BH,BH)}
    (h : Lifts D γ m) (ht : Transport D γ T) :
    (cohom R n).map (TopCat.ofHom T) =
      (cohom R n).map (TopCat.ofHom (translate BH m⁻¹)) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨A, h₀, h₁, hA⟩ := ht
  let c : C(I × BH, BH) :=
    ⟨fun w => D.coord ⟨(l w.1, A w), (hA w).trans (hl w.1).symm⟩, by fun_prop⟩
  have he (w : I × BH) : D.j (l w.1, c w) = A w :=
    D.right_inv ⟨(l w.1, A w), (hA w).trans (hl w.1).symm⟩
  have inj (y : EM) : Function.Injective (fun z => D.j (y,z)) := by
    intro a b hab
    have eq : (⟨(y, D.j (y,a)), D.projection y a⟩ :
        {w : EM × BG // D.p w.2 = D.u w.1}) =
        ⟨(y, D.j (y,b)), D.projection y b⟩ := Subtype.ext (Prod.ext rfl hab)
    exact (D.left_inv y a).symm.trans ((congrArg D.coord eq).trans (D.left_inv y b))
  symm
  apply pull_eq R n
  refine ⟨⟨fun w => m⁻¹ • c w, by fun_prop⟩, ?_, ?_⟩
  · intro z
    change m⁻¹ • c (0,z) = m⁻¹ • z
    apply congrArg (fun x : BH => m⁻¹ • x)
    apply inj D.e
    have h' := he (0,z)
    change D.j (l 0, c (0,z)) = A (0,z) at h'
    rw [l.source] at h'
    exact h'.trans (h₀ z)
  · intro z
    change m⁻¹ • c (1,z) = T z
    have h' := he (1,z)
    change D.j (l 1, c (1,z)) = A (1,z) at h'
    rw [l.target] at h'
    have hc : c (1,z) = m • T z :=
      inj (m • D.e) (h'.trans ((h₁ z).trans (D.diagonal m D.e (T z)).symm))
    rw [hc, inv_smul_smul]

private theorem homotopic {γ δ : LoopAt D} {T S : C(BH,BH)}
    (h : γ.Homotopic δ) (ht : Transport D γ T) (hs : Transport D δ S) :
    (cohom R n).map (TopCat.ofHom T) = (cohom R n).map (TopCat.ofHom S) := by
  obtain ⟨F⟩ := h
  obtain ⟨L, h₀, hL⟩ := D.liftSquare ⟨F, F.continuous⟩ F.source
  have hb (s : I) (z : BH) : D.p (D.j (L (s,1), z)) = D.u D.e :=
    (D.projection _ _).trans ((hL (s,1)).trans (F.target s))
  let c : C(I × BH, BH) :=
    ⟨fun w => D.coord ⟨(D.e, D.j (L (w.1,1), w.2)), hb w.1 w.2⟩, by fun_prop⟩
  let f (s : I) : C(BH, BH) := ⟨fun z => c (s,z), by fun_prop⟩
  have hf (s : I) : Transport D (F.eval s) (f s) := by
    refine ⟨⟨fun w => D.j (L (s,w.1), w.2), by fun_prop⟩, ?_, ?_, ?_⟩
    · intro z
      change D.j (L (s,0),z) = D.j (D.e,z)
      rw [h₀]
    · intro z
      exact (D.right_inv ⟨(D.e, D.j (L (s,1),z)), hb s z⟩).symm
    · intro w
      exact (D.projection _ _).trans (hL (s,w.1))
  obtain ⟨m, hm⟩ := hasLift D γ
  obtain ⟨k, hk⟩ := hasLift D δ
  have hzero := hf 0
  have hone := hf 1
  rw [F.eval_zero] at hzero
  rw [F.eval_one] at hone
  rw [along D R n hm ht, ← along D R n hm hzero, along D R n hk hs,
    ← along D R n hk hone]
  exact pull_eq R n ⟨c, fun _ => rfl, fun _ => rfl⟩

private abbrev cls (γ : LoopAt D) : FundamentalGroup BM (D.u D.e) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)

private theorem represented (a : FundamentalGroup BM (D.u D.e)) :
    ∃ γ : LoopAt D, cls D γ = a :=
  Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)

private theorem concatenate {γ δ : LoopAt D} {m k : M}
    (h : Lifts D γ m) (h' : Lifts D δ k) : Lifts D (γ.trans δ) (m * k) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨r, hr⟩ := h'
  let s : Path (m • D.e) (m • k • D.e) := r.map (continuous_const_smul m)
  refine ⟨(l.trans s).cast rfl (mul_smul m k D.e), ?_⟩
  intro t
  change D.u ((l.trans s) t) = (γ.trans δ) t
  rw [Path.trans_apply, Path.trans_apply]
  split
  · exact hl _
  · exact (D.universalM.invariant m (r _)).trans (hr _)

private def value (a : FundamentalGroup BM (D.u D.e)) :
    CategoryTheory.End ((cohom R n).obj (TopCat.of BH)) :=
  let γ := (represented D a).choose
  let m := (hasLift D γ).choose
  (cohom R n).map (TopCat.ofHom (translate BH m⁻¹))

private theorem value_eq {γ : LoopAt D} {T : C(BH,BH)}
    (ht : Transport D γ T) :
    value D R n (cls D γ) = (cohom R n).map (TopCat.ofHom T) := by
  let r := represented D (cls D γ)
  have h : r.choose.Homotopic γ := Path.Homotopic.Quotient.exact r.choose_spec
  exact homotopic D R n h (realize D (hasLift D r.choose).choose_spec) ht

private def action (D : Model H G M EG EM BH BG BM) (R : Type) [Ring R] (n : ℕ) :
    ActionType D R n where
  toFun := value D R n
  map_one' := by
    have ht : Transport D (Path.refl (D.u D.e)) (ContinuousMap.id BH) := by
      exact ⟨⟨fun w => fiber D w.2, by fun_prop⟩, fun _ => rfl, fun _ => rfl,
        fun w => D.projection D.e w.2⟩
    exact (value_eq D R n ht).trans ((cohom R n).map_id (TopCat.of BH))
  map_mul' := by
    intro a b
    obtain ⟨δ, rfl⟩ := represented D a
    obtain ⟨γ, rfl⟩ := represented D b
    obtain ⟨m, hm⟩ := hasLift D γ
    obtain ⟨k, hk⟩ := hasLift D δ
    change value D R n (cls D (γ.trans δ)) =
      value D R n (cls D γ) ≫ value D R n (cls D δ)
    rw [value_eq D R n (realize D (concatenate D hm hk)),
      value_eq D R n (realize D hm), value_eq D R n (realize D hk),
      ← Functor.map_comp, mul_inv_rev]
    congr 1
    apply TopCat.ext
    intro z
    exact mul_smul k⁻¹ m⁻¹ z

private theorem criterion (ρ : ActionType D R n) (law : Monodromy D R n ρ) :
    (∀ a, ρ a = 1) ↔
      ∀ g : G, ∃ T : C(BH,BH), (∀ x, T (D.h x) = D.h (g • x)) ∧
        (cohom R n).map (TopCat.ofHom T) = 𝟙 _ := by
  constructor
  · intro h g
    refine ⟨translate BH (D.q g), fun x => (D.residual g x).symm, ?_⟩
    let m := (D.q g)⁻¹
    let _ : ContractibleSpace EM := D.universalM.contractible
    let l := PathConnectedSpace.somePath D.e (m • D.e)
    let γ : LoopAt D :=
      ⟨⟨fun t => D.u (l t), by fun_prop⟩, congrArg D.u l.source,
        (congrArg D.u l.target).trans (D.universalM.invariant m D.e)⟩
    have hl : Lifts D γ m := ⟨l, fun _ => rfl⟩
    have hv := (law _ _ (realize D hl)).symm.trans (h (cls D γ))
    dsimp only [m] at hv
    rw [inv_inv] at hv
    exact hv
  · intro h a
    obtain ⟨γ, rfl⟩ := represented D a
    obtain ⟨m, hm⟩ := hasLift D γ
    obtain ⟨g, hg⟩ := D.quotientMap.surjective m⁻¹
    obtain ⟨T, hT, hv⟩ := h g
    have eq : T = translate BH m⁻¹ := by
      apply ContinuousMap.ext
      intro z
      obtain ⟨U, _, hz, s, hs⟩ := D.universalH.sections z
      let x := s ⟨z, hz⟩
      have hx : D.h x = z := hs ⟨z, hz⟩
      change T z = m⁻¹ • z
      rw [← hx, hT, D.residual, hg]
    rw [eq] at hv
    exact (law _ _ (realize D hm)).trans hv

private theorem restriction (ρ : ActionType D R n) (law : Monodromy D R n ρ)
    (surj : Function.Surjective ((cohom R n).map (TopCat.ofHom (fiber D))).unop) :
    ∀ a, ρ a = 1 := by
  intro a
  obtain ⟨γ, rfl⟩ := represented D a
  obtain ⟨m, hm⟩ := hasLift D γ
  let T := translate BH m⁻¹
  have ht : Transport D γ T := realize D hm
  refine (law _ _ ht).trans ?_
  obtain ⟨A, h₀, h₁, _⟩ := ht
  have ha : ContinuousMap.Homotopy (fiber D) ((fiber D).comp T) := ⟨A, h₀, h₁⟩
  have he := pull_eq R n ha
  rw [TopCat.ofHom_comp, Functor.map_comp] at he
  let f := (cohom R n).map (TopCat.ofHom (fiber D))
  have : Epi f.unop := (AddCommGrpCat.epi_iff_surjective _).mpr surj
  have he' : ((cohom R n).map (TopCat.ofHom T)).unop = 𝟙 _ := by
    apply (cancel_epi f.unop).mp
    rw [Category.comp_id]
    exact congrArg Quiver.Hom.unop he.symm
  exact congrArg Quiver.Hom.op he'

end
end OMA.S_mo_424671_c2

open OMA.S_mo_424671_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_424671_c2.main := by
  intros H G M EG EM BH BG BM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D R _ n
  have law : Monodromy D R n (action D R n) :=
    fun _ _ ht => value_eq D R n ht
  refine ⟨?_, action D R n, law, criterion D R n _ law, restriction D R n _ law⟩
  intro γ
  obtain ⟨m, hm⟩ := hasLift D γ
  exact ⟨_, realize D hm⟩
