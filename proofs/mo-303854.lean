import OMAStatements.S_mo_303854
import Mathlib

/-!
Disproof of mo-303854.

Model category used: `M` = bounded below cochain complexes of rational vector spaces with Quillen's
structure of Mathlib (cofibrations = monomorphisms, weak equivalences = quasi-isomorphisms).
`F` is the zero simplicial object, `G n` is the exact complex `ℚ → V n → V n / ℚ` in degrees 0, 1, 2,
where `V n` is the space of rational functions on the `n + 1` vertices of the `n`-simplex and `ℚ` is
embedded as the constant functions. Every `0 → G n` is a monomorphism and a quasi-isomorphism, the
colimit of `G` over the simplex category is `ℚ` in degree 0, and `0 → ℚ` is not a quasi-isomorphism.
-/

namespace OMA.P303854

open CategoryTheory Limits HomotopicalAlgebra
open CochainComplex.Plus.modelCategoryQuillen ZeroObject

/-- Simplicial rational vector spaces. -/
abbrev A : Type 1 := SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℚ

/-- The simplicial vector space of rational functions on the vertices. -/
noncomputable def V : A where
  obj n := ModuleCat.of ℚ (Fin (n.unop.len + 1) → ℚ)
  map f := ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ f.unop.toOrderHom)

/-- The constant simplicial vector space. -/
noncomputable def U : A := (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- The inclusion of the constant functions. -/
noncomputable def c : U ⟶ V where
  app _ := ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id)

instance : Mono c :=
  have : ∀ n, Mono (c.app n) := fun _ =>
    (ModuleCat.mono_iff_injective _).2 fun _ _ h => congrFun h 0
  NatTrans.mono_of_mono_app c

/-- The colimit of `V` is zero. -/
lemma colim_V (s : Cocone V) (hs : IsColimit s) : IsZero s.pt := by
  have h : s.ι.app (.op (.mk 0)) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (y : Fin 1 → ℚ) => ?_)
    let d (a : Fin 2) := (SimplexCategory.const (.mk 0) (.mk 1) a).op
    have e (a) := congr($(s.w (d a)).hom ![y 0, 0])
    have h0 : (V.map (d 0)).hom ![y 0, 0] = y := by
      funext (i : Fin 1); rw [Subsingleton.elim i 0]; rfl
    have h1 : (V.map (d 1)).hom ![y 0, 0] = 0 := by funext i; rfl
    exact (congrArg _ h0.symm).trans ((e 0).trans ((e 1).symm.trans
      ((congrArg _ h1).trans (map_zero (s.ι.app _).hom))))
  refine (IsZero.iff_id_eq_zero _).2 (hs.hom_ext fun n => ?_)
  rw [← s.w (SimplexCategory.const (.mk 0) n.unop 0).op, h, comp_zero, zero_comp, zero_comp]

/-- The colimit of `U` is not zero. -/
lemma colim_U (s : Cocone U) (hs : IsColimit s) : ¬ IsZero s.pt := fun hz => by
  have e := hs.fac ⟨ModuleCat.of ℚ ℚ, 𝟙 U⟩ (.op (.mk 0))
  rw [hz.eq_of_src (hs.desc _) 0, comp_zero] at e
  exact zero_ne_one (α := ℚ) congr($(e).hom (1 : ℚ))

/-- The terms of the complex `U → V → W` in degrees 0, 1, 2. -/
noncomputable def KX : ℤ → A
  | 0 => U
  | 1 => V
  | 2 => cokernel c
  | _ => 0

/-- The differentials. -/
noncomputable def Kd : ∀ n : ℤ, KX n ⟶ KX (n + 1)
  | 0 => c
  | 1 => cokernel.π c
  | _ => 0

/-- The complex `U → V → W` of simplicial vector spaces. -/
noncomputable def K : CochainComplex A ℤ := CochainComplex.of KX Kd fun
  | 0 => cokernel.condition c
  | 1 => comp_zero
  | .ofNat (_ + 2) => zero_comp
  | .negSucc _ => zero_comp

lemma K_exact : ∀ i, K.ExactAt i
  | 0 => (K.exactAt_iff' (-1) 0 1 (by simp) (by simp)).2 <|
      (ShortComplex.exact_iff_mono _ ((isZero_zero A).eq_of_src _ _)).2 (inferInstanceAs (Mono c))
  | 1 => (K.exactAt_iff' 0 1 2 (by simp) (by simp)).2 (ShortComplex.exact_cokernel c)
  | 2 => (K.exactAt_iff' 1 2 3 (by simp) (by simp)).2 <|
      (ShortComplex.exact_iff_epi _ ((isZero_zero A).eq_of_tgt _ _)).2
        (inferInstanceAs (Epi (cokernel.π c)))
  | .ofNat (_ + 3) => .of_isZero (isZero_zero A)
  | .negSucc _ => .of_isZero (isZero_zero A)

/-- The model category used: bounded below cochain complexes of rational vector spaces. -/
abbrev M : Type 1 := CochainComplex.Plus (ModuleCat.{0} ℚ)

/-- The simplicial object of bounded below cochain complexes. -/
noncomputable def G : SimplicialObject M :=
  ObjectProperty.lift _ K.asFunctor fun n => ⟨0, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => by
    obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
    exact (isZero_zero A).obj n⟩

lemma weq_iff (X : M) : WeakEquivalence (0 : 0 ⟶ X) ↔ ∀ i, X.obj.ExactAt i := by
  rw [CochainComplex.Plus.modelCategoryQuillen.weakEquivalence_iff, quasiIso_iff]
  exact forall_congr' fun i => quasiIsoAt_iff_exactAt _ _ <| .of_isZero <|
    Functor.map_isZero (CochainComplex.Plus.ι _ ⋙ HomologicalComplex.eval _ _ i) (isZero_zero M)

/-- Colimits of `G` are computed degreewise. -/
noncomputable def H (i : ℤ) : IsColimit (F := K.X i)
    ((HomologicalComplex.eval _ _ i).mapCocone (colimit.cocone K.asFunctor)) :=
  isColimitOfPreserves (HomologicalComplex.eval _ _ i) (colimit.isColimit K.asFunctor)

/-- The colimit of `G` as an object of `M`. -/
noncomputable def P : M :=
  ⟨colimit K.asFunctor, 0, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => by
    obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
    exact (H (.negSucc k)).isZero_pt (isZero_zero A)⟩

/-- The colimit cocone. -/
noncomputable def cG : Cocone G where
  pt := P
  ι :=
    { app := fun n => ObjectProperty.homMk (colimit.ι K.asFunctor n)
      naturality := fun _ _ f => ObjectProperty.hom_ext _ <|
        (colimit.w K.asFunctor f).trans (Category.comp_id _).symm }

lemma P_not_exact : ¬ P.obj.ExactAt 0 := by
  intro h
  rw [P.obj.exactAt_iff' (.negSucc 0) 0 1 (by simp) (by simp)] at h
  exact colim_U _ (H 0) <| h.isZero_X₂
    (((H (.negSucc 0)).isZero_pt (isZero_zero A)).eq_of_src _ _) ((colim_V _ (H 1)).eq_of_tgt _ _)

end OMA.P303854

section

open CategoryTheory Limits HomotopicalAlgebra
open CochainComplex.Plus.modelCategoryQuillen ZeroObject OMA.P303854

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303854.main) := by
  intro h
  let F : SimplicialObject M := (Functor.const _).obj 0
  let ν : F ⟶ G := { app := fun _ => 0 }
  have hF : IsColimit (⟨0, 0⟩ : Cocone F) :=
    .ofIsZero _ (Functor.isZero _ fun _ => isZero_zero _) (isZero_zero _)
  have h3 := h M F G ν
    (fun n => ⟨⟨(by infer_instance : Mono (0 : 0 ⟶ G.obj n))⟩,
      (weq_iff (G.obj n)).2 fun i => ShortComplex.Exact.map (K_exact i) ((evaluation _ _).obj n)⟩)
    _ cG hF (isColimitOfReflects (CochainComplex.Plus.ι _) (colimit.isColimit K.asFunctor))
  rw [(isZero_zero M).eq_of_src (hF.desc _) 0] at h3
  exact P_not_exact ((weq_iff _).1 h3 0)

end
