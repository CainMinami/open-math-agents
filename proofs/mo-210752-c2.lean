import OMAStatements.S_mo_210752_c2

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet
open OMA.S_mo_210752_c2

namespace MO210752

/- 全对象的一个顶点给出从标准单形图表出发的自然变换。 -/
lemma noSection (f : SSet.stdSimplex ⟶ bkWeight) : False := by
  let u : ComposableArrows (Over ⦋0⦌) 0 := SSet.yonedaEquiv (f.app ⦋0⦌)
  let e : ComposableArrows (Over ⦋1⦌) 1 := SSet.yonedaEquiv (f.app ⦋1⦌)
  have ends (i : Fin 2) :
      e.obj i = (Over.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).obj u.left := by
    let a := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
    have h := SSet.yonedaEquiv_naturality a (f.app ⦋1⦌)
    rw [f.naturality a, SSet.yonedaEquiv_comp] at h
    exact congrArg (fun v : ComposableArrows (Over ⦋1⦌) 0 => v.left) h
  have arrow : e.obj 0 ⟶ e.obj 1 := e.map (homOfLE (by decide))
  rw [ends 0, ends 1] at arrow
  have h := SimplexCategory.congr_toOrderHom_apply (Over.w arrow) 0
  exact (by decide : (1 : Fin 2) ≠ 0) h

lemma totEmpty : ¬ (tot bkWeight).Nonempty := by
  rintro ⟨p⟩
  let D : SimplexCategory ⥤ SSet.{0} := SSet.stdSimplex
  change (D ⊗ (Functor.const SimplexCategory).obj Δ[0] ⟶ bkWeight) at p
  let t : D ⟶ (Functor.const SimplexCategory).obj Δ[0] :=
    { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have r : D ⟶ D ⊗ (Functor.const SimplexCategory).obj Δ[0] := lift (𝟙 D) t
  exact noSection (r ≫ p)

/- 取 f 为恒等变换就得到所需顶点。即使先作逐对象的纤维替换，
取 f 为替换映射仍给出一个顶点。 -/
lemma holimPoint {Y : CosimplicialObject SSet.{0}} (f : bkWeight ⟶ Y) :
    (holim Y).Nonempty := by
  let W : SimplexCategory ⥤ SSet.{0} := bkWeight
  exact ⟨fst W ((Functor.const SimplexCategory).obj Δ[0]) ≫ f⟩

/- 空单纯集也是 Kan 复形，每个非零维的角都至少有一个顶点。 -/
lemma emptyKan {A : SSet.{0}} (ha : ¬ A.Nonempty) : KanComplex A := by
  apply KanComplex.iff.mpr
  intro n i f _
  obtain ⟨j, hj⟩ := exists_ne i
  exact (ha (SSet.nonempty_of_hom (f j hj))).elim

lemma hasMap {A B : SSet.{0}} :
    Nonempty ((ihom B).obj A).π₀ ↔ Nonempty (B ⟶ A) := by
  rw [SSet.π₀.nonempty_iff]
  constructor
  · rintro ⟨x⟩
    exact ⟨(ρ_ B).inv ≫ MonoidalClosed.uncurry ((SSet.unitHomEquiv _).symm x)⟩
  · rintro ⟨f⟩
    exact ⟨SSet.unitHomEquiv _ (MonoidalClosed.curry ((ρ_ B).hom ≫ f))⟩

/- 用空 Kan 复形检测非空性，即使锯齿链中的箭头方向交替也有效。 -/
lemma preservesPoints {A B : SSet.{0}} (h : weaklyEquivalent A B) :
    A.Nonempty ↔ B.Nonempty := by
  induction h with
  | rel X Y h =>
    obtain ⟨f, hf⟩ := h
    refine ⟨fun hx => @SSet.nonempty_of_hom _ _ f hx, fun hy => ?_⟩
    by_contra hx
    obtain ⟨p⟩ := (hasMap (A := X) (B := X)).mpr ⟨𝟙 X⟩
    obtain ⟨q, _⟩ := (hf X (emptyKan hx)).surjective p
    obtain ⟨g⟩ := (hasMap (A := X) (B := Y)).mp ⟨q⟩
    exact hx (@SSet.nonempty_of_hom _ _ g hy)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/- 填充外角 Λ[2,0]。已知两条边分别是 e 和恒等边，
第三条边就是 e 的左逆。 -/
lemma leftInverseEdge {X : SSet.{0}} [KanComplex X] {x y : X _⦋0⦌} (e : X.Edge x y) :
    ∃ g : X.Edge y x, Nonempty (e.CompStruct g (Edge.id x)) := by
  let d := Edge.id x
  obtain ⟨u, h₂, h₁⟩ := horn₂₀.isPushout.exists_desc
    (SSet.yonedaEquiv.symm e.edge) (SSet.yonedaEquiv.symm d.edge) (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        e.src_eq, d.src_eq])
  obtain ⟨v, hv⟩ := KanComplex.hornFilling u
  rw [hv, horn₂₀.ι₀₁, horn.ι_ι_assoc] at h₂
  rw [hv, horn₂₀.ι₀₂, horn.ι_ι_assoc] at h₁
  let s : X _⦋2⦌ := SSet.yonedaEquiv v
  have a : X.δ 2 s = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, show SSet.yonedaEquiv.symm s = v from
      SSet.yonedaEquiv.symm_apply_apply v, h₂]
  have b : X.δ 1 s = d.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, show SSet.yonedaEquiv.symm s = v from
      SSet.yonedaEquiv.symm_apply_apply v, h₁]
  have src : X.δ 1 (X.δ 0 s) = y := by
    have h : X.δ 0 (X.δ 2 s) = X.δ 1 (X.δ 0 s) :=
      X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) s
    rw [← h, a, e.tgt_eq]
  have tgt : X.δ 0 (X.δ 0 s) = x := by
    have h : X.δ 0 (X.δ 0 s) = X.δ 0 (X.δ 1 s) :=
      X.δ_comp_δ_self_apply (i := 0) s
    rw [h, b, d.tgt_eq]
  exact ⟨Edge.mk _ src tgt, ⟨Edge.CompStruct.mk s a rfl b⟩⟩

/- 在 Δ/[0] 中，[1] 到 [0] 的塌缩没有左逆。 -/
lemma notKan : ¬ KanComplex (bkWeight.obj ⦋0⦌) := by
  change ¬ KanComplex (nerve (Over ⦋0⦌))
  intro h
  let p := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  let f : Over.mk p ⟶ Over.mk (𝟙 ⦋0⦌) := Over.homMk p (Category.comp_id p)
  obtain ⟨g, ⟨t⟩⟩ := leftInverseEdge (nerve.edgeMk f)
  have w := nerve.homEquiv_comp t
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_id] at w
  have a := congrArg (Over.Hom.left) w
  have eq₀ := SimplexCategory.congr_toOrderHom_apply a 0
  have eq₁ := SimplexCategory.congr_toOrderHom_apply a 1
  exact (by decide : (0 : Fin 2) ≠ 1) (eq₀.symm.trans eq₁)

end MO210752

open MO210752 in
theorem OMA.solution : type_of% @OMA.S_mo_210752_c2.main := by
  refine ⟨bkWeight, notKan, ?_, (SSet.π₀.nonempty_iff _).mpr (holimPoint (𝟙 bkWeight)), ?_⟩
  · exact not_nonempty_iff.mp (fun h => totEmpty ((SSet.π₀.nonempty_iff _).mp h))
  · exact fun h => totEmpty ((preservesPoints h).mpr (holimPoint (𝟙 bkWeight)))
