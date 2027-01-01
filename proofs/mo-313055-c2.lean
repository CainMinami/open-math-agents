import OMAStatements.S_mo_313055_c2

open CategoryTheory Abelian
open scoped ModuleCat.Algebra
open OMA.S_mo_313055_c2

namespace GradedExt

section General

variable {k A : Type} [Field k] [Ring A] [Algebra k A]
variable {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜]

/- 从非零齐次元得到循环表示。正次数的作用若非零，生成的模便无法回到原次数。 -/
private theorem cyclic {M : ModuleCat.{0} A} (h : GradedSimple 𝒜 M) :
    ∃ f : A →ₗ[A] M, Function.Surjective f ∧
      ∀ a, f (GradedRing.projZeroRingHom 𝒜 a) = f a := by
  obtain ⟨hne, G, ⟨hG⟩, hdeg, hgen⟩ := h
  obtain ⟨d, x, hx, hx0⟩ : ∃ d, ∃ x : M, x ∈ G d ∧ x ≠ 0 := by
    by_contra! habs
    obtain ⟨y, hy⟩ := exists_ne (0 : M)
    apply hy
    refine DirectSum.Decomposition.inductionOn G rfl ?_ ?_ y
    · exact fun {i} z => habs i z z.property
    · intro a b ha hb
      rw [ha, hb, add_zero]
  refine ⟨LinearMap.toSpanSingleton A M x, hgen d x hx hx0, ?_⟩
  change ∀ a : A, GradedRing.projZeroRingHom 𝒜 a • x = a • x
  refine DirectSum.Decomposition.inductionOn 𝒜 (by simp) ?_ ?_
  · intro i a
    by_cases hi : i = 0
    · subst i
      rw [GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_same 𝒜 a.property]
    rw [GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_ne 𝒜 a.property hi,
      zero_smul]
    symm
    by_contra hax
    have hy := hdeg i d a x a.property hx
    obtain ⟨b, hb⟩ := hgen _ _ hy hax x
    have he : ∀ c : A, (DirectSum.decompose G (c • ((a : A) • x)) d : M) = 0 := by
      refine DirectSum.Decomposition.inductionOn 𝒜 (by simp) ?_ ?_
      · intro j c
        exact DirectSum.decompose_of_mem_ne G (hdeg j _ c _ c.property hy) (by omega)
      · intro c e hc he
        rw [add_smul, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
          hc, he, add_zero]
    specialize he b
    rw [hb, DirectSum.decompose_of_mem_same G hx] at he
    exact hx0 he
  · intro a b ha hb
    rw [map_add, add_smul, add_smul, ha, hb]

private theorem finiteSimple {M : ModuleCat.{0} A} (h₀ : Module.Finite k (𝒜 0))
    (h : GradedSimple 𝒜 M) : Module.Finite k M := by
  obtain ⟨f, hf, hp⟩ := cyclic h
  apply Module.Finite.of_surjective ((f.restrictScalars k).comp (𝒜 0).subtype)
  intro y
  obtain ⟨a, rfl⟩ := hf y
  exact ⟨DirectSum.decompose 𝒜 a 0, hp a⟩

/- 关系理想由正次理想和零次部分生成。 -/
private theorem finiteKer {M : ModuleCat.{0} A} (h₀ : Module.Finite k (𝒜 0))
    (hc : Condition 𝒜) (f : A →ₗ[A] M)
    (hp : ∀ a, f (GradedRing.projZeroRingHom 𝒜 a) = f a) : (LinearMap.ker f).FG := by
  let π := GradedRing.projZeroRingHom 𝒜
  let T := 𝒜 0 ⊓ (LinearMap.ker f).restrictScalars k
  have ht : T.FG := (isNoetherian_submodule.mp
    (inferInstance : IsNoetherian k (𝒜 0))) T inf_le_left
  have eq : LinearMap.ker f = RingHom.ker π ⊔ Submodule.span A (T : Set A) := by
    apply le_antisymm
    · intro a ha
      refine Submodule.mem_sup.mpr ⟨a - π a, ?_, π a, ?_, sub_add_cancel _ _⟩
      · change π (a - π a) = 0
        have e : π (π a) = π a :=
          DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 a 0).property
        rw [map_sub, e, sub_self]
      · exact Submodule.subset_span (show π a ∈ T from
          ⟨(DirectSum.decompose 𝒜 a 0).property, (hp a).trans (LinearMap.mem_ker.mp ha)⟩)
    · refine sup_le ?_ (Submodule.span_le.mpr fun a ha => ha.2)
      intro a ha
      change π a = 0 at ha
      exact LinearMap.mem_ker.mpr ((hp a).symm.trans (by change f (π a) = 0; rw [ha, map_zero]))
  rw [eq]
  exact Submodule.FG.sup hc.2 ht.span

private theorem finiteZero (M N : ModuleCat.{0} A) (hM : Module.Finite A M)
    (hN : Module.Finite k N) : Module.Finite k (Ext M N 0) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let ev : (M ⟶ N) →ₗ[k] (Fin n → N) :=
    { toFun := fun g i => g.hom (v i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have : Module.Finite k (M ⟶ N) := Module.Finite.of_injective ev (by
    intro f g h
    exact ModuleCat.hom_ext (LinearMap.ext_on_range hv (fun i => congrFun h i)))
  exact Module.Finite.equiv Ext.linearEquiv₀.symm

/- 对嵌入有限自由模的有限生成模作维数转移。凝聚性保证下一步的核仍有限生成。 -/
private theorem finiteSub (hc : LeftCoherent A) (N : ModuleCat.{0} A)
    (hN : Module.Finite k N) (i : ℕ) (M : ModuleCat.{0} A)
    (hM : Module.Finite A M) (m : ℕ) (j : M →ₗ[A] (Fin m → A))
    (hj : Function.Injective j) : Module.Finite k (Ext M N i) := by
  induction i generalizing M m with
  | zero => exact finiteZero M N hM hN
  | succ i ih =>
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A M
    have he : LinearMap.ker (j.comp p) = LinearMap.ker p := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, ← map_zero j, hj.eq_iff]
    have hker := hc n m (j.comp p)
    rw [he] at hker
    have := ih (ModuleCat.of A (LinearMap.ker p)) (Module.Finite.iff_fg.mpr hker) n
      (LinearMap.ker p).subtype Subtype.val_injective
    let ex := LinearMap.shortExact_shortComplexKer hp
    exact Module.Finite.of_surjective (ex.extClass.precompOfLinear k N (add_comm 1 i))
      (precomp_extClass_surjective_of_projective_X₂ N ex i)

theorem sufficient (h₀ : Module.Finite k (𝒜 0)) (hc : Condition 𝒜)
    (M N : ModuleCat.{0} A) (hM : GradedSimple 𝒜 M) (hN : GradedSimple 𝒜 N)
    (i : ℕ) : Module.Finite k (Ext M N i) := by
  obtain ⟨f, hf, hp⟩ := cyclic hM
  have hn := finiteSimple h₀ hN
  cases i with
  | zero => exact finiteZero M N (Module.Finite.of_surjective f hf) hn
  | succ i =>
    let U := LinearMap.ker f
    have hu : Module.Finite A U := Module.Finite.iff_fg.mpr (finiteKer h₀ hc f hp)
    let j : U →ₗ[A] (Fin 1 → A) := LinearMap.const.comp U.subtype
    have := finiteSub hc.1 N hn i (ModuleCat.of A U) hu 1 j
      (fun _ _ h => Subtype.ext (congrFun h 0))
    let ex := LinearMap.shortExact_shortComplexKer hf
    exact Module.Finite.of_surjective (ex.extClass.precompOfLinear k N (add_comm 1 i))
      (precomp_extClass_surjective_of_projective_X₂ N ex i)

end General

namespace Words

open AddMonoidAlgebra

abbrev K := ZMod 2
abbrev W := FreeAddMonoid Bool
abbrev R := AddMonoidAlgebra K W

def len : W →+ ℕ where
  toFun := FreeAddMonoid.length
  map_zero' := rfl
  map_add' := FreeAddMonoid.length_add

abbrev grades := gradeBy K len

noncomputable def letter (b : Bool) : R := single (FreeAddMonoid.of b) 1

private theorem tail_ne {b c : Bool} (h : b ≠ c) (v w : W) :
    v + FreeAddMonoid.of b ≠ w + FreeAddMonoid.of c := by
  intro e
  have t := congrArg (fun u : W => u.toList.reverse) e
  simp [FreeAddMonoid.toList_add, FreeAddMonoid.toList_of] at t
  exact h t.1

private theorem head_ne {b c : Bool} (h : b ≠ c) (v w : W) :
    FreeAddMonoid.of b + v ≠ FreeAddMonoid.of c + w := by
  intro e
  have t := congrArg FreeAddMonoid.toList e
  simp [FreeAddMonoid.toList_add, FreeAddMonoid.toList_of] at t
  exact h t.1

private theorem lastCoeff (x y : R) (w : W) :
    (x * letter false + y * letter true).coeff (w + FreeAddMonoid.of false) = x.coeff w ∧
    (x * letter false + y * letter true).coeff (w + FreeAddMonoid.of true) = y.coeff w := by
  constructor
  · rw [letter, letter, coeff_add, Finsupp.add_apply, coeff_mul_single_add,
      coeff_mul_single_of_forall_add_ne _ _ (fun v => tail_ne (by decide) v w),
      mul_one, add_zero]
  · rw [letter, letter, coeff_add, Finsupp.add_apply, coeff_mul_single_add,
      coeff_mul_single_of_forall_add_ne _ _ (fun v => tail_ne (by decide) v w),
      mul_one, zero_add]

/- 按末字母分开的两份左正则模嵌入 R，违背左 Noetherian 环的强秩条件。 -/
theorem notNoeth : ¬ IsNoetherianRing R := by
  intro h
  let f : (Fin 2 → R) →ₗ[R] (Fin 1 → R) :=
    LinearMap.const.comp
      (((LinearMap.mulRight R (letter false)).comp (LinearMap.proj 0)) +
       ((LinearMap.mulRight R (letter true)).comp (LinearMap.proj 1)))
  have hinj : Function.Injective f := by
    intro x y e
    have hxy : x 0 * letter false + x 1 * letter true =
        y 0 * letter false + y 1 * letter true := congrFun e 0
    funext i
    apply coeff_injective
    ext w
    fin_cases i
    · exact (lastCoeff (x 0) (x 1) w).1.symm.trans
        ((congrArg (fun a : R => a.coeff (w + FreeAddMonoid.of false)) hxy).trans
          (lastCoeff (y 0) (y 1) w).1)
    · exact (lastCoeff (x 0) (x 1) w).2.symm.trans
        ((congrArg (fun a : R => a.coeff (w + FreeAddMonoid.of true)) hxy).trans
          (lastCoeff (y 0) (y 1) w).2)
  exact (by decide : ¬ (2 ≤ 1)) (le_of_fin_injective R f hinj)

def Bounded (d : ℕ) (x : R) : Prop :=
  ∀ w : W, d < w.length → x.coeff w = 0

private theorem finiteBounded (d : ℕ) : Finite {x : R // Bounded d x} := by
  have : Finite {w : W // w.length ≤ d} := (List.finite_length_le Bool d).to_subtype
  refine Finite.of_injective
    (fun (x : {x : R // Bounded d x}) (w : {w : W // w.length ≤ d}) => x.val.coeff w) ?_
  intro x y he
  apply Subtype.ext
  apply coeff_injective
  ext w
  by_cases hw : w.length ≤ d
  · exact congrFun he ⟨w, hw⟩
  · exact (x.property w (lt_of_not_ge hw)).trans (y.property w (lt_of_not_ge hw)).symm

private theorem gradeBound (i : ℕ) (x : grades i) : Bounded i x.val := by
  intro w hw
  by_contra h
  have ha : w.length = i := x.property w (Finsupp.mem_support_iff.mpr h)
  omega

theorem finiteGrades (i : ℕ) : Module.Finite K (grades i) := by
  have := finiteBounded i
  have : Finite (grades i) := Finite.of_injective
    (fun x : grades i => (⟨x.val, gradeBound i x⟩ : {a : R // Bounded i a}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {a : R // Bounded i a} => z.val) h))
  exact Module.Finite.of_finite

theorem semisimple : IsSemisimpleRing (grades 0) := by
  let π := GradedRing.projZeroRingHom' grades
  apply RingHom.isSemisimpleRing_of_surjective (π.comp (algebraMap K R))
  intro x
  refine ⟨x.val.coeff 0, ?_⟩
  have e : algebraMap K R (x.val.coeff 0) = x.val := by
    change single 0 (x.val.coeff 0) = x.val
    apply coeff_injective
    ext w
    by_cases hw : w = 0
    · subst w
      simp
    · have ht := gradeBound 0 x w (Nat.pos_of_ne_zero
        (mt FreeAddMonoid.length_eq_zero.mp hw))
      simp [hw, ht]
  rw [RingHom.comp_apply, e]
  exact GradedRing.projZeroRingHom'_apply_coe grades x

private theorem projSingle (w : W) (r : K) (hw : w ≠ 0) :
    GradedRing.projZeroRingHom grades (single w r) = 0 :=
  DirectSum.decompose_of_mem_ne grades (single_mem_gradeBy len w r)
    (mt FreeAddMonoid.length_eq_zero.mp hw)

theorem positiveFG : (RingHom.ker (GradedRing.projZeroRingHom grades)).FG := by
  let J := Submodule.span R (Set.range letter)
  let π := GradedRing.projZeroRingHom grades
  have he : RingHom.ker π = J := by
    apply le_antisymm
    · have hr : ∀ x : R, x - π x ∈ J := by
        intro x
        refine induction_linear x (by simp) ?_ ?_
        · intro x y hx hy
          rw [map_add, add_sub_add_comm]
          exact J.add_mem hx hy
        · intro w r
          by_cases hw : w = 0
          · subst w
            have e : π (single 0 r) = single 0 r :=
              DirectSum.decompose_of_mem_same grades (single_mem_gradeBy len 0 r)
            rw [e, sub_self]
            exact J.zero_mem
          rw [show π (single w r) = 0 from projSingle w r hw, sub_zero]
          obtain ⟨v, b, rfl⟩ : ∃ v : W, ∃ b : Bool, w = v + FreeAddMonoid.of b := by
            have e : w.reverse.reverse = w := FreeAddMonoid.reverse_reverse
            revert e
            generalize w.reverse = u
            cases u using FreeAddMonoid.casesOn with
            | zero => intro e; exact (hw e.symm).elim
            | of_add b v =>
              intro e
              exact ⟨v.reverse, b, by simpa [FreeAddMonoid.reverse_add] using e.symm⟩
          have hmem : letter b ∈ J := Submodule.subset_span (Set.mem_range_self b)
          simpa [letter, smul_eq_mul] using J.smul_mem (single v r) hmem
      intro x hx
      change π x = 0 at hx
      simpa only [hx, sub_zero] using hr x
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨b, rfl⟩
      exact projSingle _ _ (FreeAddMonoid.of_ne_zero b)
  rw [show GradedRing.projZeroRingHom grades = π from rfl, he]
  exact Submodule.fg_span (Set.finite_range letter)

/- 按首字母拆分常数项为零的多项式。这一步可用于任意有限自由模间映射的核，
因为左线性保证两个首字母对应的项各自仍给出关系。 -/
private theorem firstCoeff (x : Bool → R) (b : Bool) (w : W) :
    (letter false * x false + letter true * x true).coeff (FreeAddMonoid.of b + w) =
      (x b).coeff w := by
  cases b
  · rw [letter, letter, coeff_add, Finsupp.add_apply, coeff_single_mul_add,
      coeff_single_mul_of_forall_add_ne _ _ (fun v => head_ne (by decide) v w),
      one_mul, add_zero]
  · rw [letter, letter, coeff_add, Finsupp.add_apply, coeff_single_mul_add,
      coeff_single_mul_of_forall_add_ne _ _ (fun v => head_ne (by decide) v w),
      one_mul, zero_add]

noncomputable def strip (b : Bool) (x : R) : R :=
  ofCoeff (Finsupp.comapDomain (fun w => FreeAddMonoid.of b + w) x.coeff
    (fun _ _ _ _ e => add_left_cancel e))

private theorem stripCoeff (b : Bool) (x : R) (w : W) :
    (strip b x).coeff w = x.coeff (FreeAddMonoid.of b + w) := rfl

private theorem rebuild (x : R) (h : x.coeff 0 = 0) :
    letter false * strip false x + letter true * strip true x = x := by
  apply coeff_injective
  ext w
  cases w using FreeAddMonoid.casesOn with
  | zero =>
    have hn (b : Bool) (v : W) : FreeAddMonoid.of b + v ≠ 0 := by
      intro e
      have := congrArg FreeAddMonoid.length e
      simp [FreeAddMonoid.length_add] at this
    rw [letter, letter, coeff_add, Finsupp.add_apply,
      coeff_single_mul_of_forall_add_ne _ _ (hn false),
      coeff_single_mul_of_forall_add_ne _ _ (hn true), h, zero_add]
  | of_add b w =>
    exact (firstCoeff (fun c => strip c x) b w).trans (stripCoeff b x w)

variable {n m : ℕ}

private theorem stripKer (f : (Fin n → R) →ₗ[R] (Fin m → R))
    (x : Fin n → R) (hx : x ∈ LinearMap.ker f) (h0 : ∀ i, (x i).coeff 0 = 0)
    (b : Bool) : (fun i => strip b (x i)) ∈ LinearMap.ker f := by
  let z : Bool → Fin n → R := fun c i => strip c (x i)
  have recov : letter false • z false + letter true • z true = x := by
    funext i
    exact rebuild (x i) (h0 i)
  have he : letter false • f (z false) + letter true • f (z true) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, recov]
    exact hx
  change f (z b) = 0
  funext j
  apply coeff_injective
  ext w
  have ht : letter false * f (z false) j + letter true * f (z true) j = 0 := congrFun he j
  exact (firstCoeff (fun c => f (z c) j) b w).symm.trans
    (congrArg (fun a : R => a.coeff (FreeAddMonoid.of b + w)) ht)

private theorem uniformBound {ι : Type} [Finite ι] (v : ι → R) :
    ∃ d : ℕ, ∀ i, Bounded d (v i) := by
  have aux (i : ι) : ∃ d : ℕ, Bounded d (v i) := by
    obtain ⟨d, hd⟩ := ((v i).coeff.support.finite_toSet.image FreeAddMonoid.length).bddAbove
    refine ⟨d, fun w hw => ?_⟩
    by_contra h
    exact (not_le.mpr hw) (hd ⟨w, Finsupp.mem_support_iff.mpr h, rfl⟩)
  choose d hd using aux
  obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  exact ⟨D, fun i w hw => hd i w (lt_of_le_of_lt (hD (Set.mem_range_self i)) hw)⟩

private theorem boundedRelations (U : Submodule R (Fin n → R)) (d : ℕ) :
    {x : Fin n → R | x ∈ U ∧ ∀ i, Bounded d (x i)}.Finite := by
  let S := {x : Fin n → R | x ∈ U ∧ ∀ i, Bounded d (x i)}
  have := finiteBounded d
  change Finite S
  refine Finite.of_injective (fun (x : S) (i : Fin n) =>
    (⟨x.val i, x.property.2 i⟩ : {a : R // Bounded d a})) ?_
  intro x y h
  apply Subtype.ext
  funext i
  exact congrArg (fun z : {a : R // Bounded d a} => z.val) (congrFun h i)

/- 有限域上常数向量只有有限种。对核中出现的每种常数向量选一条关系，
取它们的统一次数上界 D。所有次数至多 D 的关系构成有限生成集。
更高次的关系减去代表后可按首字母拆成次数更低的两条关系。 -/
theorem coherent : LeftCoherent R := by
  classical
  intro n m f
  let U := LinearMap.ker f
  let c : U → Fin n → K := fun x i => (x.val i).coeff 0
  let C := Set.range c
  have rep (t : C) : ∃ x : U, c x = t.val := t.property
  choose g hg using rep
  obtain ⟨D, hD⟩ := uniformBound (fun p : C × Fin n => (g p.1).val p.2)
  let S := {x : Fin n → R | x ∈ U ∧ ∀ i, Bounded D (x i)}
  let P := Submodule.span R S
  have small (x : Fin n → R) (hx : x ∈ U) (hb : ∀ i, Bounded D (x i)) : x ∈ P :=
    Submodule.subset_span (show x ∈ S from ⟨hx, hb⟩)
  have inductionStep : ∀ d : ℕ, ∀ x : Fin n → R, x ∈ U → (∀ i, Bounded d (x i)) → x ∈ P := by
    intro d
    induction d with
    | zero =>
      intro x hx hb
      exact small x hx (fun i w hw => hb i w (by omega))
    | succ d ih =>
      intro x hx hb
      by_cases hle : d + 1 ≤ D
      · exact small x hx (fun i w hw => hb i w (by omega))
      let t : C := ⟨c ⟨x, hx⟩, Set.mem_range_self _⟩
      let y := (g t).val
      have hy : ∀ i, Bounded D (y i) := fun i => hD (t, i)
      have hz : x - y ∈ U := U.sub_mem hx (g t).property
      have hc : ∀ i, ((x - y) i).coeff 0 = 0 := by
        intro i
        rw [Pi.sub_apply, coeff_sub, Finsupp.sub_apply]
        exact sub_eq_zero.mpr (congrFun (hg t) i).symm
      have hstrip (b : Bool) : (fun i => strip b ((x - y) i)) ∈ P := by
        refine ih _ (stripKer f _ hz hc b) ?_
        intro i w hw
        have hl : (FreeAddMonoid.of b + w).length = 1 + w.length := by
          rw [FreeAddMonoid.length_add, FreeAddMonoid.length_of]
        rw [stripCoeff, Pi.sub_apply, coeff_sub, Finsupp.sub_apply,
          hb i _ (by omega), hy i _ (by omega), sub_zero]
      have he : letter false • (fun i => strip false ((x - y) i)) +
          letter true • (fun i => strip true ((x - y) i)) = x - y := by
        funext i
        exact rebuild _ (hc i)
      have hxy := P.add_mem (P.smul_mem (letter false) (hstrip false))
        (P.smul_mem (letter true) (hstrip true))
      rw [he] at hxy
      simpa only [sub_add_cancel] using P.add_mem hxy (small y (g t).property hy)
  have eq : U = P := by
    apply le_antisymm
    · intro x hx
      obtain ⟨d, hd⟩ := uniformBound x
      exact inductionStep d x hx hd
    · exact Submodule.span_le.mpr (fun _ h => h.1)
  change U.FG
  rw [eq]
  exact Submodule.fg_span (boundedRelations U D)

end Words
end GradedExt

theorem OMA.solution : type_of% @OMA.S_mo_313055_c2.main := by
  constructor
  · intro k A _ _ _ 𝒜 _ hdim _hsemi
    refine ⟨?_, GradedExt.sufficient (hdim 0)⟩
    intro h
    exact ⟨fun _ _ _ => IsNoetherian.noetherian _, IsNoetherian.noetherian _⟩
  · exact ⟨GradedExt.Words.K, GradedExt.Words.R, inferInstance, inferInstance, inferInstance,
      GradedExt.Words.grades, inferInstance, GradedExt.Words.finiteGrades,
      GradedExt.Words.semisimple, ⟨GradedExt.Words.coherent, GradedExt.Words.positiveFG⟩,
      GradedExt.Words.notNoeth⟩
