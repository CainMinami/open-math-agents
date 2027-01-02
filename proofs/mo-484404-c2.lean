import OMAStatements.S_mo_484404_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules OMA.S_mo_484404_c2
noncomputable section

namespace MO484404

variable {R : CommRingCat.{0}} {X Y : Scheme.{0}}

private theorem equationsOfEmbeddings (h : HasBundleEmbeddings X)
    (E : X.Modules) (hE : VectorBundle E) : HasEquations E := by
  obtain ⟨m, Q, hQ, p, _, ⟨e⟩⟩ := h E hE
  obtain ⟨n, Q', _, q, _, ⟨a⟩⟩ := h Q hQ
  let i := a.hom ≫ kernel.ι q
  have : Mono i := by unfold i; infer_instance
  exact ⟨m, n, p ≫ i, ⟨e ≪≫ (kernelCompMono p i).symm⟩⟩

private def pushFree (f : X ⟶ Y)
    [IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)] (n : ℕ) :
    (pushforward f).obj (trivialBundle X n) ≅ trivialBundle Y n := by
  let e := asIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
  exact PreservesCoproduct.iso (pushforward f)
    (fun _ : Fin n => (SheafOfModules.unit X.ringCatSheaf : X.Modules)) ≪≫
    Sigma.mapIso (fun _ => e.symm)

private theorem pushEquations (f : X ⟶ Y)
    [IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)]
    {E : X.Modules} (h : HasEquations E) : HasEquations ((pushforward f).obj E) := by
  obtain ⟨m, n, d, ⟨e⟩⟩ := h
  let a := pushFree f m
  let b := pushFree f n
  refine ⟨m, n, a.inv ≫ (pushforward f).map d ≫ b.hom,
    ⟨(pushforward f).mapIso e ≪≫ PreservesKernel.iso _ d ≪≫
      kernel.mapIso _ _ a b ?_⟩⟩
  simp

/- 将 A → B 经由余像分解。先对余像到 B 的单射降一次投射维数，
再对 A 到余像的满射降一次，得到核的投射性。 -/
private theorem secondSyzygy (hd : ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M 2)
    {A B : ModuleCat.{0} R} [Projective A] [Projective B] (d : A ⟶ B) :
    Projective (kernel d) := by
  let g := Abelian.factorThruCoimage d
  have h₂ : (ShortComplex.mk g (cokernel.π g) (cokernel.condition g)).ShortExact :=
    { exact := ShortComplex.exact_cokernel g }
  have hc : HasProjectiveDimensionLT (Abelian.coimage d) 2 :=
    h₂.hasProjectiveDimensionLT_X₁ 2 (show HasProjectiveDimensionLT B 2 from
      hasProjectiveDimensionLT_of_ge B 1 2 (by decide)) (hd _)
  have h₁ : (ShortComplex.mk (kernel.ι d) (Abelian.coimage.π d)
      (Abelian.comp_coimage_π_eq_zero (kernel.condition d))).ShortExact :=
    { exact := (ShortComplex.exact_iff_exact_coimage_π _).mp (ShortComplex.exact_kernel d) }
  exact projective_iff_hasProjectiveDimensionLT_one.mpr
    (h₁.hasProjectiveDimensionLT_X₁ 1 (show HasProjectiveDimensionLT A 1 by infer_instance) hc)

private def sectionsAt (R : CommRingCat.{0}) (U : (Spec R).Opens) :
    (Spec R).Modules ⥤ ModuleCat.{0} R :=
  modulesSpecToSheaf ⋙ TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op U)

private instance (U : (Spec R).Opens) : PreservesLimitsOfShape WalkingParallelPair (sectionsAt R U) := by
  have : PreservesLimitsOfShape WalkingParallelPair (sectionsAt R U ⋙ forget₂ (ModuleCat R) Ab) :=
    @comp_preservesLimitsOfShape _ _ _ _ _ _ _ _ (toPresheaf (Spec R)) ((evaluation _ Ab).obj (.op U))
      (by infer_instance) (evaluation_preservesLimitsOfShape _)
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget₂ (ModuleCat R) Ab)

private instance (U : (Spec R).Opens) : (sectionsAt R U).PreservesZeroMorphisms :=
  ⟨fun _ _ => rfl⟩

private theorem exactAt {A B : (Spec R).Modules} (d : A ⟶ B) (U : (Spec R).Opens) :
    Function.Exact ((sectionsAt R U).map (kernel.ι d)).hom ((sectionsAt R U).map d).hom := by
  let F := sectionsAt R U
  have h := KernelFork.mapIsLimit _ (kernelIsKernel d) F
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (ShortComplex.mk (F.map (kernel.ι d)) (F.map d) (by rw [← F.map_comp, kernel.condition,
      F.map_zero]))).mp (ShortComplex.exact_of_f_is_kernel _ h)

/- 在全局截面与基本开集截面组成的两行正合列中，证明左端的核也满足局部化。
先在中项清分母，再乘一个因子使右项中的像为零。 -/
private theorem localKernel {S : Submonoid R} {M A B M' A' B' : ModuleCat.{0} R}
    (i : M ⟶ A) (d : A ⟶ B) (j : M' ⟶ A') (e : A' ⟶ B')
    (u : M ⟶ M') (v : A ⟶ A') (w : B ⟶ B')
    (hi : Function.Injective i.hom) (hj : Function.Injective j.hom)
    (h : Function.Exact i.hom d.hom) (h' : Function.Exact j.hom e.hom)
    (c : i ≫ v = u ≫ j) (c' : d ≫ w = v ≫ e)
    (hv : IsLocalizedModule S v.hom) (hw : IsLocalizedModule S w.hom)
    (hu : ∀ s : S, IsUnit (algebraMap R (Module.End R M') s)) :
    IsLocalizedModule S u.hom := by
  have a (x : M) : v.hom (i.hom x) = j.hom (u.hom x) := ConcreteCategory.congr_hom c x
  have b (x : A) : w.hom (d.hom x) = e.hom (v.hom x) := ConcreteCategory.congr_hom c' x
  refine ⟨hu, ?_, ?_⟩
  · intro y
    obtain ⟨⟨x, s⟩, hx⟩ := hv.surj (j.hom y)
    change (s : R) • j.hom y = v.hom x at hx
    have hwx : w.hom (d.hom x) = w.hom 0 := by
      rw [b, ← hx, _root_.map_smul, h'.apply_apply_eq_zero, smul_zero, map_zero]
    obtain ⟨t, ht⟩ := hw.exists_of_eq hwx
    change (t : R) • d.hom x = (t : R) • (0 : B) at ht
    rw [smul_zero, ← _root_.map_smul] at ht
    obtain ⟨z, hz⟩ := (h _).mp ht
    refine ⟨(z, t * s), hj ?_⟩
    change j.hom (((t : R) * (s : R)) • y) = j.hom (u.hom z)
    rw [_root_.map_smul, mul_smul, hx, ← a, hz, _root_.map_smul]
  · intro x y hxy
    obtain ⟨s, hs⟩ := hv.exists_of_eq (show v.hom (i.hom x) = v.hom (i.hom y) by
      rw [a, a, hxy])
    refine ⟨s, hi ?_⟩
    change i.hom ((s : R) • x) = i.hom ((s : R) • y)
    rw [_root_.map_smul, _root_.map_smul]
    exact hs

private theorem kernelLocalizing {A B : (Spec R).Modules} (d : A ⟶ B)
    (ha : IsLocalizing (modulesSpecToSheaf.obj A))
    (hb : IsLocalizing (modulesSpecToSheaf.obj B)) :
    IsLocalizing (modulesSpecToSheaf.obj (kernel d)) := by
  intro r
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen r
  let res (M : (Spec R).Modules) :=
    (modulesSpecToSheaf.obj M).obj.map U.leTop.op
  let F := sectionsAt R ⊤
  let G := sectionsAt R U
  refine localKernel (F.map (kernel.ι d)) (F.map d) (G.map (kernel.ι d)) (G.map d)
    (res (kernel d)) (res A) (res B)
    ((ModuleCat.mono_iff_injective _).mp (mono_of_isLimit_fork (KernelFork.mapIsLimit _ (kernelIsKernel d) F)))
    ((ModuleCat.mono_iff_injective _).mp (mono_of_isLimit_fork (KernelFork.mapIsLimit _ (kernelIsKernel d) G)))
    (exactAt d _) (exactAt d _)
    ((modulesSpecToSheaf.map (kernel.ι d)).hom.naturality U.leTop.op).symm
    ((modulesSpecToSheaf.map d).hom.naturality U.leTop.op).symm (ha r) (hb r) ?_
  rintro ⟨_, n, rfl⟩
  change IsUnit (algebraMap R (Module.End R (G.obj (kernel d))) (r ^ n))
  rw [map_pow]
  exact ((kernel d).isUnit_algebraMap_end_of_le_basicOpen r le_rfl).pow n

private def freeSections (R : CommRingCat.{0}) (n : ℕ) :
    ModuleCat.of R (Fin n →₀ R) ≅ (sectionsAt R ⊤).obj (trivialBundle (Spec R) n) :=
  tilde.isoTop _ ≪≫ (sectionsAt R ⊤).mapIso (tildeFinsupp (R := R) (Fin n))

private theorem bundleOfEquations [IsNoetherianRing R]
    (hd : ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M 2)
    {E : (Spec R).Modules} (h : HasEquations E) : AffineBundle E := by
  obtain ⟨m, n, d, ⟨e⟩⟩ := h
  let F := sectionsAt R ⊤
  have hp (k : ℕ) : Projective (F.obj (trivialBundle (Spec R) k)) :=
    Projective.of_iso (freeSections R k)
      (ModuleCat.projective_of_categoryTheory_projective _)
  have hm := hp m
  have hn := hp n
  have hpK : Projective (F.obj (kernel d)) :=
    Projective.of_iso (PreservesKernel.iso F d).symm (secondSyzygy hd (F.map d))
  have hf : Module.Finite R (F.obj (trivialBundle (Spec R) m)) :=
    Module.Finite.equiv (freeSections R m).toLinearEquiv
  have hinj : Mono (F.map (kernel.ι d)) :=
    mono_of_isLimit_fork (KernelFork.mapIsLimit _ (kernelIsKernel d) F)
  have hl (k : ℕ) : IsLocalizing (modulesSpecToSheaf.obj (trivialBundle (Spec R) k)) :=
    (isIso_fromTildeΓ_iff_isLocalizing _).mp (by
      apply isIso_fromTildeΓ_iff.mpr
      exact ⟨_, ⟨tildeFinsupp (R := R) (Fin k)⟩⟩)
  have hiso := (isIso_fromTildeΓ_iff_isLocalizing _).mpr (kernelLocalizing d (hl m) (hl n))
  exact ⟨F.obj (kernel d), Module.Finite.of_injective (F.map (kernel.ι d)).hom
    ((ModuleCat.mono_iff_injective _).mp hinj),
    ModuleCat.projective_of_module_projective _, ⟨e ≪≫ (asIso (kernel d).fromTildeΓ).symm⟩⟩

private theorem equationsOfSplit {E : X.Modules} {n : ℕ}
    (i : E ⟶ trivialBundle X n) (r : trivialBundle X n ⟶ E)
    (h : i ≫ r = 𝟙 E) : HasEquations E := by
  let d := 𝟙 (trivialBundle X n) - r ≫ i
  have hi : i ≫ d = 0 := by
    unfold d
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, h,
      Category.id_comp, sub_self]
  have hk := kernel.condition d
  change kernel.ι d ≫ (𝟙 _ - r ≫ i) = 0 at hk
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hk
  refine ⟨n, n, d, ⟨⟨kernel.lift d i hi, kernel.ι d ≫ r, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, kernel.lift_ι, h]
  · apply (cancel_mono (kernel.ι d)).mp
    rw [Category.assoc, kernel.lift_ι, Category.assoc, ← hk, Category.id_comp]

/- 仿射目标上的有限生成投射模是有限自由模的直和项。
开浸入的推前全忠实，故分裂可以提升回源概形。 -/
private theorem equationsOfOpen (f : X ⟶ Spec R) [IsOpenImmersion f]
    [IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)]
    {E : X.Modules} (h : AffineBundle ((pushforward f).obj E)) : HasEquations E := by
  obtain ⟨P, hf, hp, ⟨e⟩⟩ := h
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := P)
  let q := Finsupp.linearCombination R s
  obtain ⟨l, hl⟩ := q.exists_rightInverse_of_surjective
    ((Finsupp.range_linearCombination R).trans hs)
  let a : P ⟶ ModuleCat.of R (Fin n →₀ R) := ModuleCat.ofHom l
  let b : ModuleCat.of R (Fin n →₀ R) ⟶ P := ModuleCat.ofHom q
  have hab : a ≫ b = 𝟙 P := ModuleCat.hom_ext hl
  let F := pushforward f
  let T : ModuleCat.{0} R ⥤ (Spec R).Modules := tilde.functor R
  change F.obj E ≅ T.obj P at e
  let u : T.obj (ModuleCat.of R (Fin n →₀ R)) ≅ F.obj (trivialBundle X n) :=
    tildeFinsupp (R := R) (Fin n) ≪≫ (pushFree f n).symm
  let i : F.obj E ⟶ F.obj (trivialBundle X n) := e.hom ≫ T.map a ≫ u.hom
  let r : F.obj (trivialBundle X n) ⟶ F.obj E := u.inv ≫ T.map b ≫ e.inv
  refine equationsOfSplit (F.preimage i) (F.preimage r) (F.map_injective ?_)
  rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_id]
  unfold i r
  rw [Category.assoc, Category.assoc, u.hom_inv_id_assoc, ← T.map_comp_assoc, hab,
    T.map_id, Category.id_comp, e.hom_inv_id]

namespace Plane

/- 对 A[t] 模 M 构造正合列 0 → M[t] → M[t] → M → 0。
首个非零映射是形式变量乘法减去系数上的 t 作用。对两个变量依次使用该列，
并利用多项式扩张的平坦性，得到任意 k[x,y] 模的投射维数上界。 -/

open Polynomial PolynomialModule TensorProduct
variable (A : Type) [CommRing A] (M : Type) [AddCommGroup M] [Module A M]
    [Module A[X] M] [IsScalarTower A A[X] M]

private def act : PolynomialModule A M →ₗ[A[X]] M where
  toFun p := PolynomialModule.eval (Polynomial.X : A[X]) (PolynomialModule.map A[X] LinearMap.id p)
  map_add' p q := by simp
  map_smul' f p := by
    rw [PolynomialModule.map_smul, PolynomialModule.eval_smul, Polynomial.eval_map, ← Polynomial.aeval_def,
      Polynomial.aeval_X_left_apply, RingHom.id_apply]

private lemma act_single (n : ℕ) (m : M) :
    act A M (single A n m) = (Polynomial.X : A[X]) ^ n • m := by simp [act]

private def stepMap : PolynomialModule A M →ₗ[A[X]] PolynomialModule A M where
  toFun p := (Polynomial.X : A[X]) • p -
    PolynomialModule.map A (Algebra.lsmul A A M (Polynomial.X : A[X])) p
  map_add' p q := by simp [smul_add, sub_add_sub_comm]
  map_smul' f p := by
    rw [PolynomialModule.map_smul, RingHom.id_apply, smul_sub, smul_comm]
    simp

private lemma step_single (n : ℕ) (m : M) :
    stepMap A M (single A n m) =
      single A (n+1) m - single A n ((Polynomial.X : A[X]) • m) := by
  simp only [stepMap, LinearMap.coe_mk, AddHom.coe_mk, map_single, Algebra.lsmul_apply]
  rw [← Polynomial.monomial_one_one_eq_X, monomial_smul_single, one_smul, Nat.add_comm]

private lemma step_injective : Function.Injective (stepMap A M) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  change (Polynomial.X : A[X]) • p - PolynomialModule.map A (Algebra.lsmul A A M (Polynomial.X : A[X])) p = 0 at h
  rw [sub_eq_zero] at h
  by_contra hp
  have hne := Finsupp.support_nonempty_iff.mpr (mt PolynomialModule.coeff_eq_zero.mp hp)
  let n := p.coeff.support.max' hne
  have hn : p.coeff n ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne)
  have hnext : p.coeff (n+1) = 0 := by
    by_contra hh
    exact (Nat.not_succ_le_self n) (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hh))
  have eq := congrArg (fun q : PolynomialModule A M => q.coeff (n+1)) h
  change ((Polynomial.X : A[X]) • p).coeff (n+1) = (Polynomial.X : A[X]) • p.coeff (n+1) at eq
  rw [← Polynomial.monomial_one_one_eq_X, monomial_smul_apply, if_pos (by omega),
    Nat.add_sub_cancel, one_smul, hnext, smul_zero] at eq
  exact hn eq

private lemma act_step : Function.Exact (stepMap A M) (act A M) := by
  have zero (p : PolynomialModule A M) : act A M (stepMap A M p) = 0 := by
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | single n m => rw [step_single, map_sub, act_single, act_single, pow_succ, mul_smul, sub_self]
  have red (p : PolynomialModule A M) :
      p - lsingle A 0 (act A M p) ∈ LinearMap.range (stepMap A M) := by
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hp hq
    | single n m =>
      induction n generalizing m with
      | zero =>
        rw [act_single, pow_zero, one_smul]
        change single A 0 m - single A 0 m ∈ _
        rw [sub_self]
        exact Submodule.zero_mem _
      | succ n ih =>
        have a := Submodule.add_mem _ (LinearMap.mem_range_self (stepMap A M) (single A n m))
          (ih ((Polynomial.X : A[X]) • m))
        rw [step_single, sub_add_sub_cancel, act_single] at a
        rw [act_single, pow_succ, mul_smul]
        exact a
  intro p
  constructor
  · intro h
    have a := red p
    rw [h, map_zero, sub_zero] at a
    exact a
  · rintro ⟨x, rfl⟩
    exact zero x

private lemma act_surj : Function.Surjective (act A M) := by
  intro m
  exact ⟨single A 0 m, by rw [act_single, pow_zero, one_smul]⟩

private theorem pdStep {D N L : Type} [CommRing D] [AddCommGroup N] [Module D N]
    [AddCommGroup L] [Module D L] (i : N →ₗ[D] N) (q : N →ₗ[D] L)
    (h : Function.Exact i q) (hi : Function.Injective i) (hq : Function.Surjective q)
    (n : ℕ) (hn : HasProjectiveDimensionLT (ModuleCat.of D N) n) :
    HasProjectiveDimensionLT (ModuleCat.of D L) (n + 1) := by
  let S := ModuleCat.shortComplexOfCompEqZero i q (LinearMap.ext h.apply_apply_eq_zero)
  have hs : S.ShortExact := ModuleCat.shortComplex_shortExact S h hi hq
  exact hs.hasProjectiveDimensionLT_X₃ n hn
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of D N) n (n + 1) (by omega))

private lemma pdTwoVars (k : Type) [Field k] (V : ModuleCat.{0} (Polynomial (Polynomial k))) :
    HasProjectiveDimensionLE V 2 := by
  let : Module k[X] V := Module.compHom V (algebraMap k[X] (Polynomial k[X]))
  have : IsScalarTower k[X] (Polynomial k[X]) V := .of_compHom _ _ _
  let : Module k V := Module.compHom V (algebraMap k k[X])
  have : IsScalarTower k k[X] V := .of_compHom _ _ _
  apply pdStep (stepMap k[X] V) (act k[X] V) (act_step k[X] V)
    (step_injective k[X] V) (act_surj k[X] V) 2
  let B := Polynomial k[X]
  have hf : Module.Free k[X] (PolynomialModule k V) :=
    Module.Free.of_equiv (polynomialTensorProductLEquivPolynomialModule k V)
  have hbase : Projective (ModuleCat.of B (B ⊗[k[X]] PolynomialModule k V)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  have hmid : HasProjectiveDimensionLT (ModuleCat.of B (B ⊗[k[X]] V)) 2 :=
    pdStep ((stepMap k V).baseChange B) ((act k V).baseChange B)
      (Module.Flat.lTensor_exact B (act_step k V))
      (Module.Flat.lTensor_preserves_injective_linearMap _ (step_injective k V))
      (LinearMap.lTensor_surjective B (act_surj k V)) 1
      (projective_iff_hasProjectiveDimensionLT_one.mp hbase)
  exact hasProjectiveDimensionLT_of_iso
    (polynomialTensorProductLEquivPolynomialModule k[X] V).toModuleIso 2

end Plane

namespace Hartogs

/- 在 D(r) 上验证延拓。截面在 D(rx) 和 D(ry) 上可分别清分母。
由 x 为素元且不整除 y，可消去 x 的幂，最终只需以 r 的幂作分母。 -/

open PrimeSpectrum
variable [IsDomain R]

private def D (a : R) : (Spec R).Opens := basicOpen a

private instance algD (a : R) : Algebra R Γ(Spec R, D a) :=
  StructureSheaf.openAlgebra R (.op (basicOpen a))

private instance locD (a : R) : IsLocalization.Away a Γ(Spec R, D a) :=
  StructureSheaf.IsLocalization.to_basicOpen R a

private lemma inhabitedBasic {a : R} (ha : a ≠ 0) :
    Nonempty (basicOpen a : (Spec R).Opens) := by
  exact ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, ha⟩⟩

private lemma clear {V : (Spec R).Opens} {a : R} (ha : a ≠ 0)
    (hle : basicOpen a ≤ V) (s : Γ(Spec R, V)) :
    ∃ (n : ℕ) (c : R), s * algebraMap R Γ(Spec R, V) a ^ n =
      algebraMap R Γ(Spec R, V) c := by
  let ρ : Γ(Spec R, V) →+* Γ(Spec R, D a) := ((Spec R).presheaf.map (homOfLE hle).op).hom
  obtain ⟨n, c, h⟩ := IsLocalization.Away.surj (S := Γ(Spec R, D a)) a (ρ s)
  refine ⟨n, c, @map_injective_of_isIntegral (Spec R) _ _ _ (homOfLE hle) (inhabitedBasic ha) _ _ ?_⟩
  change ρ (s * algebraMap R Γ(Spec R, V) a ^ n) = ρ (algebraMap R Γ(Spec R, V) c)
  rw [map_mul, map_pow]
  exact h

private lemma cancelDenom {T : Type} [CommRing T] [IsDomain T] (φ : R →+* T)
    (hinj : Function.Injective φ) {x y r : R} (hx : Prime x) (hxy : ¬ x ∣ y)
    {s : T} {n m : ℕ} {a b : R} (ha : s * φ (r*x)^n = φ a) (hb : s * φ (r*y)^m = φ b) :
    ∃ c : R, s * φ r ^ (n+m) = φ c := by
  have h : a * (r*y)^m = b * (r*x)^n := by
    apply hinj
    rw [map_mul, map_mul, map_pow, map_pow, ← ha, ← hb, mul_right_comm]
  have hd : x^n ∣ a * r^m * y^m := by
    rw [mul_assoc, ← mul_pow, h, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨c, hc⟩ := hx.pow_dvd_of_dvd_mul_right n (fun t => hxy (hx.dvd_of_dvd_pow t)) hd
  refine ⟨c, mul_right_cancel₀ (pow_ne_zero n (show φ x ≠ 0 from fun h =>
    hx.ne_zero (hinj (h.trans (map_zero φ).symm)))) ?_⟩
  rw [map_mul, mul_pow] at ha
  calc
    _ = (s * (φ r ^ n * φ x ^ n)) * φ r ^ m := by rw [pow_add]; ring
    _ = _ := by rw [ha, ← map_pow, ← map_mul, hc, map_mul, map_pow, mul_comm]

private lemma extendBasic {r x y : R} (hr : r ≠ 0) (hx : Prime x) (hxy : ¬ x ∣ y)
    {V : (Spec R).Opens} (hV : V ≤ basicOpen r)
    (h₁ : basicOpen (r*x) ≤ V) (h₂ : basicOpen (r*y) ≤ V) :
    Function.Bijective ((Spec R).presheaf.map (homOfLE hV).op) := by
  have hne := inhabitedBasic (mul_ne_zero hr hx.ne_zero)
  have hVne : Nonempty V := ⟨⟨_, h₁ (Classical.choice hne).property⟩⟩
  have hi : Function.Injective (algebraMap R Γ(Spec R, V)) := by
    intro a b hab
    exact IsLocalization.injective Γ(Spec R, D (r*x))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hr hx.ne_zero))
      (congrArg ((Spec R).presheaf.map (homOfLE h₁).op) hab)
  refine ⟨map_injective_of_isIntegral _ _, fun s => ?_⟩
  obtain ⟨n, a, ha⟩ := clear (mul_ne_zero hr hx.ne_zero) h₁ s
  obtain ⟨m, b, hb⟩ := clear (mul_ne_zero hr (show y ≠ 0 from fun h => hxy (h ▸ dvd_zero x))) h₂ s
  obtain ⟨c, hc⟩ := cancelDenom _ hi hx hxy ha hb
  let ρ : Γ(Spec R, D r) →+* Γ(Spec R, V) := ((Spec R).presheaf.map (homOfLE hV).op).hom
  let ψ := algebraMap R Γ(Spec R, D r)
  have hu : IsUnit (ψ r ^ (n+m)) := (IsLocalization.Away.algebraMap_isUnit (S := Γ(Spec R, D r)) r).pow _
  obtain ⟨z, hz⟩ := (show ψ r ^ (n+m) ∣ ψ c from hu.dvd)
  refine ⟨z, (hu.map ρ).mul_right_cancel ?_⟩
  change ρ z * ρ (ψ r ^ (n+m)) = s * ρ (ψ r ^ (n+m))
  rw [← map_mul, mul_comm z, ← hz, map_pow ρ]
  exact hc.symm

private def O (Z : Scheme.{0}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

private theorem structureIso {x y : R} (hx : Prime x) (hxy : ¬ x ∣ y)
    (U : (Spec R).Opens) (hU : U = basicOpen x ⊔ basicOpen y) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit U.ι.toRingCatSheafHom) := by
  let φ : O (Spec R) ⟶
      (pushforward U.ι).obj (O U.toScheme) :=
    SheafOfModules.unitToPushforwardObjUnit U.ι.toRingCatSheafHom
  change IsIso φ
  rw [← isIso_iff_of_reflects_iso φ (modulesSpecToSheaf (R := R))]
  refine TopCat.Sheaf.isIso_iff_isIso_basis (φ := modulesSpecToSheaf.map φ)
    isBasis_basic_opens (fun r => ?_)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  suffices ∀ (W : (Spec R).Opens), W = basicOpen r → Function.Bijective (U.ι.app W) from
    this _ rfl
  intro W hW
  rw [Scheme.Opens.ι_app]
  suffices ∀ (V : (Spec R).Opens) (hV : V ≤ W), V = U ⊓ W →
      Function.Bijective ((Spec R).presheaf.map (homOfLE hV).op) by
    apply this
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  intro V hV he
  by_cases hr : r = 0
  · have hw0 : W = ⊥ := hW.trans (hr.symm ▸ basicOpen_zero)
    have hvw : V = W := by rw [he, hw0, inf_bot_eq]
    clear he
    subst V
    have hid : (homOfLE hV).op = 𝟙 (Opposite.op W) := Subsingleton.elim _ _
    rw [hid]
    exact ConcreteCategory.bijective_of_isIso _
  · subst W
    apply extendBasic hr hx hxy hV
    · exact (basicOpen_mul (R := R) r x).le.trans
        ((le_inf (inf_le_right.trans le_sup_left) inf_le_left).trans
          (show (basicOpen x ⊔ basicOpen y) ⊓ basicOpen r ≤ V from
            (he.trans (congrArg (· ⊓ basicOpen r) hU)).ge))
    · exact (basicOpen_mul (R := R) r y).le.trans
        ((le_inf (inf_le_right.trans le_sup_right) inf_le_left).trans
          (show (basicOpen x ⊔ basicOpen y) ⊓ basicOpen r ≤ V from
            (he.trans (congrArg (· ⊓ basicOpen r) hU)).ge))

end Hartogs

end MO484404

theorem OMA.solution : type_of% @OMA.S_mo_484404_c2.main := by
  constructor
  · intro R hR hd X f hf
    exact ⟨MO484404.equationsOfEmbeddings,
      fun h E hE => MO484404.bundleOfEquations hd (MO484404.pushEquations f (h E hE)),
      fun _ h E hE => MO484404.equationsOfOpen f (h E hE)⟩
  · intro k hk U
    have hO := MO484404.Hartogs.structureIso (R := planeRing k)
      (x := (Polynomial.X : Polynomial (Polynomial k)))
      (y := Polynomial.C (Polynomial.X : Polynomial k)) Polynomial.prime_X
      (by simp [Polynomial.X_dvd_iff]) U rfl
    refine ⟨hO, fun E _ => ⟨MO484404.equationsOfOpen U.ι, fun h => ?_⟩⟩
    have : IsNoetherianRing (planeRing k) :=
      inferInstanceAs (IsNoetherianRing (Polynomial (Polynomial k)))
    exact MO484404.bundleOfEquations (R := planeRing k) (MO484404.Plane.pdTwoVars k)
      (MO484404.pushEquations U.ι h)
