import OMAStatements.S_mo_185834_c2

open scoped Manifold ContDiff
open Module Bundle Function TopologicalSpace
open OMA.S_mo_185834_c2

noncomputable section
namespace SecondOrder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- 对 J 及其在 im J 上的限制分别使用秩零化度定理。后者的像和核均同构于 ker J。 -/
private theorem dimension [FiniteDimensional ℝ E] (A : Module.End ℝ E)
    (h : LinearMap.range (A.comp A) = LinearMap.ker A) : 3 ∣ finrank ℝ E := by
  have sub : LinearMap.ker A ≤ LinearMap.range A := by
    rw [← h]
    exact LinearMap.range_comp_le_range _ _
  have hr := (A.domRestrict (LinearMap.range A)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, h,
      LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe sub).finrank_eq] at hr
  have ht := A.finrank_range_add_finrank_ker
  exact ⟨finrank ℝ (LinearMap.ker A), by omega⟩

private theorem transport {F : Type} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (A : Module.End ℝ F)
    (h : LinearMap.range (A.comp A) = LinearMap.ker A) :
    let B := e.symm.toLinearMap.comp (A.comp e.toLinearMap)
    LinearMap.range (B.comp B) = LinearMap.ker B := by
  intro B
  ext v
  have hv := SetLike.ext_iff.mp h (e v)
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply] at hv ⊢
  constructor
  · rintro ⟨w, rfl⟩
    simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [show A (A (A (e w))) = 0 from LinearMap.mem_ker.mp (h ▸
      (show A (A (e w)) ∈ LinearMap.range (A.comp A) from ⟨e w, rfl⟩)), map_zero]
  · intro hv'
    have hz : A (e v) = 0 := by simpa [B] using congrArg e hv'
    obtain ⟨w, hw⟩ := hv.mpr hz
    exact ⟨e.symm w, by simp [B, hw]⟩

private theorem model [FiniteDimensional ℝ E] (hd : 3 ∣ finrank ℝ E) :
    ∃ A : Module.End ℝ E, LinearMap.range (A.comp A) = LinearMap.ker A := by
  obtain ⟨k, hk⟩ := hd
  let V := Fin k → ℝ
  let S : Module.End ℝ (V × V × V) :=
    { toFun := fun v => (0, v.1, v.2.1)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let e : E ≃ₗ[ℝ] (V × V × V) := LinearEquiv.ofFinrankEq _ _ (by
    simp [V, finrank_prod, hk]; omega)
  refine ⟨_, transport e S ?_⟩
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨w, h⟩
    rw [← h]
    rfl
  · intro h
    change ((0, x, y) : V × V × V) = 0 at h
    simp at h
    exact ⟨(z, 0, 0), by simp [S, h.1, h.2]⟩

/- 从圆群出发，每次取直积使维数增加一，并保留紧致性与连通性。 -/
private theorem torus (n : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (G : Type) (_ : TopologicalSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : CompactSpace G) (_ : ConnectedSpace G) (_ : ChartedSpace H G) (_ : Group G)
      (_ : LieGroup I ∞ G), finrank ℝ E = n + 1 := by
  induction n with
  | zero =>
    exact ⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, inferInstance,
      EuclideanSpace ℝ (Fin 1), inferInstance, 𝓡 1, inferInstance,
      Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, by simp⟩
  | succ n ih =>
    obtain ⟨E, e₁, e₂, e₃, H, t, I, b, G, tG, hG, sG, cG, kG, aG, gG, lG, hd⟩ := ih
    exact ⟨E × EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, inferInstance,
      ModelProd H (EuclideanSpace ℝ (Fin 1)), inferInstance, I.prod (𝓡 1), inferInstance,
      G × Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, by simp [finrank_prod, hd]⟩

variable {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

private def push (g x : G) : Module.End ℝ E :=
  (mfderiv I I (fun y => g * y) x).toLinearMap

private theorem undo (g x : G) (v : E) :
    push I g⁻¹ (g * x) (push I g x v) = v := by
  have h : (fun y : G => g⁻¹ * y) ∘ (fun y => g * y) = id := by
    funext y; simp
  have he : mfderiv I I ((fun y : G => g⁻¹ * y) ∘ (fun y => g * y)) x =
      ContinuousLinearMap.id ℝ E := by rw [h, mfderiv_id]; rfl
  rw [mfderiv_comp (I' := I) _ ((contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp))] at he
  exact DFunLike.congr_fun he v

private def frame (x : G) : E ≃ₗ[ℝ] E :=
  { push I x⁻¹ x with
    invFun := push I x 1
    left_inv := fun v => by simpa using undo I x⁻¹ x v
    right_inv := fun v => by simpa using undo I x 1 v }

/- 对群乘法取切映射，在第一分量代入零向量，得到依赖于群元素的左平移微分。 -/
private theorem smoothPush {a : TangentBundle I G → G}
    {u : TangentBundle I G → TangentBundle I G}
    (ha : ContMDiff I.tangent I ∞ a) (hu : ContMDiff I.tangent I.tangent ∞ u) :
    ContMDiff I.tangent I.tangent ∞ (fun p =>
      (⟨a p * (u p).1, push I (a p) (u p).1 (u p).2⟩ : TangentBundle I G)) := by
  let z : G → TangentBundle I G := fun g => ⟨g, 0⟩
  have hz : ContMDiff I I.tangent ∞ z := contMDiff_zeroSection _ _
  let pair := (equivTangentBundleProd I G I G).symm
  have hp : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞ pair :=
    contMDiff_equivTangentBundleProd_symm
  have hm := (contMDiff_mul I ∞ (G := G)).contMDiff_tangentMap (m := ∞) (by simp)
  have h := hm.comp (hp.comp ((hz.comp ha).prodMk hu))
  convert! h using 1
  funext p
  simp only [Function.comp_apply, tangentMap, pair, z]
  rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
  let D : E →L[ℝ] E := mfderiv I I (fun x => x * (u p).1) (a p)
  let v := push I (a p) (u p).1 (u p).2
  have heq : v = D 0 + v := by rw [map_zero, zero_add]
  exact congrArg (fun w : E => (⟨a p * (u p).1, w⟩ : TangentBundle I G)) heq

private theorem fixedFiber (x : G) (f : TangentBundle I G → E) :
    ContMDiff I.tangent I.tangent ∞
        (fun p => (⟨x, f p⟩ : TangentBundle I G)) ↔
      ContMDiff I.tangent 𝓘(ℝ, E) ∞ f := by
  have h (v : E) :
      (trivializationAt E (TangentSpace I) x (⟨x, v⟩ : TangentBundle I G)).2 = v :=
    congrArg Prod.snd ((tangentBundleCore I G).localTrivAt_apply_mk x v)
  unfold ContMDiff
  apply forall_congr'
  intro p
  rw [contMDiffAt_totalSpace]
  simp only [h, contMDiffAt_const, true_and]

omit [Group G] [LieGroup I ∞ G] in
private theorem mkEq {x y : G} (h : x = y) (v : E) :
    (⟨x, v⟩ : TangentBundle I G) = ⟨y, v⟩ := by subst y; rfl

/- 先左移到单位元的切空间，作用 A，再移回原点所在的纤维。 -/
private theorem smoothField [FiniteDimensional ℝ E] (A : Module.End ℝ E) :
    ContMDiff I.tangent I.tangent ∞ (fun p : TangentBundle I G =>
      (⟨p.1, (frame I p.1).symm (A (frame I p.1 p.2))⟩ : TangentBundle I G)) := by
  have hp : ContMDiff I.tangent I ∞ (fun p : TangentBundle I G => p.1) :=
    contMDiff_proj (TangentSpace I)
  have hi : ContMDiff I.tangent 𝓘(ℝ, E) ∞
      (fun p : TangentBundle I G => push I p.1⁻¹ p.1 p.2) := by
    apply (fixedFiber I 1 _).mp
    convert! smoothPush I hp.inv contMDiff_id using 1
    funext p
    exact mkEq I (inv_mul_cancel p.1).symm (push I p.1⁻¹ p.1 p.2)
  have ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ A :=
    (LinearMap.toContinuousLinearMap A).contDiff.contMDiff
  have hb := (fixedFiber I 1 _).mpr (ha.comp hi)
  convert! smoothPush I hp hb using 1
  funext p
  exact mkEq I (mul_one p.1).symm (push I p.1 1 (A (push I p.1⁻¹ p.1 p.2)))

private theorem onGroup [FiniteDimensional ℝ E] (hd : 3 ∣ finrank ℝ E) :
    HasSecondOrderAlmostTangent I G := by
  obtain ⟨A, hA⟩ := model hd
  refine ⟨fun x => (frame I x).symm.toLinearMap.comp (A.comp (frame I x).toLinearMap),
    smoothField I A, fun x => transport (frame I x) A hA⟩

private theorem classify (n : ℕ) (hn : 0 < n) : Occurs n ↔ 3 ∣ n := by
  constructor
  · rintro ⟨E, e₁, e₂, e₃, H, t, I, b, M, tM, hM, sM, cM, kM, aM, mM, hd, J, _, hj⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    rw [← hd]
    exact dimension (E := E) (J x) (hj x)
  · intro h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨E, e₁, e₂, e₃, H, t, I, b, G, tG, hG, sG, cG, kG, aG, gG, lG, hd⟩ := torus m
    exact ⟨E, e₁, e₂, e₃, H, t, I, b, G, tG, hG, sG, cG, kG, aG, inferInstance,
      hd, onGroup I (by rw [hd]; exact h)⟩

end SecondOrder

theorem OMA.solution : type_of% @OMA.S_mo_185834_c2.main := by
  refine ⟨SecondOrder.classify, fun p => ?_⟩
  constructor
  · intro hp
    have h := hp 3 (by decide)
    rw [SecondOrder.classify _ (by omega), SecondOrder.classify _ (by decide)] at h
    omega
  · intro hp n hn
    rw [SecondOrder.classify _ (by omega), SecondOrder.classify _ hn]
    omega

end
