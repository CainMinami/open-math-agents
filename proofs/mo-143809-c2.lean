import OMAStatements.S_mo_143809_c2

open PiTensorProduct UniformSpace

namespace ProjectivePowers

variable {K : Type} [NormedField K] {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace K F] {n : ℕ}

section Closed
variable [CompleteSpace K]

-- 直接用距离估计，以便也能处理平凡赋值。
private theorem closedLine (x : E) :
    IsClosed (Submodule.span K {x} : Set E) := by
  by_cases h : x = 0
  · simp [h]
  let l := LinearMap.toSpanSingleton K E x
  have he (a : K) : ‖l a‖ = ‖x‖ * ‖a‖ := by
    change ‖a • x‖ = _
    rw [norm_smul, mul_comm]
  obtain ⟨c, hc⟩ := (antilipschitzWith_iff_exists_mul_le_norm (f := l)).2
    ⟨‖x‖, norm_pos_iff.mpr h, fun a => (he a).ge⟩
  rw [Submodule.span_singleton_eq_range]
  exact hc.isClosed_range
    (AddMonoidHomClass.lipschitz_of_bound l ‖x‖ fun a => (he a).le).uniformContinuous

private theorem closedFG (V : Submodule K E) (hV : V.FG) : IsClosed (V : Set E) := by
  refine Submodule.fg_sup_span_induction (motive := fun W _ => IsClosed (W : Set E))
    ?_ ?_ V hV
  · simp
  intro W x _ hW
  let : IsClosed (W : Set E) := hW
  rw [← Submodule.comap_map_mkQ, Submodule.map_span, Set.image_singleton]
  exact (closedLine (K := K) (W.mkQ x)).preimage W.continuous_mkQ

-- 在直积中除去 (i d, -f d) 生成的有限维子空间。商映射在 F 上仍为单射。
private theorem glue [CompleteSpace E] [CompleteSpace F]
    {D : Type} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (i : D →ₗ[K] E) (hi : Function.Injective i) (f : D →ₗ[K] F) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace K G) (_ : CompleteSpace G)
      (j : F →ₗ[K] G) (q : E →ₗ[K] G),
      Function.Injective j ∧ (∀ y, ‖j y‖ ≤ ‖y‖) ∧ (∀ z, ‖q z‖ ≤ ‖z‖) ∧
      ∀ d, q (i d) = j (f d) := by
  let S := LinearMap.range (i.prod (-f))
  have hs : S.FG := by
    unfold S
    rw [← Submodule.map_top]
    exact (Module.Finite.fg_top (R := K) (M := D)).map _
  let : IsClosed (S : Set (E × F)) := closedFG S hs
  let j := S.mkQ.comp (LinearMap.inr K E F)
  let q := S.mkQ.comp (LinearMap.inl K E F)
  refine ⟨(E × F) ⧸ S, inferInstance, inferInstance, inferInstance, j, q, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨d, hd⟩ := (Submodule.Quotient.eq S (x := (0, a)) (y := (0, b))).mp hab
    change (i d, -f d) = (0, a) - (0, b) at hd
    have hd0 : d = 0 := hi (by simpa using congrArg Prod.fst hd)
    have h : (0 : F) = a - b := by simpa [hd0] using congrArg Prod.snd hd
    exact sub_eq_zero.mp h.symm
  · intro y
    exact (Submodule.Quotient.norm_mk_le S (0, y)).trans (by simp [Prod.norm_def])
  · intro z
    exact (Submodule.Quotient.norm_mk_le S (z, 0)).trans (by simp [Prod.norm_def])
  · intro d
    apply (Submodule.Quotient.eq S (x := (i d, 0)) (y := (0, f d))).mpr
    exact ⟨d, by simp⟩

end Closed

private theorem inclInjective (V : Submodule K E) :
    Function.Injective (PiTensorProduct.map (fun _ : Fin n => V.subtype)) := by
  obtain ⟨r, hr⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have h := PiTensorProduct.map_comp (fun _ : Fin n => r) (fun _ => V.subtype)
  simp only [hr, map_id] at h
  exact Function.LeftInverse.injective
    (show Function.LeftInverse (PiTensorProduct.map (fun _ : Fin n => r))
      (PiTensorProduct.map (fun _ => V.subtype)) from fun x => DFunLike.congr_fun h.symm x)

-- 每个代数张量只涉及有限多个向量。
private theorem finiteSupport (t : PiTensorProduct K (fun _ : Fin n => E)) :
    ∃ V : Submodule K E, V.FG ∧ ∀ W : Submodule K E, V ≤ W →
      t ∈ LinearMap.range (PiTensorProduct.map (fun _ : Fin n => W.subtype)) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    refine ⟨Submodule.span K (Set.range x), Submodule.fg_span (Set.finite_range x), ?_⟩
    intro W hW
    let y : Fin n → W := fun i => ⟨x i, hW (Submodule.subset_span (Set.mem_range_self i))⟩
    refine ⟨a • tprod K y, ?_⟩
    rw [map_smul, map_tprod]
    rfl
  | add a b ha hb =>
    obtain ⟨V, hV, va⟩ := ha
    obtain ⟨U, hU, ub⟩ := hb
    exact ⟨V ⊔ U, hV.sup hU, fun W hW =>
      Submodule.add_mem _ (va W (le_sup_left.trans hW)) (ub W (le_sup_right.trans hW))⟩

-- 沿用 Mathlib 中 norm_eval_le_projectiveSeminorm 的下确界论证，改用显式范数界。
private theorem liftBound (g : MultilinearMap K (fun _ : Fin n => E) F)
    (hg : ∀ x, ‖g x‖ ≤ ∏ i, ‖x i‖) (t : PiTensorProduct K (fun _ : Fin n => E)) :
    ‖lift g t‖ ≤ ‖t‖ := by
  rw [PiTensorProduct.norm_def]
  refine le_ciInf fun ⟨p, hp⟩ => ?_
  change ‖lift g t‖ ≤ projectiveSeminormAux p
  rw [← (mem_lifts_iff t p).mp hp, ← List.sum_map_hom, ← Multiset.sum_coe]
  grw [norm_multiset_sum_le]
  simp only [projectiveSeminormAux]
  refine List.Forall₂.sum_le_sum ?_
  simpa [norm_smul] using
    fun (a : K) (m : Fin n → E) (_ : (a, m) ∈ p.toList) =>
      mul_le_mul_of_nonneg_left (hg m) (norm_nonneg a)

end ProjectivePowers

open ProjectivePowers

theorem OMA.solution : type_of% @OMA.S_mo_143809_c2.main := by
  intro K _ _ E _ _ _
  constructor
  · intro proper n hn V _ F _ _ _ f
    let T := PiTensorProduct K (fun _ : Fin n => E)
    let c : T →ₗᵢ[K] Completion T := Completion.toComplₗᵢ
    have hc : Function.Injective c := by
      intro x y h
      apply sub_eq_zero.mp
      apply proper n hn
      change ‖x - y‖ = 0
      rw [← c.norm_map, map_sub, h, sub_self, norm_zero]
    let i := PiTensorProduct.map (fun _ : Fin n => V.subtype)
    obtain ⟨G, hG, hKG, hcomp, j, q, hj, hbj, hbq, hq⟩ :=
      glue (c.toLinearMap.comp i) (hc.comp (inclInjective V)) (lift f)
    let g := (q.comp c.toLinearMap).compMultilinearMap
      (tprod K : MultilinearMap K (fun _ : Fin n => E) T)
    refine ⟨G, hG, hKG, hcomp, j, g, hj, hbj, ?_, ?_⟩
    · intro x
      change ‖q (c (tprod K x))‖ ≤ _
      exact (hbq _).trans ((c.norm_map _).le.trans (projectiveSeminorm_tprod_le x))
    · intro x
      have hi : i (tprod K x) = tprod K (fun k => (x k : E)) :=
        PiTensorProduct.map_tprod (fun _ : Fin n => V.subtype) x
      have he := hq (tprod K x)
      rw [LinearMap.comp_apply, hi, lift.tprod] at he
      exact he
  · intro extend n hn t ht
    change ‖t‖ = 0 at ht
    obtain ⟨V, hV, hmem⟩ := finiteSupport t
    have : FiniteDimensional K V := (Submodule.fg_iff_finiteDimensional V).mp hV
    obtain ⟨u, hu⟩ := hmem V le_rfl
    by_contra hne
    -- 在 V 的张量幂上选取能检测 u 的代数线性泛函。
    have hu0 : u ∉ (⊥ : Submodule K (PiTensorProduct K (fun _ : Fin n => V))) := by
      rw [Submodule.mem_bot]
      intro h
      exact hne (hu.symm.trans (by rw [h, map_zero]))
    obtain ⟨l, hl, _⟩ := Submodule.exists_le_ker_of_notMem hu0
    let f := l.compMultilinearMap (tprod K)
    obtain ⟨G, hG, hKG, hcomp, j, g, hj, _, hg, he⟩ := extend n hn V K f
    have hlin : (lift g).comp (PiTensorProduct.map (fun _ : Fin n => V.subtype)) =
        j.comp l := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_tprod, lift.tprod]
      exact he x
    have hz : lift g t = 0 := norm_le_zero_iff.mp ((liftBound g hg t).trans ht.le)
    apply hl
    apply hj
    rw [map_zero, ← LinearMap.comp_apply, ← hlin, LinearMap.comp_apply, hu, hz]
