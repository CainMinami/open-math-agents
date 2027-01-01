import OMAStatements.S_mo_436293_c2

namespace OMA.S_mo_436293_c2

open Equiv Submodule Module.End
open scoped Function

variable {n : ℕ} {μ ν : Shape n}

private theorem rel_mul (μ : Shape n) (a b : Sn n) (x : Tabloid μ) :
    relabel μ (a * b) x = relabel μ a (relabel μ b x) := by
  apply Subtype.ext
  funext i
  simp [relabel]

private theorem act_mul (μ : Shape n) (a b : Sn n) (v : M μ) :
    act μ (a * b) v = act μ a (act μ b v) := by
  rfl

private theorem act_one (μ : Shape n) (v : M μ) : act μ 1 v = v := by
  rfl

private theorem act_tab (μ : Shape n) (a : Sn n) (x : Tabloid μ) :
    act μ a (tab μ x) = tab μ (relabel μ a x) := by
  classical
  have H (y : Tabloid μ) : tab μ y = EuclideanSpace.single y (1 : ℂ) :=
    EuclideanSpace.basisFun_apply _ _ y
  rw [H, H]
  exact EuclideanSpace.piLpCongrLeft_single _ _ _

private theorem applyX (μ : Shape n) (i : Fin n) (v : M μ) :
    X μ i v = ∑ k ∈ Finset.Iio i, act μ (swap k i) v := by
  rw [X, LinearMap.sum_apply]
  rfl

private theorem symX (μ : Shape n) (i : Fin n) : (X μ i).IsSymmetric := by
  apply LinearMap.isSymmetric_sum
  intro k _ x y
  change inner ℂ (act μ (swap k i) x) y = inner ℂ x (act μ (swap k i) y)
  rw [LinearIsometryEquiv.inner_map_eq_flip]
  have h : (act μ (swap k i)).symm y = act μ (swap k i) y := by
    apply (act μ (swap k i)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← act_mul, swap_mul_self, act_one]
  rw [h]

/- 对 j 之前的换位，右边求和指标随该换位重新编号。 -/
private theorem commute_lt (μ : Shape n) {i j : Fin n} (h : i < j) :
    Commute (X μ i) (X μ j) := by
  show X μ i * X μ j = X μ j * X μ i
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply, Module.End.mul_apply, applyX μ i, applyX μ i, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkj := lt_trans (Finset.mem_Iio.mp hk) h
  rw [applyX, applyX, map_sum]
  refine Finset.sum_equiv (swap k i) ?_ ?_
  · intro l
    simp only [Finset.mem_Iio]
    by_cases hk' : l = k
    · subst l; simp [h, hkj]
    by_cases hi' : l = i
    · subst l; simp [h, hkj]
    rw [swap_apply_of_ne_of_ne hk' hi']
  · intro l _
    rw [← act_mul, ← act_mul, mul_swap_eq_swap_mul,
      swap_apply_of_ne_of_ne hkj.ne' h.ne']

private theorem complete (μ : Shape n) : ⨆ χ, weight μ χ = ⊤ := by
  apply LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (symX μ)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact commute_lt μ h
  · exact (commute_lt μ h).symm

private theorem proj_mem (μ : Shape n) (χ : Fin n → ℂ) (v : M μ) :
    proj μ χ v ∈ weight μ χ := starProjection_apply_mem _ _

private theorem proj_eq {χ ψ : Fin n → ℂ} {v : M μ} (hv : v ∈ weight μ ψ) :
    proj μ χ v = if χ = ψ then v else 0 := by
  classical
  change (weight μ χ).starProjection v = _
  split
  · next h => subst χ; exact starProjection_eq_self_iff.mpr hv
  · next h =>
      have hz : (weight μ χ).orthogonalProjectionOnto v = 0 := by
        apply orthogonalProjectionOnto_eq_zero_iff.mpr
        apply (mem_orthogonal _ _).mpr
        intro u hu
        exact LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces (symX μ)
          h ⟨u, hu⟩ ⟨v, hv⟩
      rw [starProjection_apply, hz]
      rfl

private theorem eigen {χ : Fin n → ℂ} {v : M μ} (hv : v ∈ weight μ χ) (i : Fin n) :
    X μ i v = χ i • v :=
  mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i)

private theorem natural (f : M μ →ₗ[ℂ] M ν)
    (hf : ∀ a x, f (act μ a x) = act ν a (f x)) (χ : Fin n → ℂ) (v : M μ) :
    proj ν χ (f v) = f (proj μ χ v) := by
  have hv : v ∈ ⨆ ψ, weight μ ψ := by rw [complete]; trivial
  refine Submodule.iSup_induction (weight μ)
    (motive := fun x => proj ν χ (f x) = f (proj μ χ x)) hv ?_ ?_ ?_
  · intro ψ x hx
    have hfx : f x ∈ weight ν ψ := by
      apply (Submodule.mem_iInf _).mpr
      intro i
      apply mem_eigenspace_iff.mpr
      rw [← map_smul, ← eigen hx i, applyX, applyX, map_sum]
      exact Finset.sum_congr rfl fun k _ => (hf _ _).symm
    rw [proj_eq hfx, proj_eq hx]
    split <;> simp
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

private theorem reconstruct (μ : Shape n) (x : M μ) :
    ∃ s : Finset (Fin n → ℂ), ∀ t : Finset (Fin n → ℂ), s ⊆ t →
      ∑ χ ∈ t, proj μ χ x = x := by
  classical
  have hx : x ∈ ⨆ ψ, weight μ ψ := by rw [complete]; trivial
  refine Submodule.iSup_induction (weight μ)
    (motive := fun x => ∃ s : Finset (Fin n → ℂ), ∀ t : Finset (Fin n → ℂ), s ⊆ t →
      ∑ χ ∈ t, proj μ χ x = x) hx ?_ ?_ ?_
  · intro ψ x hx
    refine ⟨{ψ}, fun t ht => ?_⟩
    have hψ := ht (Finset.mem_singleton_self ψ)
    simp [fun χ => proj_eq (χ := χ) hx, hψ]
  · exact ⟨∅, by simp⟩
  · intro x y hx hy
    obtain ⟨s, hs⟩ := hx
    obtain ⟨u, hu⟩ := hy
    refine ⟨s ∪ u, fun t ht => ?_⟩
    simp only [map_add, Finset.sum_add_distrib, hs t (Finset.union_subset_iff.mp ht).1,
      hu t (Finset.union_subset_iff.mp ht).2]

/- 同时重新编号不改变 James 同态的关联矩阵。 -/
private theorem incident_iff (T : SSYT μ ν) (a : Sn n) (x : Tabloid μ) (y : Tabloid ν) :
    incident T (relabel μ a x) (relabel ν a y) ↔ incident T x y := by
  constructor
  · rintro ⟨g, hg, hy⟩
    refine ⟨a⁻¹ * g, ?_, ?_⟩
    · apply (relabel μ a).injective
      rw [← rel_mul, mul_inv_cancel_left, hg]
    · apply (relabel ν a).injective
      rw [← rel_mul, mul_inv_cancel_left, hy]
  · rintro ⟨g, rfl, rfl⟩
    exact ⟨a * g, rel_mul _ _ _ _, rel_mul _ _ _ _⟩

private theorem james_act (T : SSYT μ ν) (a : Sn n) (v : M μ) :
    james T (act μ a v) = act ν a (james T v) := by
  classical
  have h : (james T).comp (act μ a).toLinearEquiv.toLinearMap =
      (act ν a).toLinearEquiv.toLinearMap.comp (james T) := by
    apply (tab μ).ext
    intro x
    change james T (act μ a (tab μ x)) = act ν a (james T (tab μ x))
    rw [act_tab, james, Module.Basis.constr_basis, Module.Basis.constr_basis, map_sum]
    symm
    refine Fintype.sum_equiv (relabel ν a) _ _ fun y => ?_
    simp only [incident_iff, apply_ite (act ν a), map_zero, act_tab]
  exact DFunLike.congr_fun h v

private theorem james_proj (T : SSYT μ ν) (χ : Fin n → ℂ) (v : M μ) :
    proj ν χ (james T v) = james T (proj μ χ v) :=
  natural (james T) (james_act T) χ v


private theorem poly_mem (μ : Shape n) (g : Sn n) : poly μ g ∈ specht μ :=
  subset_span (Set.mem_range_self g)

private theorem stable (μ : Shape n) (a : Sn n) :
    (specht μ).map (act μ a).toLinearEquiv.toLinearMap = specht μ := by
  unfold specht
  rw [map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨a * g, act_mul μ a g _⟩
  · rintro ⟨g, rfl⟩
    refine ⟨poly μ (a⁻¹ * g), Set.mem_range_self _, ?_⟩
    change act μ a (poly μ (a⁻¹ * g)) = poly μ g
    unfold poly
    rw [← act_mul, mul_inv_cancel_left]

private theorem specht_proj (μ : Shape n) (χ : Fin n → ℂ) (g : Sn n) :
    proj μ χ (poly μ g) ∈ specht μ := by
  have h (a : Sn n) (x : M μ) :
      (specht μ).starProjection (act μ a x) = act μ a ((specht μ).starProjection x) := by
    have e := Submodule.starProjection_map_apply (act μ a) (specht μ) (act μ a x)
    simpa only [stable, LinearIsometryEquiv.symm_apply_apply] using e
  have e := natural (specht μ).starProjection.toLinearMap h χ (poly μ g)
  change proj μ χ ((specht μ).starProjection (poly μ g)) =
    (specht μ).starProjection (proj μ χ (poly μ g)) at e
  rw [starProjection_eq_self_iff.mpr (poly_mem μ g)] at e
  exact starProjection_eq_self_iff.mp e.symm

private theorem slice (T : SSYT μ ν) (χ : Fin n → ℂ) :
    weight ν χ ⊓ (specht μ).map (james T) =
      span ℂ (Set.range fun g => james T (proj μ χ (poly μ g))) := by
  apply le_antisymm
  · rintro x ⟨hx, y, hy, rfl⟩
    have e : james T (proj μ χ y) = james T y :=
      (james_proj T χ y).symm.trans (starProjection_eq_self_iff.mpr hx)
    rw [← e]
    have H : ((james T).comp (proj μ χ)) y ∈ (specht μ).map ((james T).comp (proj μ χ)) :=
      ⟨y, hy, rfl⟩
    rw [specht, map_span, ← Set.range_comp] at H
    exact H
  · apply span_le.mpr
    rintro _ ⟨g, rfl⟩
    refine ⟨?_, _, specht_proj μ χ g, rfl⟩
    change james T (proj μ χ (poly μ g)) ∈ weight ν χ
    rw [← james_proj]
    exact proj_mem _ _ _

private theorem tabs_span (ν : Shape n) : ⊤ ≤ span ℂ (tabCandidates ν) := by
  rw [← (tab ν).span_eq]
  apply span_le.mpr
  rintro _ ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := reconstruct ν (tab ν x)
  rw [← hs s (le_refl s)]
  exact Submodule.sum_mem _ fun χ _ => subset_span ⟨χ, x, rfl⟩

private theorem james_span (ν : Shape n) (F : ∀ μ : Shape n, SSYT μ ν → Prop) :
    span ℂ (jamesCandidates ν F) = jamesSum ν F := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨μ, T, hT, χ, g, rfl⟩
    exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem T
      (Submodule.mem_iSup_of_mem hT ⟨_, specht_proj μ χ g, rfl⟩))
  · refine iSup_le fun μ => iSup_le fun T => iSup_le fun hT => ?_
    rw [specht, map_span]
    apply span_le.mpr
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    obtain ⟨s, hs⟩ := reconstruct μ (poly μ g)
    rw [← hs s (le_refl s), map_sum]
    exact Submodule.sum_mem _ fun χ _ => subset_span ⟨μ, T, hT, χ, g, rfl⟩

end OMA.S_mo_436293_c2

open OMA.S_mo_436293_c2 Submodule

theorem OMA.solution : type_of% @OMA.S_mo_436293_c2.main := by
  intro n ν
  constructor
  · intro F
    obtain ⟨C, hC, hs, hi⟩ := exists_linearIndependent ℂ (jamesCandidates ν F)
    have hc : LinearIndepOn ℂ id C := hi
    obtain ⟨B, hb, hcb, hsp, hli⟩ := exists_linearIndepOn_id_extension hc
      (Set.subset_union_left (t := tabCandidates ν))
    refine ⟨B, C, hli, top_unique ?_, ?_, hcb, hC, hs.trans (james_span ν F), ?_⟩
    · exact (tabs_span ν).trans (span_le.mpr fun x hx => hsp (Or.inr hx))
    · intro v hv
      rcases hb hv with h | ⟨χ, x, rfl⟩
      · obtain ⟨μ, T, _, χ, g, rfl⟩ := hC h
        rw [← james_proj]
        exact ⟨χ, eigen (proj_mem _ _ _)⟩
      · exact ⟨χ, eigen (proj_mem _ _ _)⟩
    · exact fun _ hv => (hb hv.1).resolve_left hv.2
  · intro μ T χ
    exact ⟨james_proj T χ, specht_proj μ χ, slice T χ⟩
