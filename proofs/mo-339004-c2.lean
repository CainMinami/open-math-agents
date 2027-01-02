import OMAStatements.S_mo_339004_c2
open OMA.S_mo_339004_c2
open scoped TensorProduct
open Submodule
section
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (v : ℕ → V)

private theorem independent : LinearIndependent K (f ∘ cols f v) := by
  classical
  rw [linearIndependent_iff']
  intro s g h i hi
  by_contra hn
  let t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
  let j := t.max' ht
  have hj : j ∈ t := t.max'_mem ht
  have hj0 := (Finset.mem_filter.mp hj).2
  have hz : ∑ k ∈ t, g k • (f ∘ cols f v) k = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_) h
    intro k hk hk'
    have he : g k = 0 := by
      by_contra hh
      exact hk' (Finset.mem_filter.mpr ⟨hk, hh⟩)
    rw [he, zero_smul]
  rw [← Finset.add_sum_erase _ _ hj, add_eq_zero_iff_eq_neg] at hz
  apply j.property
  have hm : g j • (f ∘ cols f v) j ∈ span K ((f ∘ v) '' Set.Iio j.val) := by
    rw [hz]
    apply neg_mem
    apply sum_mem
    intro k hk
    obtain ⟨hne, hkt⟩ := Finset.mem_erase.mp hk
    exact smul_mem _ _ (subset_span ⟨k.val, show k < j from
      lt_of_le_of_ne (Finset.le_max' t k hkt) hne, rfl⟩)
  simpa [smul_smul, hj0, cols] using (smul_mem _ (g j)⁻¹ hm)

private theorem covered (hv : span K (Set.range v) = ⊤) :
    LinearMap.range f ≤ LinearMap.range (Finsupp.linearCombination K (f ∘ cols f v)) := by
  rw [Finsupp.range_linearCombination, LinearMap.range_eq_map, ← hv, Submodule.map_span,
    ← Set.range_comp, span_le]
  rintro _ ⟨i,rfl⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : Pivot f v i
    · exact subset_span ⟨⟨i,hi⟩, rfl⟩
    · unfold Pivot at hi
      refine span_le.mpr ?_ (show f (v i) ∈ span K ((f ∘ v) '' Set.Iio i) from not_not.mp hi)
      rintro _ ⟨j,hj,rfl⟩
      exact ih j hj

private theorem stepBack {U : Type} [AddCommGroup U] [Module K U]
    (hv : span K (Set.range v) = ⊤) (p : U →ₗ[K] W)
    (hp : ∀ x, p x ∈ LinearMap.range f) :
    IsLinearMap K (fun x => back f v (p x)) ∧ ∀ x, f (back f v (p x)) = p x := by
  let A := Finsupp.linearCombination K (f ∘ cols f v)
  have inj : Function.Injective A := independent f v
  have eq (x : U) : A (Function.invFun A (p x)) = p x :=
    Function.invFun_eq (covered f v hv (hp x))
  unfold back
  constructor
  · constructor
    · intro x y
      rw [← map_add]
      apply congrArg (Finsupp.linearCombination K (cols f v))
      apply inj
      rw [map_add A, eq, eq, eq, map_add]
    · intro c x
      rw [← map_smul]
      apply congrArg (Finsupp.linearCombination K (cols f v))
      apply inj
      rw [map_smul A, eq, eq, map_smul]
  · intro x
    rw [Finsupp.apply_linearCombination]
    exact eq x
end

section
variable {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
  {m : ℕ} (b : Module.Basis (Fin m) K G)

private theorem words (u : UniversalEnvelopingAlgebra K G) :
    u ∈ span K (Set.range (word b)) := by
  let q := UniversalEnvelopingAlgebra.mkAlgHom K G
  have sur : Function.Surjective q := RingCon.mkₐ_surjective _
  obtain ⟨a,rfl⟩ := sur u
  induction a using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ _ (subset_span ⟨[], rfl⟩)
  | ι x =>
    change UniversalEnvelopingAlgebra.ι K x ∈ _
    have hx : x ∈ span K (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      apply subset_span
      exact ⟨[i], by simp [word]⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact smul_mem _ _ hx
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy =>
    rw [map_mul]
    generalize q x = a at hx ⊢
    generalize q y = c at hy ⊢
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨l,rfl⟩ := hx
      obtain ⟨k,rfl⟩ := hy
      exact subset_span ⟨l ++ k, by simp [word]⟩
    | zero_left => rw [zero_mul]; exact zero_mem _
    | zero_right => rw [mul_zero]; exact zero_mem _
    | add_left _ _ _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | add_right _ _ _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact smul_mem _ _ h
    | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact smul_mem _ _ h

private theorem generators (n : ℕ) : span K (Set.range (gen b n)) = ⊤ := by
  rw [eq_top_iff]
  intro z hz
  clear hz
  change (⋀[K]^n G) ⊗[K] UniversalEnvelopingAlgebra K G at z
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add _ _ h k => exact add_mem h k
  | tmul x u =>
    have hx : x ∈ span K (exteriorPower.ιMulti K n '' {a | Set.range a ⊆ Set.range b}) := by
      rw [exteriorPower.ιMulti_span_of_span K n G b.span_eq]
      trivial
    have hu := words b u
    induction hx, hu using Submodule.span_induction₂ with
    | mem_mem x u hx hu =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨l,rfl⟩ := hu
      choose c hc using (fun i => (show Set.range a ⊆ Set.range b from ha)
        (Set.mem_range_self i))
      have he : b ∘ c = a := funext hc
      apply subset_span
      refine ⟨Encodable.encode (c,l), ?_⟩
      simp [gen, he]
    | zero_left => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | zero_right => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add_left _ _ _ _ _ _ ha hb => rw [TensorProduct.add_tmul]; exact add_mem ha hb
    | add_right _ _ _ _ _ _ ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb
    | smul_left _ _ _ _ _ h => rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]; exact smul_mem _ _ h
    | smul_right _ _ _ _ _ h => rw [TensorProduct.tmul_smul]; exact smul_mem _ _ h
end

theorem OMA.solution : type_of% @OMA.S_mo_339004_c2.main := by
  intro K G _ _ _ _ d ε _ hε _ _ hex m b
  have aug (t : K) : d 0 (delta b d 0 t) = t := by
    rw [delta, map_smul, hε, map_one]
    exact mul_one t
  have nextStep (n : ℕ) (lin : IsLinearMap K (delta b d n))
      (sec : ∀ x, d n (delta b d n (d n x)) = d n x) :
      IsLinearMap K (delta b d (n+1)) ∧
      ∀ x, d (n+1) (delta b d (n+1) x) + delta b d n (d n x) = x := by
    let p : CE K G (n+1) →ₗ[K] CE K G (n+1) :=
      { toFun := fun x => x - delta b d n (d n x)
        map_add' := by
          intro x y
          rw [map_add, lin.map_add]
          exact add_sub_add_comm x y (delta b d n (d n x)) (delta b d n (d n y))
        map_smul' := by
          intro c x
          rw [map_smul, lin.map_smul, RingHom.id_apply, smul_sub] }
    have hp (x) : p x ∈ LinearMap.range (d (n+1)) := by
      rw [hex, LinearMap.mem_ker]
      change d n (x - delta b d n (d n x)) = 0
      rw [map_sub, sec, sub_self]
    obtain ⟨hl,he⟩ := stepBack (U := CE K G (n+1)) (d (n+1)) (gen b (n+1)) (generators b (n+1)) p hp
    rw [delta]
    refine ⟨hl, fun x => ?_⟩
    exact (eq_sub_iff_add_eq.mp (show d (n+1) (back (d (n+1)) (gen b (n+1)) (p x)) =
      x - delta b d n (d n x) from he x))
  have aux (n : ℕ) : IsLinearMap K (delta b d n) ∧
      ∀ x, d n (delta b d n (d n x)) = d n x := by
    induction n with
    | zero =>
      refine ⟨?_, fun x => aug _⟩
      rw [delta]
      exact ⟨fun x y => add_smul x y _, fun c x => mul_smul c x _⟩
    | succ n ih =>
      obtain ⟨hl, he⟩ := nextStep n ih.1 ih.2
      refine ⟨hl, fun x => ?_⟩
      have hz : d n (d (n+1) x) = 0 := by
        rw [← LinearMap.mem_ker, ← hex]
        exact ⟨x,rfl⟩
      simpa only [hz, ih.1.map_zero, add_zero] using he (d (n+1) x)
  refine ⟨fun _ => independent _ _, ?_, fun n => (aux n).1, aug,
    fun n => (nextStep n (aux n).1 (aux n).2).2⟩

  intro n y hy
  obtain ⟨c,hc⟩ := covered (d n) (gen b n) (generators b n) hy
  refine ⟨c,hc,fun a ha => ?_⟩
  have hinj : Function.Injective (Finsupp.linearCombination K (d n ∘ cols (d n) (gen b n))) :=
    independent _ _
  exact hinj (ha.trans hc.symm)
