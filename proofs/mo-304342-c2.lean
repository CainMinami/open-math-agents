import OMAStatements.S_mo_304342_c2
open OMA.S_mo_304342_c2 Module
open scoped nonZeroDivisors
noncomputable section

private theorem dimKer {R : Type} [Field R] (A : Matrix (Fin 4) (Fin 6) R)
    (ha : LinearIndependent R A.row) : finrank R (LinearMap.ker A.mulVecLin) = 2 := by
  have t := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + _ = _ at t
  rw [ha.rank_matrix] at t
  simp at t
  omega

private abbrev Z6 := Fin 6 → ℤ
private abbrev inc := Pi.algebraMap (Fin 6) ℤ ℝ
private def K (A : Mat) := ((V A).restrictScalars ℤ).comap inc
private def liftK (A : Mat) : K A →ₗ[ℤ] V A :=
  (inc.comp (K A).subtype).codRestrict ((V A).restrictScalars ℤ) (fun x => x.property)

set_option maxHeartbeats 800000 in
private theorem lower (A : Mat) (ha : LinearIndependent ℚ A.row) :
    2 ≤ finrank ℤ (K A) := by
  let b := finBasisOfFinrankEq ℚ _ (dimKer A ha)
  let v := fun i => (b i).val
  have hv : LinearIndependent ℚ v :=
    b.linearIndependent.map' (LinearMap.ker A.mulVecLin).subtype (LinearMap.ker_eq_bot.mpr (LinearMap.ker A.mulVecLin).injective_subtype)
  have hr : LinearIndependent ℝ (fun i => algebraMap ℚ ℝ ∘ v i) :=
    linearIndependent_algebraMap_comp_iff.mpr hv
  have clearDen : ∀ i, ∃ u : ℝˣ, ∃ z : K A,
      inc z.val = u • (algebraMap ℚ ℝ ∘ v i) := by
    intro i
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ (v i)
    unfold IsLocalization.IsInteger at hd
    choose z hz using hd
    have dn : (d.val : ℝ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero d.property)
    let u := Units.mk0 (d.val : ℝ) dn
    have eq : inc z = u • (algebraMap ℚ ℝ ∘ v i) := by
      funext j
      have hj := hz j
      simp [zsmul_eq_mul] at hj
      change (z j : ℝ) = (d.val : ℝ) * (v i j : ℝ)
      exact_mod_cast hj
    refine ⟨u, ⟨z, ?_⟩, eq⟩
    change inc z ∈ V A
    rw [eq]
    apply (V A).smul_mem (u : ℝ)
    change (A.map (algebraMap ℚ ℝ)).mulVec (algebraMap ℚ ℝ ∘ v i) = 0
    have hi : A.mulVec (v i) = 0 := (b i).property
    funext j
    rw [← RingHom.map_mulVec, hi]
    simp
  choose u z hz using clearDen
  have li : LinearIndependent ℝ (inc ∘ (K A).subtype ∘ z) := by
    rw [show inc ∘ (K A).subtype ∘ z = u • (fun i => algebraMap ℚ ℝ ∘ v i) from funext hz]
    exact hr.units_smul u
  have lz : LinearIndependent ℤ z := by
    apply LinearIndependent.of_comp (inc.comp (K A).subtype)
    exact li.restrict_scalars (by simp [Function.Injective])
  simpa using lz.fintype_card_le_finrank

set_option maxHeartbeats 800000 in
private theorem integralBasis (A : Mat) (ha : LinearIndependent ℚ A.row) :
    ∃ b : Basis (Fin 2) ℝ (V A), (Submodule.span ℤ (Set.range b) : Set (V A)) = L A := by
  have dr : finrank ℝ (V A) = 2 :=
    dimKer (A.map (algebraMap ℚ ℝ)) ((linearIndependent_algebraMap_comp_iff (S := ℝ) (v := A.row)).mpr ha)
  have transfer : ∀ {n : ℕ} (b : Basis (Fin n) ℤ (K A)),
      LinearIndependent ℝ (liftK A ∘ b) := by
    intro n b
    apply LinearIndependent.of_comp (V A).subtype
    have h : LinearIndependent ℤ ((K A).subtype ∘ b) :=
      b.linearIndependent.map' (K A).subtype (LinearMap.ker_eq_bot.mpr (K A).injective_subtype)
    exact (linearIndependent_algebraMap_comp_iff (S := ℝ) (v := (K A).subtype ∘ b)).mpr h
  have dk : finrank ℤ (K A) = 2 := by
    have h := (transfer (finBasis ℤ (K A))).fintype_card_le_finrank
    rw [Fintype.card_fin, dr] at h
    exact le_antisymm h (lower A ha)
  let b := finBasisOfFinrankEq ℤ _ dk
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (transfer b) (by simp [dr]), ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank, Set.range_comp, ← Submodule.map_span,
    b.span_eq, Submodule.map_top]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, fun i => rfl⟩
  · rintro ⟨z, hz⟩
    have e : inc z = x.val := funext fun i => (hz i).symm
    exact ⟨⟨z, show inc z ∈ V A from e.symm ▸ x.property⟩, Subtype.ext e⟩

private theorem moveSpan {A B : Mat} (f : V A ≃ₗ[ℝ] V B)
    (b : Basis (Fin 2) ℝ (V A)) (d : Basis (Fin 2) ℝ (V B))
    (hd : ∀ i, f (b i) = d i) :
    (Submodule.span ℤ (Set.range d) : Set (V B)) =
      f '' (Submodule.span ℤ (Set.range b) : Set (V A)) := by
  let F := f.toLinearMap.restrictScalars ℤ
  have he : ⇑d = F ∘ b := funext fun i => (hd i).symm
  rw [he, Set.range_comp, ← Submodule.map_span]
  rfl

private theorem forward {A B : Mat} {g h : Form} (e : Iso A B g h) :
    grams A g ⊆ grams B h := by
  rintro G ⟨b, hb, hg⟩
  obtain ⟨f, hf, hp⟩ := e
  refine ⟨b.map f, ?_, fun i j => (hg i j).trans (hp _ _)⟩
  rw [moveSpan f b _ (fun i => rfl), hb]
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  simp [← hf]

private theorem classify {A B : Mat} (b : Basis (Fin 2) ℝ (V A))
    (hb : (Submodule.span ℤ (Set.range b) : Set (V A)) = L A)
    (g h : Form) : Iso A B g h ↔ grams A g = grams B h := by
  constructor
  · intro e
    refine Set.Subset.antisymm (forward e) (forward ?_)
    obtain ⟨f, hf, hp⟩ := e
    exact ⟨f.symm, fun y => by simpa using (hf (f.symm y)).symm,
      fun x y => by simpa using (hp (f.symm x) (f.symm y)).symm⟩
  · intro e
    have m : (fun i j => g (b i).val (b j).val) ∈ grams B h :=
      e ▸ (show (fun i j => g (b i).val (b j).val) ∈ grams A g from ⟨b, hb, fun _ _ => rfl⟩)
    obtain ⟨d, hd, hg⟩ := m
    let f := b.equiv d (Equiv.refl _)
    have fb : ∀ i, f (b i) = d i := by simp [f]
    refine ⟨f, ?_, ?_⟩
    · rw [moveSpan f b d fb, hb] at hd
      intro x
      rw [← hd]
      simp
    · let l := (V A).subtype
      let r := (V B).subtype.comp f.toLinearMap
      have eq : (g.comp l).compl₂ l = (h.comp r).compl₂ r := by
        apply b.ext
        intro i
        apply b.ext
        intro j
        change g (b i).val (b j).val = h (f (b i)).val (f (b j)).val
        rw [fb, fb]
        exact hg i j
      exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun eq x) y

private theorem stdPos : positive euclid := by
  refine ⟨fun x y => dotProduct_comm x y, fun x hx => ?_⟩
  change 0 < x ⬝ᵥ x
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

private theorem unitBound {A : Mat} (x : V A) (hx : x ∈ L A) (hn : x ≠ 0) :
    1 ≤ euclid x.val x.val := by
  obtain ⟨z, hz⟩ := hx
  have e : euclid x.val x.val = ((z ⬝ᵥ z : ℤ) : ℝ) := by
    change x.val ⬝ᵥ x.val = _
    simp [dotProduct, hz]
  have hp := stdPos.2 x.val (fun h => hn (Subtype.ext h))
  rw [e] at hp ⊢
  have p : 0 < z ⬝ᵥ z := by exact_mod_cast hp
  exact_mod_cast (show (1 : ℤ) ≤ z ⬝ᵥ z by omega)

theorem OMA.solution : type_of% @OMA.S_mo_304342_c2.main := by
  refine ⟨stdPos, ?_⟩
  intro A ha
  obtain ⟨b, hb⟩ := integralBasis A ha
  refine ⟨⟨fun i j => euclid (b i).val (b j).val, b, hb, fun _ _ => rfl⟩,
    ?_, fun B _ g h _ _ => classify b hb g h⟩
  let x := b 0
  have hx : x ∈ L A := by
    rw [← hb]
    exact Submodule.subset_span (Set.mem_range_self 0)
  have hn : x ≠ 0 := b.ne_zero 0
  let c := euclid x.val x.val + 1
  have hc : 1 < c := by unfold c; linarith [unitBound x hx hn]
  have cp : 0 < c := by linarith
  refine ⟨c, hc, ⟨fun u v => congrArg (c * ·) (stdPos.1 u v),
    fun u hu => mul_pos cp (stdPos.2 u hu)⟩, ?_⟩
  rintro ⟨f, hf, hp⟩
  have h := unitBound (f x) ((hf x).mp hx) ((map_ne_zero_iff f f.injective).mpr hn)
  have t : euclid x.val x.val = c * euclid (f x).val (f x).val := hp x x
  have s := le_mul_of_one_le_right cp.le h
  rw [← t] at s
  unfold c at s
  linarith
