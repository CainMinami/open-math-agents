import OMAStatements.S_mo_415983_c2

/- 下列坐标限制与基提取引理沿用 open-math-agents 的 proofs/mo-415983.lean。 -/
namespace Mo415983Proof

/-- Restriction linear map from a subspace `V ≤ (Fin n → ℝ)` to coordinates in a finset `S`. -/
private def restrictMap {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (S : Finset (Fin n)) :
    V →ₗ[ℝ] (S → ℝ) where
  toFun v i := v.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate evaluation functional `v ↦ v i` on `V`. -/
private def coordFun {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (i : Fin n) : Module.Dual ℝ V where
  toFun v := v.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If `v` is an extreme point of `[0, 1]^n ∩ V`, then the restriction map to its active
boundary coordinates `S(v) = {i | v i = 0 ∨ v i = 1}` is injective on `V`. -/
private lemma restrictMap_injective_of_extremePoint {n : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    {v : Fin n → ℝ}
    (hv : v ∈ Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ))))
    (S : Finset (Fin n)) (hS : ∀ i : Fin n, i ∈ S ↔ v i = 0 ∨ v i = 1) :
    Function.Injective (restrictMap V S) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra hw_ne
  have hv_icc : v ∈ Set.Icc (0 : Fin n → ℝ) 1 := hv.1.1
  have hv_V : v ∈ V := hv.1.2
  -- Pick `ε > 0` small enough that `v ± ε • w.1 ∈ [0, 1]^n`.
  have hcoord : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧
      0 ≤ v i + ε * w.1 i ∧ v i + ε * w.1 i ≤ 1 ∧
      0 ≤ v i - ε * w.1 i ∧ v i - ε * w.1 i ≤ 1 := by
    intro i
    by_cases hi : i ∈ S
    · have hwi : w.1 i = 0 := congr_fun hw ⟨i, hi⟩
      refine ⟨1, one_pos, ?_, ?_, ?_, ?_⟩
      · simpa [hwi] using hv_icc.1 i
      · simpa [hwi] using hv_icc.2 i
      · simpa [hwi] using hv_icc.1 i
      · simpa [hwi] using hv_icc.2 i
    · have h0 : 0 < v i := lt_of_le_of_ne (hv_icc.1 i) (fun h => hi ((hS i).mpr (Or.inl h.symm)))
      have h1 : v i < 1 := lt_of_le_of_ne (hv_icc.2 i) (fun h => hi ((hS i).mpr (Or.inr h)))
      let m := min (v i) (1 - v i)
      have hm : 0 < m := lt_min h0 (sub_pos.mpr h1)
      let ε := m / (|w.1 i| + 1)
      have hden : 0 < |w.1 i| + 1 := by positivity
      have hε_pos : 0 < ε := div_pos hm hden
      have hprod : |ε * w.1 i| ≤ m := by
        rw [abs_mul, abs_of_pos hε_pos]
        dsimp only [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        have h1' : m * |w.1 i| ≤ m * (|w.1 i| + 1) := by nlinarith
        exact h1'
      have hle_vi : |ε * w.1 i| ≤ v i := le_trans hprod (min_le_left _ _)
      have hle_1vi : |ε * w.1 i| ≤ 1 - v i := le_trans hprod (min_le_right _ _)
      have habs := abs_le.mp hle_vi
      have habs2 := abs_le.mp hle_1vi
      refine ⟨ε, hε_pos, ?_, ?_, ?_, ?_⟩ <;> linarith
  choose ε hε_pos hε_bound using hcoord
  let T : Finset ℝ := insert 1 (Finset.univ.image ε)
  have hT_nonempty : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ : ℝ := T.min' hT_nonempty
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact one_pos
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr'
      exact hε_pos i
  have hδ_le : ∀ i : Fin n, δ ≤ ε i := fun i =>
    Finset.min'_le T (ε i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ε (Finset.mem_univ i)))
  have hδ_bound : ∀ i : Fin n,
      0 ≤ v i + δ * w.1 i ∧ v i + δ * w.1 i ≤ 1 ∧
      0 ≤ v i - δ * w.1 i ∧ v i - δ * w.1 i ≤ 1 := by
    intro i
    have hle := hδ_le i
    have hεi := hε_pos i
    have hb := hε_bound i
    have ht0 : 0 ≤ δ / ε i := div_nonneg (le_of_lt hδ_pos) (le_of_lt hεi)
    have ht1 : δ / ε i ≤ 1 := (div_le_one hεi).mpr hle
    have hvi0 : 0 ≤ v i := hv_icc.1 i
    have hvi1 : v i ≤ 1 := hv_icc.2 i
    have hadd : v i + δ * w.1 i = (1 - δ / ε i) * v i + (δ / ε i) * (v i + ε i * w.1 i) := by
      field_simp [ne_of_gt hεi]; ring
    have hsub : v i - δ * w.1 i = (1 - δ / ε i) * v i + (δ / ε i) * (v i - ε i * w.1 i) := by
      field_simp [ne_of_gt hεi]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hadd]; nlinarith
    · rw [hadd]; nlinarith
    · rw [hsub]; nlinarith
    · rw [hsub]; nlinarith
  let x := v + δ • w.1
  let y := v - δ • w.1
  have hxK : x ∈ Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) :=
    ⟨⟨fun i => (hδ_bound i).1, fun i => (hδ_bound i).2.1⟩,
     V.add_mem hv_V (V.smul_mem δ w.2)⟩
  have hyK : y ∈ Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) :=
    ⟨⟨fun i => (hδ_bound i).2.2.1, fun i => (hδ_bound i).2.2.2⟩,
     V.sub_mem hv_V (V.smul_mem δ w.2)⟩
  have hv_mid : v ∈ openSegment ℝ x y := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    dsimp only [x, y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hxv : x = v := hv.2 hxK hyK hv_mid
  have hδw : δ • w.1 = 0 := by
    have : v + δ • w.1 = v + 0 := by simpa [x] using hxv
    exact add_left_cancel this
  have hw0 : w.1 = 0 := (smul_eq_zero.mp hδw).resolve_left (ne_of_gt hδ_pos)
  exact hw_ne (Subtype.ext hw0)

/-- If `restrictMap V S` is injective and `finrank ℝ V = m`, then there exists a subset `I ⊆ S`
of cardinality `m` such that `restrictMap V I` is already injective. -/
private lemma exists_subset_card_injective {n m : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    (hm : Module.finrank ℝ V = m) (S : Finset (Fin n))
    (hinj : Function.Injective (restrictMap V S)) :
    ∃ I : Finset (Fin n), I ⊆ S ∧ I.card = m ∧ Function.Injective (restrictMap V I) := by
  classical
  have hspan : Submodule.span ℝ (Set.range (fun i : S => coordFun V i.1)) = ⊤ := by
    by_contra hne
    set W : Submodule ℝ (Module.Dual ℝ V) := Submodule.span ℝ (Set.range (fun i : S => coordFun V i.1))
    have hlt : Module.finrank ℝ W < Module.finrank ℝ (Module.Dual ℝ V) :=
      Submodule.finrank_lt hne
    have hdual_dim : Module.finrank ℝ (Module.Dual ℝ V) = Module.finrank ℝ V :=
      Subspace.dual_finrank_eq
    -- By dimension, the annihilator of `W` in `V` is nontrivial, giving a nonzero `v ∈ V`
    -- killed by all `coordFun V i` for `i ∈ S`.
    let evalMap : V →ₗ[ℝ] Module.Dual ℝ W :=
      { toFun := fun v =>
          { toFun := fun φ => φ.1 v
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_add' := fun v₁ v₂ => by ext φ; exact map_add φ.1 v₁ v₂
        map_smul' := fun c v => by ext φ; exact map_smul φ.1 c v }
    have hW_dual : Module.finrank ℝ (Module.Dual ℝ W) = Module.finrank ℝ W := by
      let bW := Module.Basis.ofVectorSpace ℝ W
      exact (Module.finrank_eq_card_basis bW.dualBasis).trans (Module.finrank_eq_card_basis bW).symm
    have hdim_lt : Module.finrank ℝ (Module.Dual ℝ W) < Module.finrank ℝ V := by
      rw [hW_dual, ← hdual_dim]
      exact hlt
    have hnot_inj : ¬ Function.Injective evalMap := by
      intro hev
      have hle := LinearMap.finrank_le_finrank_of_injective hev
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨v, hv_zero, hv_ne⟩ := hnot_inj
    have hv_restrict : restrictMap V S v = 0 := by
      funext ⟨i, hi⟩
      have hmem : coordFun V i ∈ W := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have h0 : evalMap v ⟨coordFun V i, hmem⟩ = 0 := by rw [hv_zero]; rfl
      exact h0
    have hv0 : v = 0 := hinj (hv_restrict.trans (map_zero _).symm)
    exact hv_ne hv0
  -- Extract a basis of `Module.Dual ℝ V` from `Set.range (fun i : S => coordFun V i.1)`.
  obtain ⟨t, ht_sub, ht_span, ht_indep⟩ :=
    exists_linearIndependent ℝ (Set.range (fun i : S => coordFun V i.1))
  rw [hspan] at ht_span
  let b : Module.Basis t ℝ (Module.Dual ℝ V) :=
    Module.Basis.mk ht_indep (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span])
  have ht_fin : t.Finite := (Set.finite_range (fun i : S => coordFun V i.1)).subset ht_sub
  have : Finite t := ht_fin.to_subtype
  let : Fintype t := Fintype.ofFinite t
  have ht_card : Fintype.card t = m := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Subspace.dual_finrank_eq, hm] at h1
    exact h1.symm
  choose idx hidx using fun φ : t => ht_sub φ.2
  have hidx_inj : Function.Injective idx := by
    intro φ₁ φ₂ heq
    apply Subtype.ext
    rw [← hidx φ₁, ← hidx φ₂, heq]
  let I : Finset (Fin n) := Finset.univ.image (fun φ : t => (idx φ).1)
  have hI_sub : I ⊆ S := by
    intro i hi
    obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hi
    exact (idx φ).2
  have hI_card : I.card = m := by
    have hinj' : Function.Injective (fun φ : t => (idx φ).1) :=
      fun φ₁ φ₂ h => hidx_inj (Subtype.ext h)
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, ht_card]
  have hI_inj : Function.Injective (restrictMap V I) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- Every basis vector of `Dual ℝ V` vanishes on `v`, so every linear functional vanishes on `v`.
    have hall : ∀ φ : Module.Dual ℝ V, φ v = 0 := by
      intro φ
      have hmem : φ ∈ Submodule.span ℝ (Set.range (b : t → Module.Dual ℝ V)) := by
        rw [b.span_eq]; trivial
      refine Submodule.span_induction (p := fun ψ _ => ψ v = 0)
        (fun ψ hψ => ?_)
        rfl
        (fun ψ₁ ψ₂ _ _ h1 h2 => by change ψ₁ v + ψ₂ v = 0; rw [h1, h2, add_zero])
        (fun c ψ _ h1 => by change c * ψ v = 0; rw [h1, mul_zero])
        hmem
      obtain ⟨u, rfl⟩ := hψ
      have hbu : b u = u.1 := Module.Basis.mk_apply _ _ u
      rw [hbu, ← hidx u]
      have hmemI : (idx u).1 ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ u)
      exact congr_fun hv ⟨(idx u).1, hmemI⟩
    by_contra hv_ne
    have hv1_ne : v.1 ≠ 0 := fun h => hv_ne (Subtype.ext h)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, v.1 i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv1_ne (funext h0)
    exact hi (hall (coordFun V i))
  exact ⟨I, hI_sub, hI_card, hI_inj⟩

private lemma genericObjective {n m : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    (hm : Module.finrank ℝ V = m) :
    ∃ f : Module.Dual ℝ V, ∀ I : Finset (Fin n), I.card = m →
      Function.Injective (restrictMap V I) →
      ∃ c : I → ℝ, (∀ i, c i ≠ 0) ∧ ∀ x : V, f x = ∑ i : I, x.val i.val * c i := by
  classical
  let B := {I : Finset (Fin n) // I.card = m ∧ Function.Injective (restrictMap V I)}
  let e (b : B) : V ≃ₗ[ℝ] (b.val → ℝ) :=
    LinearEquiv.ofInjectiveOfFinrankEq (restrictMap V b.val) b.property.2
      (by simp [hm, b.property.1])
  let d (p : Σ b : B, ↥b.val) : V := (e p.1).symm (Pi.single p.2 1)
  have hd (p : Σ b : B, ↥b.val) : d p ≠ 0 := by
    intro h
    have h' := congrArg (e p.1) h
    simp only [d, LinearEquiv.apply_symm_apply, map_zero] at h'
    simpa using congrFun h' p.2
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℝ V, ∀ p, f (d p) ≠ 0 :=
    Module.exists_dual_forall_apply_ne_zero d hd
  refine ⟨f, ?_⟩
  intro I hI hi
  let b : B := ⟨I, hI, hi⟩
  refine ⟨fun i => f (d ⟨b, i⟩), fun i => hf ⟨b, i⟩, ?_⟩
  intro x
  have hx : (∑ i : I, x.val i.val • d ⟨b, i⟩) = x := by
    apply (e b).injective
    rw [map_sum]
    funext j
    simp [d, Finset.sum_apply, Pi.single_apply, b, e, restrictMap]
    rfl
  calc
    f x = f (∑ i : I, x.val i.val • d ⟨b, i⟩) := congrArg f hx.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

private def signOf (b : Bool) : ℝ := if b then 1 else -1

private lemma smallSide {ι : Type} [Fintype ι] (u : ι → ℝ) (hu : ∀ i, u i ≠ 0) :
    ∃ (b : Bool) (s : Finset ι), s.card = Fintype.card ι / 2 ∧
      ∀ i ∉ s, 0 < signOf b * u i := by
  classical
  let t := Finset.univ.filter (fun i => u i < 0)
  by_cases h : t.card ≤ Fintype.card ι / 2
  · obtain ⟨s, hs, _, hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t)
      h (by rw [Finset.card_univ]; omega)
    refine ⟨true, s, hc, fun i hi => ?_⟩
    have hn : ¬ u i < 0 := fun hl => hi (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩))
    simpa [signOf] using lt_of_le_of_ne (le_of_not_gt hn) (hu i).symm
  · have h' : tᶜ.card ≤ Fintype.card ι / 2 := by rw [Finset.card_compl]; omega
    obtain ⟨s, hs, _, hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ tᶜ)
      h' (by rw [Finset.card_univ]; omega)
    refine ⟨false, s, hc, fun i hi => ?_⟩
    have ht : i ∈ t := by
      by_contra hn
      exact hi (hs (Finset.mem_compl.mpr hn))
    simpa [signOf] using (Finset.mem_filter.mp ht).2

private lemma increases (x y a : ℝ) (hx : x = 0 ∨ x = 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (ha : 0 < a * (1 - 2 * x)) (hne : x ≠ y) : x * a < y * a := by
  rcases hx with rfl | rfl
  · exact mul_lt_mul_of_pos_right (lt_of_le_of_ne hy.1 hne) (by linarith)
  · exact mul_lt_mul_of_neg_right (lt_of_le_of_ne hy.2 (Ne.symm hne)) (by linarith)

private lemma certificate {n m : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    (I : Finset (Fin n)) (hI : I.card = m) (hi : Function.Injective (restrictMap V I))
    (x : V) (hx : ∀ i : I, x.val i.val = 0 ∨ x.val i.val = 1)
    (f : Module.Dual ℝ V) (c : I → ℝ) (hc : ∀ i, c i ≠ 0)
    (hf : ∀ z : V, f z = ∑ i : I, z.val i.val * c i) :
    ∃ (J : Finset (Fin n)) (b : Bool), J.card = m / 2 ∧ J ⊆ I ∧
      ∀ y : V, y.val ∈ Set.Icc (0 : Fin n → ℝ) 1 → (∀ j ∈ J, x.val j = y.val j) →
        x ≠ y → signOf b * f x < signOf b * f y := by
  classical
  let u (i : I) := c i * (1 - 2 * x.val i.val)
  have hu (i : I) : u i ≠ 0 := by
    apply mul_ne_zero (hc i)
    rcases hx i with h | h <;> norm_num [h]
  obtain ⟨b, s, hs, hb⟩ := smallSide u hu
  refine ⟨s.image Subtype.val, b, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective, hs, Fintype.card_coe, hI]
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact i.property
  intro y hy he hne
  have hlt (i : I) (h : x.val i.val ≠ y.val i.val) :
      signOf b * (x.val i.val * c i) < signOf b * (y.val i.val * c i) := by
    have hn : i ∉ s := fun his => h (he _ (Finset.mem_image_of_mem _ his))
    have ha : 0 < signOf b * c i * (1 - 2 * x.val i.val) := by
      rw [mul_assoc]
      exact hb i hn
    rw [mul_left_comm, mul_left_comm (signOf b) (y.val i.val)]
    exact increases _ _ _ (hx i) ⟨hy.1 _, hy.2 _⟩ ha h
  rw [hf, hf, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : x.val i.val = y.val i.val
    · rw [h]
    · exact (hlt i h).le
  · have hex : ∃ i : I, x.val i.val ≠ y.val i.val := by
      by_contra! hall
      exact hne (hi (funext hall))
    obtain ⟨i, h⟩ := hex
    exact ⟨i, Finset.mem_univ _, hlt i h⟩

private lemma countVertices (n m : ℕ) (V : Submodule ℝ (Fin n → ℝ))
    (hm : Module.finrank ℝ V = m) :
    (Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)))).encard ≤
      ((n.choose (m / 2) * (2 ^ (m / 2) * 2) : ℕ) : ℕ∞) := by
  classical
  let E := Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)))
  let A := (Finset.univ : Finset (Fin n)).powersetCard (m / 2)
  let C := Σ J : ↥A, (↥J.val → Bool) × Bool
  have cardC : Fintype.card C = n.choose (m / 2) * (2 ^ (m / 2) * 2) := by
    change Fintype.card (Σ J : ↥A, (↥J.val → Bool) × Bool) = _
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _J : ↥A, (2 ^ (m / 2) * 2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro J _
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          (Finset.mem_powersetCard.mp J.property).2]
      _ = _ := by simp [A, Finset.card_powersetCard]
  obtain ⟨f, hf⟩ := genericObjective V hm
  let point (x : E) : V := ⟨x.val, x.property.1.2⟩
  let agrees (p : C) (x : E) : Prop :=
    ∀ i : ↥p.1.val, x.val i.val = if p.2.1 i then 1 else 0
  let cost (p : C) (x : E) := signOf p.2.2 * f (point x)
  have encode (x : E) : ∃ p : C, agrees p x ∧
      ∀ y : E, agrees p y → x ≠ y → cost p x < cost p y := by
    let S := Finset.univ.filter (fun i => x.val i = 0 ∨ x.val i = 1)
    have hS (i : Fin n) : i ∈ S ↔ x.val i = 0 ∨ x.val i = 1 := by simp [S]
    obtain ⟨I, hIS, hI, hi⟩ := exists_subset_card_injective V hm S
      (restrictMap_injective_of_extremePoint V x.property S hS)
    obtain ⟨c, hc, hfc⟩ := hf I hI hi
    obtain ⟨J, b, hJ, hJI, hmin⟩ := certificate V I hI hi (point x)
      (fun i => (hS _).mp (hIS i.property)) f c hc hfc
    let p : C := ⟨⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ⟩⟩,
      fun i => decide (x.val i.val = 1), b⟩
    have hpx : agrees p x := by
      intro i
      rcases (hS _).mp (hIS (hJI i.property)) with h | h <;> simp [p, h]
    refine ⟨p, hpx, ?_⟩
    intro y hpy hne
    apply hmin (point y) y.property.1.1
    · intro j hj
      exact (hpx ⟨j, hj⟩).trans (hpy ⟨j, hj⟩).symm
    · exact fun h => hne (Subtype.ext (congrArg (fun v : V => v.val) h))
  choose g hg hmin using encode
  have inj : Function.Injective g := by
    intro x y h
    by_contra hn
    have hxy := hmin x y (by rw [h]; exact hg y) hn
    rw [h] at hxy
    exact (lt_asymm hxy) (hmin y x (by rw [← h]; exact hg x) (Ne.symm hn))
  change E.encard ≤ _
  rw [← ENat.card_coe_set_eq, ← cardC, ← ENat.card_eq_coe_fintype_card]
  exact ENat.card_le_card_of_injective inj

end Mo415983Proof

theorem OMA.solution : type_of% @OMA.S_mo_415983_c2.main := by
  intro n m V hm _
  exact Mo415983Proof.countVertices n m V hm
