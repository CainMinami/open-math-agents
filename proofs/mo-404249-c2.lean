import OMAStatements.S_mo_404249_c2

open OMA.S_mo_404249_c2

namespace OMA.P_mo_404249_c2

open scoped BigOperators Classical Matrix

/-! ### Shared helpers -/

private lemma card_filter_add_not {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun x => ¬ p x).card = Fintype.card α := by
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]

private lemma card_filter_eq_card_prop {α : Type*} [Fintype α]
    (p : α → Prop) (d₁ : DecidablePred p) (d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ Finset.univ).card = (@Finset.filter α p d₂ Finset.univ).card := by
  congr 1
  ext x
  simp

private lemma burnside_pairs {H X : Type*} [Group H] [Fintype H] [Fintype X]
    (act : MulAction H X) :
    (@Finset.filter (X × H) (fun p => act.smul p.2 p.1 = p.1)
      (fun _ => Classical.propDecidable _) Finset.univ).card =
      Fintype.card H * @Nat.card (@MulAction.orbitRel.Quotient H X _ act) := by
  letI : MulAction H X := act
  have h1 :
      (@Finset.filter (X × H) (fun p => act.smul p.2 p.1 = p.1)
        (fun _ => Classical.propDecidable _) Finset.univ).card =
      ∑ h : H, Fintype.card (MulAction.fixedBy X h) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hf : Fintype.card (MulAction.fixedBy X h) =
        (@Finset.filter X (fun x => act.smul h x = x)
          (fun _ => Classical.propDecidable _) Finset.univ).card := by
      rw [Fintype.card_subtype]
      exact card_filter_eq_card_prop _ _ _
    rw [hf, Finset.card_filter]
  rw [h1]
  have h2 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H X
  rw [h2, mul_comm, Nat.card_eq_fintype_card]

/-! ### Part 4: Mixed monoid-group identity -/

private lemma part4_mixed (M : Type) [Monoid M] [Fintype M] [DecidableEq M] :
    letI := unitConjAction M
    mixedCommutingPairs M =
      Fintype.card Mˣ * Nat.card (MulAction.orbitRel.Quotient Mˣ M) := by
  have heq :
      mixedCommutingPairs M =
      (@Finset.filter (M × Mˣ) (fun p => (unitConjAction M).smul p.2 p.1 = p.1)
        (fun _ => Classical.propDecidable _) Finset.univ).card := by
    unfold mixedCommutingPairs
    apply Finset.card_bij (fun p _ => p)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      change (p.2 : M) * p.1 * (↑p.2⁻¹ : M) = p.1
      rw [← hp, mul_assoc, Units.mul_inv, mul_one]
    · intro _ _ _ _ h; exact h
    · intro p hp
      refine ⟨p, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      change (p.2 : M) * p.1 * (↑p.2⁻¹ : M) = p.1 at hp
      have := congrArg (· * (p.2 : M)) hp
      simpa [mul_assoc, Units.inv_mul] using this.symm
  rw [heq]
  exact burnside_pairs (unitConjAction M)

/-! ### Part 5: Idempotent corner eSe mixed identity -/

private lemma part5_corner (S : Type) [Semigroup S] [Fintype S] [DecidableEq S]
    (e : S) (he : e * e = e) :
    letI := cornerMonoid e he
    letI : Fintype (Corner S e) := Subtype.fintype _
    letI : DecidableEq (Corner S e) := Subtype.instDecidableEq
    letI := unitConjAction (Corner S e)
    mixedCommutingPairs (Corner S e) =
      Fintype.card (Corner S e)ˣ *
        Nat.card (MulAction.orbitRel.Quotient (Corner S e)ˣ (Corner S e)) := by
  letI := cornerMonoid e he
  letI : Fintype (Corner S e) := Subtype.fintype _
  letI : DecidableEq (Corner S e) := Subtype.instDecidableEq
  exact part4_mixed (Corner S e)

/-! ### Part 2: Finite group commuting pairs identity -/

private lemma part2_group (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    commutingPairs G = Fintype.card G * Fintype.card (ConjClasses G) := by
  have hm := part4_mixed G
  have hpairs : commutingPairs G = mixedCommutingPairs G := by
    unfold commutingPairs mixedCommutingPairs
    apply Finset.card_bij (fun p _ => (p.1, toUnits p.2))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (congrArg Units.val h.2)
    · intro p hp
      refine ⟨(p.1, (p.2 : G)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · ext <;> simp
  have hcardU : Fintype.card Gˣ = Fintype.card G :=
    Fintype.card_congr toUnits.toEquiv.symm
  have hquot :
      @Nat.card (@MulAction.orbitRel.Quotient Gˣ G _ (unitConjAction G)) =
        Fintype.card (ConjClasses G) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    let r : Setoid G := @MulAction.orbitRel Gˣ G _ (unitConjAction G)
    refine
      { toFun := @Quotient.lift G _ r ConjClasses.mk fun a b h => by
          obtain ⟨u, hu⟩ := h
          have hu' : (u : G) * b * (↑u⁻¹ : G) = a := hu
          rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
          refine ⟨(↑u⁻¹ : G), ?_⟩
          have := congrArg (fun x => (↑u⁻¹ : G) * x * (u : G)) hu'
          simpa [mul_assoc, Units.inv_mul, Units.mul_inv] using this.symm
        invFun := Quotient.lift (@Quotient.mk G r) fun a b h => by
          have hconj : IsConj a b := ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.sound h)
          rw [isConj_iff] at hconj
          obtain ⟨g, hg⟩ := hconj
          have hrel : r.r a b := ⟨toUnits g⁻¹, by
            change (toUnits g⁻¹ : Gˣ).val * b * (↑(toUnits g⁻¹)⁻¹ : G) = a
            have h1 : (toUnits g⁻¹ : Gˣ).val = g⁻¹ := rfl
            have h2 : (↑(toUnits g⁻¹)⁻¹ : G) = g := by simp
            rw [h1, h2]
            have := congrArg (fun x => g⁻¹ * x * g) hg
            simpa [mul_assoc] using this.symm⟩
          exact @Quotient.sound G r a b hrel
        left_inv := by
          intro x
          induction x using Quotient.inductionOn with
          | h a => rfl
        right_inv := by
          intro x
          induction x using Quotient.inductionOn with
          | h a => rfl }
  rw [hpairs, hm, hcardU, hquot]

/-! ### Part 3: Qiaochu Yuan's Hom(pi x Z, G) identity (MO 275769) -/

private lemma part3_yuan (π G : Type) [Group π] [Group.FG π] [Group G] [Fintype G] :
    letI := conjHomAction π G
    Nat.card ((π × Multiplicative ℤ) →* G) =
      Fintype.card G * Nat.card (MulAction.orbitRel.Quotient G (π →* G)) := by
  obtain ⟨S, hS⟩ := Group.FG.out (G := π)
  have hfinHom : Finite (π →* G) := by
    refine Finite.of_injective (fun (φ : π →* G) (x : S) => φ x.1) ?_
    intro φ₁ φ₂ h
    ext x
    have hx : x ∈ Subgroup.closure (S : Set π) := by rw [hS]; trivial
    exact Subgroup.closure_induction
      (fun y hy => congrFun h ⟨y, hy⟩)
      (by simp)
      (fun y z _ _ hy hz => by simp [hy, hz])
      (fun y _ hy => by simp [hy])
      hx
  letI : Fintype (π →* G) := Fintype.ofFinite _
  let e : ((π × Multiplicative ℤ) →* G) ≃
      {p : (π →* G) × G // (conjHomAction π G).smul p.2 p.1 = p.1} :=
    { toFun := fun ψ =>
        ⟨(ψ.comp (MonoidHom.inl π (Multiplicative ℤ)),
          ψ (1, Multiplicative.ofAdd 1)), by
          ext x
          change ψ (1, Multiplicative.ofAdd 1) * ψ (x, 1) *
            (ψ (1, Multiplicative.ofAdd 1))⁻¹ = ψ (x, 1)
          rw [← map_mul, ← map_inv, ← map_mul]
          congr 1
          ext <;> simp⟩
      invFun := fun p =>
        { toFun := fun xz => p.1.1 xz.1 * p.1.2 ^ (Multiplicative.toAdd xz.2)
          map_one' := by simp
          map_mul' := fun ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ => by
            have hcomm : Commute p.1.2 (p.1.1 x₂) := by
              have hx := congrArg (fun φ : π →* G => φ x₂) p.2
              change p.1.2 * p.1.1 x₂ * p.1.2⁻¹ = p.1.1 x₂ at hx
              have hx' := congrArg (· * p.1.2) hx
              exact (by simpa [mul_assoc] using hx' : p.1.2 * p.1.1 x₂ = p.1.1 x₂ * p.1.2)
            have hzcomm : Commute (p.1.2 ^ (Multiplicative.toAdd z₁)) (p.1.1 x₂) :=
              hcomm.zpow_left _
            simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_mul, zpow_add]
            calc p.1.1 x₁ * p.1.1 x₂ * (p.1.2 ^ Multiplicative.toAdd z₁ *
                    p.1.2 ^ Multiplicative.toAdd z₂)
                = p.1.1 x₁ * (p.1.1 x₂ * p.1.2 ^ Multiplicative.toAdd z₁) *
                    p.1.2 ^ Multiplicative.toAdd z₂ := by group
              _ = p.1.1 x₁ * (p.1.2 ^ Multiplicative.toAdd z₁ * p.1.1 x₂) *
                    p.1.2 ^ Multiplicative.toAdd z₂ := by rw [hzcomm.eq]
              _ = p.1.1 x₁ * p.1.2 ^ Multiplicative.toAdd z₁ *
                    (p.1.1 x₂ * p.1.2 ^ Multiplicative.toAdd z₂) := by group }
      left_inv := fun ψ => by
        ext ⟨x, z⟩
        change ψ (x, 1) * ψ (1, Multiplicative.ofAdd 1) ^ Multiplicative.toAdd z = ψ (x, z)
        rw [← map_zpow, ← map_mul]
        congr 1
        ext
        · simp
        · simp [← ofAdd_zsmul]
      right_inv := fun ⟨⟨φ, g⟩, _⟩ => by
        ext
        · simp
        · simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hf :
      (@Finset.filter ((π →* G) × G) (fun p => (conjHomAction π G).smul p.2 p.1 = p.1)
        (fun _ => Classical.propDecidable _) Finset.univ).card =
      (@Finset.filter ((π →* G) × G) (fun p => (conjHomAction π G).smul p.2 p.1 = p.1)
        (fun _ => Classical.propDecidable _) Finset.univ).card := rfl
  convert burnside_pairs (conjHomAction π G)

/-! ### Part 6: Exact formulas and non-product inequalities for M_2(K) -/

private lemma card_matrix_fin2 (K : Type) [Fintype K] :
    Fintype.card (Matrix (Fin 2) (Fin 2) K) = Fintype.card K ^ 4 := by
  change Fintype.card (Fin 2 → Fin 2 → K) = Fintype.card K ^ 4
  simp; ring

private lemma mat2_eq_iff {K : Type} (A B : Matrix (Fin 2) (Fin 2) K) :
    A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;> assumption

private def isScalarMat2 {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) : Prop :=
  A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1

private lemma isScalarMat2_iff_exists {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    isScalarMat2 A ↔ ∃ c : K, A = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  constructor
  · rintro ⟨h01, h10, h00⟩
    refine ⟨A 0 0, ?_⟩
    rw [mat2_eq_iff]
    simp [h01, h10, h00]
  · rintro ⟨c, rfl⟩
    simp [isScalarMat2]

private lemma card_centralizer_nonscalar_mat2 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : ¬ isScalarMat2 A) :
    (Finset.univ.filter fun B : Matrix (Fin 2) (Fin 2) K => A * B = B * A).card =
      Fintype.card K ^ 2 := by
  have hmem : ∀ B : Matrix (Fin 2) (Fin 2) K,
      A * B = B * A ↔ ∃ s t : K, B = s • (1 : Matrix (Fin 2) (Fin 2) K) + t • A := by
    intro B
    constructor
    · intro hAB
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hAB
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hAB
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) hAB
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
      by_cases hb : A 0 1 ≠ 0
      · refine ⟨B 0 0 - (B 0 1 / A 0 1) * A 0 0, B 0 1 / A 0 1, ?_⟩
        rw [mat2_eq_iff]
        refine ⟨by simp, by simp [div_mul_cancel₀ _ hb], ?_, ?_⟩
        · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, zero_add]
          field_simp [hb]
          linear_combination h00
        · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Fin.isValue, ↓reduceIte, mul_one]
          field_simp [hb]
          linear_combination h01
      · push Not at hb
        by_cases hc : A 1 0 ≠ 0
        · refine ⟨B 0 0 - (B 1 0 / A 1 0) * A 0 0, B 1 0 / A 1 0, ?_⟩
          rw [mat2_eq_iff]
          refine ⟨by simp, ?_, by simp [div_mul_cancel₀ _ hc], ?_⟩
          · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
              Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, zero_add]
            field_simp [hc]
            linear_combination -h00
          · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
              Fin.isValue, ↓reduceIte, mul_one]
            field_simp [hc]
            linear_combination -h10
        · push Not at hc
          have had : A 0 0 - A 1 1 ≠ 0 := by
            intro h
            exact hA ⟨hb, hc, sub_eq_zero.mp h⟩
          have hB01 : B 0 1 = 0 := by
            have : (A 0 0 - A 1 1) * B 0 1 = 0 := by
              rw [hb] at h01; linear_combination h01
            exact (mul_eq_zero.mp this).resolve_left had
          have hB10 : B 1 0 = 0 := by
            have : (A 0 0 - A 1 1) * B 1 0 = 0 := by
              rw [hc] at h10; linear_combination -h10
            exact (mul_eq_zero.mp this).resolve_left had
          refine ⟨B 0 0 - ((B 0 0 - B 1 1) / (A 0 0 - A 1 1)) * A 0 0,
                  (B 0 0 - B 1 1) / (A 0 0 - A 1 1), ?_⟩
          rw [mat2_eq_iff]
          refine ⟨by simp, by simp [hb, hB01], by simp [hc, hB10], ?_⟩
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Fin.isValue, ↓reduceIte, mul_one]
          field_simp [had]
          ring
    · rintro ⟨s, t, rfl⟩
      simp [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hinj : Function.Injective
      (fun p : K × K => p.1 • (1 : Matrix (Fin 2) (Fin 2) K) + p.2 • A) := by
    intro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, mul_one, zero_add]
      at h00 h01 h10 h11
    have ht : t₁ = t₂ := by
      by_cases hb : A 0 1 ≠ 0
      · exact mul_right_cancel₀ hb h01
      · push Not at hb
        by_cases hc : A 1 0 ≠ 0
        · exact mul_right_cancel₀ hc h10
        · push Not at hc
          have had : A 0 0 - A 1 1 ≠ 0 := fun h' => hA ⟨hb, hc, sub_eq_zero.mp h'⟩
          have : (t₁ - t₂) * (A 0 0 - A 1 1) = 0 := by linear_combination h00 - h11
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right had)
    have hs : s₁ = s₂ := by linear_combination h00 - ht * A 0 0
    exact Prod.ext hs ht
  have hbij :
      (Finset.univ : Finset (K × K)).card =
      (Finset.univ.filter fun B : Matrix (Fin 2) (Fin 2) K => A * B = B * A).card := by
    apply Finset.card_bij (fun p _ => p.1 • (1 : Matrix (Fin 2) (Fin 2) K) + p.2 • A)
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _).mpr ⟨p.1, p.2, rfl⟩⟩
    · intro p₁ _ p₂ _ h
      exact hinj h
    · intro B hB
      obtain ⟨s, t, hst⟩ := (hmem B).mp (Finset.mem_filter.mp hB).2
      exact ⟨(s, t), Finset.mem_univ _, hst.symm⟩
  rw [← hbij, Finset.card_univ, Fintype.card_prod]
  ring

private lemma card_gl2 (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card (Matrix (Fin 2) (Fin 2) K)ˣ =
      (Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) := by
  set q := Fintype.card K
  have hunit : Fintype.card (Matrix (Fin 2) (Fin 2) K)ˣ =
      (Finset.univ.filter fun p : (K × K) × (K × K) => p.1.1 * p.2.2 - p.1.2 * p.2.1 ≠ 0).card := by
    let e : (Matrix (Fin 2) (Fin 2) K)ˣ ≃
        {p : (K × K) × (K × K) // p.1.1 * p.2.2 - p.1.2 * p.2.1 ≠ 0} :=
      { toFun := fun u =>
          ⟨((u.val 0 0, u.val 0 1), (u.val 1 0, u.val 1 1)), by
            have hd : IsUnit u.val.det := (Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit
            rw [Matrix.det_fin_two] at hd
            exact hd.ne_zero⟩
        invFun := fun p =>
          let M : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![p.1.1.1, p.1.1.2], ![p.1.2.1, p.1.2.2]]
          ((Matrix.isUnit_iff_isUnit_det M).mpr
            (by rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr p.2)).unit
        left_inv := fun u => by
          apply Units.ext
          rw [mat2_eq_iff]
          simp
        right_inv := fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, _⟩ => by
          apply Subtype.ext
          simp }
    rw [Fintype.card_congr e, Fintype.card_subtype]
  rw [hunit, Finset.card_filter, Fintype.sum_prod_type]
  have hrow0 : ∀ ab : K × K,
      (∑ cd : K × K, if ab.1 * cd.2 - ab.2 * cd.1 ≠ 0 then (1 : ℕ) else 0) =
      if ab ≠ (0, 0) then q ^ 2 - q else 0 := by
    intro ⟨a, b⟩
    by_cases hab : (a, b) = (0, 0)
    · have ha0 : a = 0 := congrArg Prod.fst hab
      have hb0 : b = 0 := congrArg Prod.snd hab
      simp [hab, ha0, hb0]
    · simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte]
      have hbad : (Finset.univ.filter fun cd : K × K => a * cd.2 - b * cd.1 = 0).card = q := by
        have : (Finset.univ : Finset K).card =
            (Finset.univ.filter fun cd : K × K => a * cd.2 - b * cd.1 = 0).card := by
          apply Finset.card_bij (fun t _ => (t * a, t * b))
          · intro t _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            ring
          · intro t₁ _ t₂ _ heq
            simp only [Prod.mk.injEq] at heq
            by_cases ha : a ≠ 0
            · exact mul_right_cancel₀ ha heq.1
            · push Not at ha
              have hb : b ≠ 0 := fun hb' => hab (Prod.ext ha hb')
              exact mul_right_cancel₀ hb heq.2
          · intro ⟨c, d⟩ hcd
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcd
            by_cases ha : a ≠ 0
            · refine ⟨c / a, Finset.mem_univ _, Prod.ext (div_mul_cancel₀ c ha) ?_⟩
              apply mul_left_cancel₀ ha
              calc a * (c / a * b) = c * b := by field_simp [ha]
                _ = a * d := by linear_combination -hcd
            · push Not at ha
              have hb : b ≠ 0 := fun hb' => hab (Prod.ext ha hb')
              rw [ha, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hcd
              have hc : c = 0 := hcd.resolve_left hb
              refine ⟨d / b, Finset.mem_univ _, Prod.ext (by simp [ha, hc]) (div_mul_cancel₀ d hb)⟩
        rw [← this, Finset.card_univ]
      have htot := card_filter_add_not (fun cd : K × K => a * cd.2 - b * cd.1 = 0)
      rw [hbad, Fintype.card_prod] at htot
      rw [← Finset.card_filter]
      change q + (Finset.univ.filter fun cd : K × K => ¬ a * cd.2 - b * cd.1 = 0).card = q * q at htot
      have hsq : q * q = q ^ 2 := by ring
      rw [hsq] at htot; omega
  simp_rw [hrow0]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hne : (Finset.univ.filter fun ab : K × K => ab ≠ (0, 0)).card = q ^ 2 - 1 := by
    have h := card_filter_add_not (fun ab : K × K => ab = (0, 0))
    have h1 : (Finset.univ.filter fun ab : K × K => ab = (0, 0)).card = 1 := by
      have : (Finset.univ.filter fun ab : K × K => ab = (0, 0)) = {(0, 0)} := by ext x; simp
      rw [this, Finset.card_singleton]
    rw [h1, Fintype.card_prod] at h
    change 1 + (Finset.univ.filter fun ab : K × K => ab ≠ (0, 0)).card = q * q at h
    have hsq : q * q = q ^ 2 := by ring
    rw [hsq] at h; omega
  rw [hne]

private def companion2 {K : Type} [Field K] (t d : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![0, -d], ![1, t]]

private lemma nonscalar_conj_companion2 {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (hA : ¬ isScalarMat2 A) :
    ∃ g : (Matrix (Fin 2) (Fin 2) K)ˣ,
      (g : Matrix (Fin 2) (Fin 2) K) * A * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) =
        companion2 (A.trace) (A.det) := by
  have hexP : ∃ P : Matrix (Fin 2) (Fin 2) K,
      P.det ≠ 0 ∧ A * P = P * companion2 (A.trace) (A.det) := by
    have htr : A.trace = A 0 0 + A 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
    have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
    by_cases hc : A 1 0 ≠ 0
    · refine ⟨Matrix.of ![![1, A 0 0], ![0, A 1 0]], ?_, ?_⟩
      · simpa [Matrix.det_fin_two] using hc
      · rw [mat2_eq_iff]; simp [Matrix.mul_apply, Fin.sum_univ_two, companion2, htr, hdet]; repeat' (first | rfl | ring | constructor)
    · push Not at hc
      by_cases hb : A 0 1 ≠ 0
      · refine ⟨Matrix.of ![![0, A 0 1], ![1, A 1 1]], ?_, ?_⟩
        · simpa [Matrix.det_fin_two] using hb
        · rw [mat2_eq_iff]; simp [Matrix.mul_apply, Fin.sum_univ_two, companion2, htr, hdet]; repeat' (first | rfl | ring | constructor)
      · push Not at hb
        have had : A 1 1 - A 0 0 ≠ 0 := fun h => hA ⟨hb, hc, (sub_eq_zero.mp h).symm⟩
        refine ⟨Matrix.of ![![1, A 0 0], ![1, A 1 1]], ?_, ?_⟩
        · simpa [Matrix.det_fin_two] using had
        · rw [mat2_eq_iff]
          simp [Matrix.mul_apply, Fin.sum_univ_two, companion2, htr, hdet, hb, hc]; repeat' (first | rfl | ring | constructor)
  obtain ⟨P, hPdet, hAP⟩ := hexP
  have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hPdet)
  refine ⟨hu.unit⁻¹, ?_⟩
  simp only [inv_inv]
  have h1 : (↑hu.unit⁻¹ : Matrix (Fin 2) (Fin 2) K) * (A * P) =
      (↑hu.unit⁻¹ : Matrix (Fin 2) (Fin 2) K) * (P * companion2 A.trace A.det) :=
    congrArg ((↑hu.unit⁻¹ : Matrix (Fin 2) (Fin 2) K) * ·) hAP
  rw [← mul_assoc, ← mul_assoc] at h1
  have hinvP : (↑hu.unit⁻¹ : Matrix (Fin 2) (Fin 2) K) * P = 1 := hu.unit.inv_mul
  rw [hinvP, Matrix.one_mul] at h1
  exact h1

private lemma part6_mat2 (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    let q := Fintype.card K
    letI := unitConjAction (Matrix (Fin 2) (Fin 2) K)
    Fintype.card (Matrix (Fin 2) (Fin 2) K) = q ^ 4 ∧
    commutingPairs (Matrix (Fin 2) (Fin 2) K) = q ^ 2 * (q ^ 4 + q ^ 3 - q) ∧
    ¬ Fintype.card (Matrix (Fin 2) (Fin 2) K) ∣ commutingPairs (Matrix (Fin 2) (Fin 2) K) ∧
    Fintype.card (Matrix (Fin 2) (Fin 2) K)ˣ = (q ^ 2 - 1) * (q ^ 2 - q) ∧
    Nat.card (MulAction.orbitRel.Quotient (Matrix (Fin 2) (Fin 2) K)ˣ
      (Matrix (Fin 2) (Fin 2) K)) = q ^ 2 + q ∧
    commutingPairs (Matrix (Fin 2) (Fin 2) K) ≠ q ^ 4 * (q ^ 2 + q) ∧
    commutingPairs (Matrix (Fin 2) (Fin 2) K) ≠
      (q ^ 2 - 1) * (q ^ 2 - q) * (q ^ 2 + q) := by
  letI := unitConjAction (Matrix (Fin 2) (Fin 2) K)
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hcard : Fintype.card (Matrix (Fin 2) (Fin 2) K) = q ^ 4 := card_matrix_fin2 K
  have hcp : commutingPairs (Matrix (Fin 2) (Fin 2) K) = q ^ 2 * (q ^ 4 + q ^ 3 - q) := by
    have hsplit : commutingPairs (Matrix (Fin 2) (Fin 2) K) =
        ∑ A : Matrix (Fin 2) (Fin 2) K,
          (Finset.univ.filter fun B : Matrix (Fin 2) (Fin 2) K => A * B = B * A).card := by
      unfold commutingPairs
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.card_filter]
    rw [hsplit]
    have hsum_split := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K)))
      (p := fun A => isScalarMat2 A)
      (f := fun A => (Finset.univ.filter fun B : Matrix (Fin 2) (Fin 2) K => A * B = B * A).card)
    rw [← hsum_split]
    have hsc_card : (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) K => isScalarMat2 A).card = q := by
      apply Finset.card_bij (fun A _ => A 0 0)
      · intro _ _; simp
      · intro A₁ h₁ A₂ h₂ heq
        have h1' : isScalarMat2 A₁ := (Finset.mem_filter.mp h₁).2
        have h2' : isScalarMat2 A₂ := (Finset.mem_filter.mp h₂).2
        rw [mat2_eq_iff]
        exact ⟨heq, h1'.1.trans h2'.1.symm, h1'.2.1.trans h2'.2.1.symm,
          h1'.2.2.symm.trans (heq.trans h2'.2.2)⟩
      · intro c _
        refine ⟨c • 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isScalarMat2_iff_exists _).mpr ⟨c, rfl⟩⟩, by simp⟩
    have hnsc_card :
        (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) K => ¬ isScalarMat2 A).card =
          q ^ 4 - q := by
      have h := card_filter_add_not (fun A : Matrix (Fin 2) (Fin 2) K => isScalarMat2 A)
      rw [hsc_card, hcard] at h
      omega
    have hs1 :
        ∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => isScalarMat2 A),
          (Finset.univ.filter fun B : Matrix (Fin 2) (Fin 2) K => A * B = B * A).card =
        q * q ^ 4 := by
      trans ∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => isScalarMat2 A), q ^ 4
      · refine Finset.sum_congr rfl fun A hA => ?_
        obtain ⟨c, rfl⟩ := (isScalarMat2_iff_exists A).mp (Finset.mem_filter.mp hA).2
        have : (Finset.univ.filter fun B : Matrix (Fin 2) (Fin 2) K =>
            (c • 1) * B = B * (c • 1)) = Finset.univ := by
          ext B; simp [Matrix.mul_smul, Matrix.smul_mul]
        rw [this, Finset.card_univ, hcard]
      · rw [Finset.sum_const, smul_eq_mul, hsc_card]
    have hs2 :
        ∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => ¬ isScalarMat2 A),
          (Finset.univ.filter fun B : Matrix (Fin 2) (Fin 2) K => A * B = B * A).card =
        (q ^ 4 - q) * q ^ 2 := by
      trans ∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => ¬ isScalarMat2 A), q ^ 2
      · refine Finset.sum_congr rfl fun A hA =>
          card_centralizer_nonscalar_mat2 A (Finset.mem_filter.mp hA).2
      · rw [Finset.sum_const, smul_eq_mul, hnsc_card]
    rw [hs1, hs2]
    have hq_le4 : q ≤ q ^ 4 := Nat.le_self_pow (by norm_num) q
    have hq_le43 : q ≤ q ^ 4 + q ^ 3 := le_trans hq_le4 (Nat.le_add_right _ _)
    zify [hq_le4, hq_le43]
    ring
  have hndvd : ¬ Fintype.card (Matrix (Fin 2) (Fin 2) K) ∣
      commutingPairs (Matrix (Fin 2) (Fin 2) K) := by
    rw [hcard, hcp]
    rintro ⟨k, hk⟩
    have hqpos : 0 < q := by omega
    have hq2pos : 0 < q ^ 2 := by positivity
    have h1 : q ^ 2 * (q ^ 4 + q ^ 3 - q) = q ^ 2 * (q ^ 2 * k) := by
      rw [hk]; ring
    have h2 : q ^ 4 + q ^ 3 - q = q ^ 2 * k := mul_left_cancel₀ hq2pos.ne' h1
    have hq_le : q ≤ q ^ 4 + q ^ 3 := le_trans (Nat.le_self_pow (by norm_num) q) (Nat.le_add_right _ _)
    have h3 : q ^ 2 ∣ q := by
      have hz2 : (q : ℤ) ^ 4 + q ^ 3 - q = q ^ 2 * k := by zify [hq_le] at h2; exact h2
      have hz : (q : ℤ) ^ 2 ∣ q := ⟨(q : ℤ) ^ 2 + q - k, by linarith [hz2]⟩
      exact_mod_cast hz
    have hle := Nat.le_of_dvd hqpos h3
    nlinarith
  have hgl : Fintype.card (Matrix (Fin 2) (Fin 2) K)ˣ = (q ^ 2 - 1) * (q ^ 2 - q) := card_gl2 K
  have hcls :
      Nat.card (MulAction.orbitRel.Quotient (Matrix (Fin 2) (Fin 2) K)ˣ
        (Matrix (Fin 2) (Fin 2) K)) = q ^ 2 + q := by
    let simClass : Matrix (Fin 2) (Fin 2) K → K ⊕ (K × K) := fun A =>
      if isScalarMat2 A then Sum.inl (A 0 0) else Sum.inr (A.trace, A.det)
    have hconj_sc : ∀ (g : (Matrix (Fin 2) (Fin 2) K)ˣ) (A : Matrix (Fin 2) (Fin 2) K),
        isScalarMat2 ((g : Matrix (Fin 2) (Fin 2) K) * A * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K)) ↔
          isScalarMat2 A := by
      intro g A
      constructor
      · intro h
        obtain ⟨c, hc⟩ := (isScalarMat2_iff_exists _).mp h
        refine (isScalarMat2_iff_exists A).mpr ⟨c, ?_⟩
        have := congrArg (fun M => (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) * M * (g : Matrix (Fin 2) (Fin 2) K)) hc
        simpa [mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Units.inv_mul, Units.mul_inv] using this
      · intro h
        obtain ⟨c, rfl⟩ := (isScalarMat2_iff_exists A).mp h
        refine (isScalarMat2_iff_exists _).mpr ⟨c, ?_⟩
        simp [Matrix.mul_smul, Matrix.smul_mul, Units.mul_inv]
    let e : MulAction.orbitRel.Quotient (Matrix (Fin 2) (Fin 2) K)ˣ
        (Matrix (Fin 2) (Fin 2) K) ≃ K ⊕ (K × K) :=
      { toFun := Quotient.lift simClass fun A B h => by
          obtain ⟨g, rfl⟩ := h
          change simClass ((g : Matrix (Fin 2) (Fin 2) K) * B * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K)) =
            simClass B
          dsimp only [simClass]
          by_cases hB : isScalarMat2 B
          · have hgB := (hconj_sc g B).mpr hB
            simp only [hgB, hB, ↓reduceIte]
            obtain ⟨c, rfl⟩ := (isScalarMat2_iff_exists B).mp hB
            simp [Matrix.mul_smul, Matrix.smul_mul, Units.mul_inv]
          · have hgB : ¬ isScalarMat2 ((g : Matrix (Fin 2) (Fin 2) K) * B *
                (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K)) := fun h' => hB ((hconj_sc g B).mp h')
            simp only [hgB, hB, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
            constructor
            · rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
            · rw [Matrix.det_mul, Matrix.det_mul]
              have hgu : (g : Matrix (Fin 2) (Fin 2) K).det *
                  (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K).det = 1 := by
                rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
              linear_combination B.det * hgu
        invFun := fun s => match s with
          | Sum.inl c => Quotient.mk _ (c • 1)
          | Sum.inr (t, d) => Quotient.mk _ (companion2 t d)
        left_inv := fun x => by
          induction x using Quotient.inductionOn with
          | h A =>
            dsimp only [Quotient.lift_mk, simClass]
            by_cases hA : isScalarMat2 A
            · simp only [hA, ↓reduceIte]
              obtain ⟨c, rfl⟩ := (isScalarMat2_iff_exists A).mp hA
              simp
            · simp only [hA, ↓reduceIte]
              obtain ⟨g, hg⟩ := nonscalar_conj_companion2 A hA
              exact @Quotient.sound _ (@MulAction.orbitRel _ _ _ (unitConjAction (Matrix (Fin 2) (Fin 2) K))) _ _ ⟨g, hg⟩
        right_inv := fun s => by
          cases s with
          | inl c =>
            dsimp only [Quotient.lift_mk, simClass]
            have hsc : isScalarMat2 (c • (1 : Matrix (Fin 2) (Fin 2) K)) :=
              (isScalarMat2_iff_exists _).mpr ⟨c, rfl⟩
            simp [hsc]
          | inr td =>
            rcases td with ⟨t, d⟩
            dsimp only [Quotient.lift_mk, simClass]
            have hnsc : ¬ isScalarMat2 (companion2 t d) := by
              intro h; exact one_ne_zero h.2.1
            simp only [hnsc, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
            constructor
            · simp [companion2, Matrix.trace, Fin.sum_univ_two]
            · simp [companion2, Matrix.det_fin_two] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod]
    ring
  have hne1 : commutingPairs (Matrix (Fin 2) (Fin 2) K) ≠ q ^ 4 * (q ^ 2 + q) := by
    rw [hcp]
    have hq_le : q ≤ q ^ 4 + q ^ 3 := le_trans (Nat.le_self_pow (by norm_num) q) (Nat.le_add_right _ _)
    intro h
    have hz : (q : ℤ) ^ 2 * (q ^ 4 + q ^ 3 - q) = q ^ 4 * (q ^ 2 + q) := by
      zify [hq_le] at h; exact h
    have hpos : (0 : ℤ) < q ^ 3 := by positivity
    have hdiff : (q : ℤ) ^ 3 = 0 := by linear_combination -hz
    linarith
  have hne2 : commutingPairs (Matrix (Fin 2) (Fin 2) K) ≠
      (q ^ 2 - 1) * (q ^ 2 - q) * (q ^ 2 + q) := by
    rw [hcp]
    have hq_le : q ≤ q ^ 4 + q ^ 3 := le_trans (Nat.le_self_pow (by norm_num) q) (Nat.le_add_right _ _)
    have h1 : 1 ≤ q ^ 2 := by nlinarith
    have h2 : q ≤ q ^ 2 := by nlinarith
    intro h
    have hz : (q : ℤ) ^ 2 * (q ^ 4 + q ^ 3 - q) = (q ^ 2 - 1) * (q ^ 2 - q) * (q ^ 2 + q) := by
      zify [hq_le, h1, h2] at h; exact h
    have hq_z : (2 : ℤ) ≤ q := by exact_mod_cast hq2
    have hdiff : (q : ℤ) ^ 2 * (q ^ 3 + 2 * q ^ 2 - q - 1) = 0 := by linear_combination hz
    have hpos1 : (0 : ℤ) < q ^ 2 := by positivity
    have hpos2 : (0 : ℤ) < q ^ 3 + 2 * q ^ 2 - q - 1 := by nlinarith
    have hprod : (0 : ℤ) < q ^ 2 * (q ^ 3 + 2 * q ^ 2 - q - 1) := mul_pos hpos1 hpos2
    linarith
  exact ⟨hcard, hcp, hndvd, hgl, hcls, hne1, hne2⟩

/-! ### Part 7: Exact formula and non-divisibility for M_3(K) -/

private lemma mulVec_single_apply {K : Type} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    M.mulVec (Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma card_matrix_fin3 (K : Type) [Fintype K] :
    Fintype.card (Matrix (Fin 3) (Fin 3) K) = Fintype.card K ^ 9 := by
  change Fintype.card (Fin 3 → Fin 3 → K) = Fintype.card K ^ 9
  simp; ring

private def isScalarMat3 {K : Type} [Field K] (A : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∃ a : K, A = a • (1 : Matrix (Fin 3) (Fin 3) K)

private def isRankOneMat3 {K : Type} [Field K] (M : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∃ v w : Fin 3 → K, v ≠ 0 ∧ w ≠ 0 ∧ M = Matrix.vecMulVec v w

private def isClass2Mat3 {K : Type} [Field K] (A : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∃ a : K, isRankOneMat3 (A - a • (1 : Matrix (Fin 3) (Fin 3) K))

private lemma rankOne_ne_scalar {K : Type} [Field K] {M : Matrix (Fin 3) (Fin 3) K}
    (hM : isRankOneMat3 M) (c : K) : M ≠ c • (1 : Matrix (Fin 3) (Fin 3) K) := by
  obtain ⟨v, w, hv, hw, rfl⟩ := hM
  intro h
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul] at h
    have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    have ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i j) h
    simp only [Matrix.vecMulVec_apply, Matrix.zero_apply] at hij
    exact mul_ne_zero hi hj hij
  · have hspan : ∀ j : Fin 3, Pi.single j (1 : K) ∈ Submodule.span K ({v} : Set (Fin 3 → K)) := by
      intro j
      have hj := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M.mulVec (Pi.single j 1)) h
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec] at hj
      have hj' : (w j) • v = c • Pi.single j (1 : K) := by
        rw [← hj]; ext i; rw [mulVec_single_apply]; simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsingle : Pi.single j (1 : K) = (c⁻¹ * w j) • v := by
        calc Pi.single j (1 : K) = c⁻¹ • (c • Pi.single j 1) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          _ = c⁻¹ • ((w j) • v) := by rw [hj']
          _ = (c⁻¹ * w j) • v := by rw [smul_smul]
      rw [hsingle]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have htop : ⊤ ≤ Submodule.span K ({v} : Set (Fin 3 → K)) := by
      intro x _
      have hx : x = ∑ j : Fin 3, x j • Pi.single j (1 : K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hspan j)
    have hdim1 : Module.finrank K (Submodule.span K ({v} : Set (Fin 3 → K))) ≤ 1 := by
      rw [finrank_span_singleton hv]
    have hdim3 : Module.finrank K (Fin 3 → K) = 3 := by simp
    have : 3 ≤ 1 := by
      calc 3 = Module.finrank K (Fin 3 → K) := hdim3.symm
        _ = Module.finrank K (⊤ : Submodule K (Fin 3 → K)) := (finrank_top K _).symm
        _ ≤ Module.finrank K (Submodule.span K ({v} : Set (Fin 3 → K))) :=
          Submodule.finrank_mono htop
        _ ≤ 1 := hdim1
    omega

private lemma class1_disjoint_class2 {K : Type} [Field K] {A : Matrix (Fin 3) (Fin 3) K}
    (h1 : isScalarMat3 A) (h2 : isClass2Mat3 A) : False := by
  obtain ⟨a₁, rfl⟩ := h1
  obtain ⟨a₂, hrank⟩ := h2
  refine rankOne_ne_scalar hrank (a₁ - a₂) ?_
  rw [sub_smul]

private lemma class2_unique_scalar {K : Type} [Field K] {A : Matrix (Fin 3) (Fin 3) K}
    {a₁ a₂ : K} (h1 : isRankOneMat3 (A - a₁ • 1)) (h2 : isRankOneMat3 (A - a₂ • 1)) :
    a₁ = a₂ := by
  by_contra hne
  obtain ⟨v₁, w₁, _, _, heq1⟩ := h1
  obtain ⟨v₂, w₂, _, _, heq2⟩ := h2
  have hc : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hdiff : (a₂ - a₁) • (1 : Matrix (Fin 3) (Fin 3) K) =
      Matrix.vecMulVec v₁ w₁ - Matrix.vecMulVec v₂ w₂ := by
    calc (a₂ - a₁) • (1 : Matrix (Fin 3) (Fin 3) K)
        = (A - a₁ • 1) - (A - a₂ • 1) := by rw [sub_smul]; abel
      _ = Matrix.vecMulVec v₁ w₁ - Matrix.vecMulVec v₂ w₂ := by rw [heq1, heq2]
  have hspan : ∀ j : Fin 3, Pi.single j (1 : K) ∈ Submodule.span K ({v₁, v₂} : Set (Fin 3 → K)) := by
    intro j
    have hj := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M.mulVec (Pi.single j 1)) hdiff
    simp only [Matrix.mulVec_smul, Matrix.one_mulVec, Matrix.sub_mulVec] at hj
    have hv1 : (Matrix.vecMulVec v₁ w₁).mulVec (Pi.single j 1) = (w₁ j) • v₁ := by
      ext i; rw [mulVec_single_apply]; simp [Matrix.vecMulVec_apply, mul_comm]
    have hv2 : (Matrix.vecMulVec v₂ w₂).mulVec (Pi.single j 1) = (w₂ j) • v₂ := by
      ext i; rw [mulVec_single_apply]; simp [Matrix.vecMulVec_apply, mul_comm]
    rw [hv1, hv2] at hj
    have hsingle : Pi.single j (1 : K) = (a₂ - a₁)⁻¹ • ((w₁ j) • v₁ - (w₂ j) • v₂) := by
      calc Pi.single j (1 : K) = (a₂ - a₁)⁻¹ • ((a₂ - a₁) • Pi.single j 1) := by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = (a₂ - a₁)⁻¹ • ((w₁ j) • v₁ - (w₂ j) • v₂) := by
            rw [← Matrix.one_mulVec (Pi.single j 1), ← Matrix.smul_mulVec, hj]
    rw [hsingle]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have htop : ⊤ ≤ Submodule.span K ({v₁, v₂} : Set (Fin 3 → K)) := by
    intro x _
    have hx : x = ∑ j : Fin 3, x j • Pi.single j (1 : K) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hspan j)
  have hdim2 : Module.finrank K (Submodule.span K ({v₁, v₂} : Set (Fin 3 → K))) ≤ 2 := by
    calc Module.finrank K (Submodule.span K ({v₁, v₂} : Set (Fin 3 → K)))
        ≤ ({v₁, v₂} : Finset (Fin 3 → K)).card := by
          have := finrank_span_le_card (R := K) (s := ({v₁, v₂} : Set (Fin 3 → K)))
          simpa using this
      _ ≤ 2 := Finset.card_le_two
  have hdim3 : Module.finrank K (Fin 3 → K) = 3 := by simp
  have : 3 ≤ 2 := by
    calc 3 = Module.finrank K (Fin 3 → K) := hdim3.symm
      _ = Module.finrank K (⊤ : Submodule K (Fin 3 → K)) := (finrank_top K _).symm
      _ ≤ Module.finrank K (Submodule.span K ({v₁, v₂} : Set (Fin 3 → K))) :=
        Submodule.finrank_mono htop
      _ ≤ 2 := hdim2
  omega

private lemma card_rankOneMat3 (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (Finset.univ.filter fun M : Matrix (Fin 3) (Fin 3) K => isRankOneMat3 M).card =
      (Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 2 + Fintype.card K + 1) := by
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let S := Finset.univ.filter fun p : (Fin 3 → K) × (Fin 3 → K) => p.1 ≠ 0 ∧ p.2 ≠ 0
  let R := Finset.univ.filter fun M : Matrix (Fin 3) (Fin 3) K => isRankOneMat3 M
  have hS : S.card = (q ^ 3 - 1) * (q ^ 3 - 1) := by
    have hnz : (Finset.univ.filter fun v : Fin 3 → K => v ≠ 0).card = q ^ 3 - 1 := by
      have h := card_filter_add_not (fun v : Fin 3 → K => v = 0)
      have h1 : (Finset.univ.filter fun v : Fin 3 → K => v = 0).card = 1 := by
        have : (Finset.univ.filter fun v : Fin 3 → K => v = 0) = {0} := by ext x; simp
        rw [this, Finset.card_singleton]
      have ht : Fintype.card (Fin 3 → K) = q ^ 3 := by simp [q]
      rw [h1, ht] at h
      change 1 + (Finset.univ.filter fun v : Fin 3 → K => v ≠ 0).card = q ^ 3 at h
      omega
    have hprod : S = (Finset.univ.filter fun v : Fin 3 → K => v ≠ 0) ×ˢ
        (Finset.univ.filter fun w : Fin 3 → K => w ≠ 0) := by
      ext ⟨v, w⟩; simp [S]
    rw [hprod, Finset.card_product, hnz]
  have hfib : ∀ M ∈ R, (S.filter fun p => Matrix.vecMulVec p.1 p.2 = M).card = q - 1 := by
    intro M hM
    obtain ⟨v₀, w₀, hv₀, hw₀, rfl⟩ := (Finset.mem_filter.mp hM).2
    have ⟨i₀, hi₀⟩ : ∃ i, v₀ i ≠ 0 := Function.ne_iff.mp hv₀
    have ⟨j₀, hj₀⟩ : ∃ j, w₀ j ≠ 0 := Function.ne_iff.mp hw₀
    have hbij : (S.filter fun p => Matrix.vecMulVec p.1 p.2 = Matrix.vecMulVec v₀ w₀).card =
        (Finset.univ.filter fun t : K => t ≠ 0).card := by
      apply Finset.card_bij (fun p _ => p.1 i₀ / v₀ i₀)
      · intro ⟨v, w⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
        intro hdiv
        have hvi : v i₀ = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hi₀
        have : ∀ j, v i₀ * w j = v₀ i₀ * w₀ j := fun j =>
          congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i₀ j) hp.2
        have hwj : w₀ j₀ = 0 := by
          have := this j₀; rw [hvi, zero_mul] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hi₀
        exact hj₀ hwj
      · intro ⟨v₁, w₁⟩ h₁ ⟨v₂, w₂⟩ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at h₁ h₂
        have ht : v₁ i₀ / v₀ i₀ ≠ 0 := by
          intro hdiv
          have hvi : v₁ i₀ = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hi₀
          have hj := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i₀ j₀) h₁.2
          simp only [Matrix.vecMulVec_apply, hvi, zero_mul] at hj
          exact mul_ne_zero hi₀ hj₀ hj.symm
        have hvt1 : ∀ i, v₁ i = (v₁ i₀ / v₀ i₀) * v₀ i := by
          intro i
          have h1ij := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i j₀) h₁.2
          have h1i0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i₀ j₀) h₁.2
          simp only [Matrix.vecMulVec_apply] at h1ij h1i0
          have hw1 : w₁ j₀ ≠ 0 := by
            intro hz; rw [hz, mul_zero] at h1i0; exact mul_ne_zero hi₀ hj₀ h1i0.symm
          field_simp [hi₀]
          apply mul_right_cancel₀ hw1
          linear_combination v₀ i₀ * h1ij - v₀ i * h1i0
        have hvt2 : ∀ i, v₂ i = (v₂ i₀ / v₀ i₀) * v₀ i := by
          intro i
          have h2ij := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i j₀) h₂.2
          have h2i0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i₀ j₀) h₂.2
          simp only [Matrix.vecMulVec_apply] at h2ij h2i0
          have hw2 : w₂ j₀ ≠ 0 := by
            intro hz; rw [hz, mul_zero] at h2i0; exact mul_ne_zero hi₀ hj₀ h2i0.symm
          field_simp [hi₀]
          apply mul_right_cancel₀ hw2
          linear_combination v₀ i₀ * h2ij - v₀ i * h2i0
        have hv_eq : v₁ = v₂ := by ext i; rw [hvt1 i, hvt2 i, heq]
        have hw_eq : w₁ = w₂ := by
          ext j
          have h1j := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i₀ j) h₁.2
          have h2j := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i₀ j) h₂.2
          simp only [Matrix.vecMulVec_apply] at h1j h2j
          rw [hv_eq] at h1j
          have hv2i : v₂ i₀ ≠ 0 := by
            rw [← hv_eq, hvt1 i₀, div_mul_cancel₀ _ hi₀]
            rw [hvt1 i₀, div_mul_cancel₀ _ hi₀] at ht
            exact fun hz => by simp [hz] at ht
          exact mul_left_cancel₀ hv2i (h1j.trans h2j.symm)
        exact Prod.ext hv_eq hw_eq
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨(t • v₀, t⁻¹ • w₀), ?_, by simp [mul_div_cancel_right₀ _ hi₀]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        refine ⟨⟨smul_ne_zero ht hv₀, smul_ne_zero (inv_ne_zero ht) hw₀⟩, ?_⟩
        ext i j
        simp [Matrix.vecMulVec_apply]
        field_simp [ht]
    rw [hbij]
    have h := card_filter_add_not (fun t : K => t = 0)
    have h1 : (Finset.univ.filter fun t : K => t = 0).card = 1 := by
      have : (Finset.univ.filter fun t : K => t = 0) = {0} := by ext x; simp
      rw [this, Finset.card_singleton]
    rw [h1] at h
    change 1 + (Finset.univ.filter fun t : K => t ≠ 0).card = q at h
    omega
  have hmap : ∀ p ∈ S, Matrix.vecMulVec p.1 p.2 ∈ R := by
    intro ⟨v, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, R] at hp ⊢
    exact ⟨v, w, hp.1, hp.2, rfl⟩
  have htot := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hS] at htot
  have hqsub : 0 < q - 1 := by omega
  have hfact : (q ^ 3 - 1) * (q ^ 3 - 1) =
      ((q ^ 3 - 1) * (q ^ 2 + q + 1)) * (q - 1) := by
    have h1 : 1 ≤ q := by omega
    have h3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
    zify [h1, h3]
    ring
  rw [hfact] at htot
  exact mul_right_cancel₀ hqsub.ne' htot.symm

private lemma card_class2Mat3 (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (Finset.univ.filter fun A : Matrix (Fin 3) (Fin 3) K => isClass2Mat3 A).card =
      Fintype.card K * (Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 2 + Fintype.card K + 1) := by
  let R := Finset.univ.filter fun M : Matrix (Fin 3) (Fin 3) K => isRankOneMat3 M
  have hbij : ((Finset.univ : Finset K) ×ˢ R).card =
      (Finset.univ.filter fun A : Matrix (Fin 3) (Fin 3) K => isClass2Mat3 A).card := by
    apply Finset.card_bij (fun p _ => p.1 • (1 : Matrix (Fin 3) (Fin 3) K) + p.2)
    · intro ⟨a, M⟩ hmem
      have hM : isRankOneMat3 M := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, by simpa using hM⟩⟩
    · intro ⟨a₁, M₁⟩ h₁ ⟨a₂, M₂⟩ h₂ heq
      have hM₁ : isRankOneMat3 M₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).2
      have hM₂ : isRankOneMat3 M₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).2
      have ha : a₁ = a₂ := class2_unique_scalar (A := a₁ • 1 + M₁)
        (by simpa using hM₁) (by rw [heq]; simpa using hM₂)
      subst ha
      exact Prod.ext rfl (add_left_cancel heq)
    · intro A hA
      obtain ⟨a, hrank⟩ := (Finset.mem_filter.mp hA).2
      exact ⟨(a, A - a • 1),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrank⟩⟩,
        by simp [add_sub_cancel]⟩
  rw [← hbij, Finset.card_product, Finset.card_univ, card_rankOneMat3]
  ring

private lemma exists_gl3_map_e0 {K : Type} [Field K] (v : Fin 3 → K) (hv : v ≠ 0) :
    ∃ g : (Matrix (Fin 3) (Fin 3) K)ˣ,
      (g : Matrix (Fin 3) (Fin 3) K).mulVec (Pi.single 0 1) = v := by
  have ⟨i, hi⟩ : ∃ i : Fin 3, v i ≠ 0 := Function.ne_iff.mp hv
  fin_cases i
  · let P : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of ![![v 0, 0, 0], ![v 1, 1, 0], ![v 2, 0, 1]]
    have hdet : P.det ≠ 0 := by
      simp only [P, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
      first | (simpa using hi) | (simpa using neg_ne_zero.mpr hi)
    refine ⟨((Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hdet)).unit, ?_⟩
    ext k; fin_cases k <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · let P : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of ![![v 0, 1, 0], ![v 1, 0, 0], ![v 2, 0, 1]]
    have hdet : P.det ≠ 0 := by
      simp only [P, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
      first | (simpa using hi) | (simpa using neg_ne_zero.mpr hi)
    refine ⟨((Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hdet)).unit, ?_⟩
    ext k; fin_cases k <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · let P : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of ![![v 0, 1, 0], ![v 1, 0, 1], ![v 2, 0, 0]]
    have hdet : P.det ≠ 0 := by
      simp only [P, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
      first | (simpa using hi) | (simpa using neg_ne_zero.mpr hi)
    refine ⟨((Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hdet)).unit, ?_⟩
    ext k; fin_cases k <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma card_hyperplane_fin3 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (u : Fin 3 → K) (hu : u ≠ 0) (c : K) :
    (Finset.univ.filter fun x : Fin 3 → K => u 0 * x 0 + u 1 * x 1 + u 2 * x 2 = c).card =
      Fintype.card K ^ 2 := by
  have hsq : Fintype.card K ^ 2 = (Finset.univ : Finset (K × K)).card := by
    rw [Finset.card_univ, Fintype.card_prod]; ring
  rw [hsq]
  have ⟨i, hi⟩ : ∃ i : Fin 3, u i ≠ 0 := Function.ne_iff.mp hu
  fin_cases i
  · have h0 : u 0 ≠ 0 := hi
    symm
    apply Finset.card_bij (fun p _ => fun k : Fin 3 =>
      match k with | 0 => (c - u 1 * p.1 - u 2 * p.2) / u 0 | 1 => p.1 | 2 => p.2)
    · intro ⟨x1, x2⟩ _
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      change u 0 * ((c - u 1 * x1 - u 2 * x2) / u 0) + u 1 * x1 + u 2 * x2 = c
      rw [mul_div_cancel₀ _ h0]; ring
    · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ heq
      exact Prod.ext (congrFun heq 1) (congrFun heq 2)
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨(x 1, x 2), Finset.mem_univ _, funext fun k => ?_⟩
      fin_cases k
      · change (c - u 1 * x 1 - u 2 * x 2) / u 0 = x 0
        exact (div_eq_iff h0).mpr (by linear_combination -hx.2)
      · rfl
      · rfl
  · have h1 : u 1 ≠ 0 := hi
    symm
    apply Finset.card_bij (fun p _ => fun k : Fin 3 =>
      match k with | 0 => p.1 | 1 => (c - u 0 * p.1 - u 2 * p.2) / u 1 | 2 => p.2)
    · intro ⟨x0, x2⟩ _
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      change u 0 * x0 + u 1 * ((c - u 0 * x0 - u 2 * x2) / u 1) + u 2 * x2 = c
      rw [mul_div_cancel₀ _ h1]; ring
    · intro ⟨a0, a2⟩ _ ⟨b0, b2⟩ _ heq
      exact Prod.ext (congrFun heq 0) (congrFun heq 2)
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨(x 0, x 2), Finset.mem_univ _, funext fun k => ?_⟩
      fin_cases k
      · rfl
      · change (c - u 0 * x 0 - u 2 * x 2) / u 1 = x 1
        exact (div_eq_iff h1).mpr (by linear_combination -hx.2)
      · rfl
  · have h2 : u 2 ≠ 0 := hi
    symm
    apply Finset.card_bij (fun p _ => fun k : Fin 3 =>
      match k with | 0 => p.1 | 1 => p.2 | 2 => (c - u 0 * p.1 - u 1 * p.2) / u 2)
    · intro ⟨x0, x1⟩ _
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      change u 0 * x0 + u 1 * x1 + u 2 * ((c - u 0 * x0 - u 1 * x1) / u 2) = c
      rw [mul_div_cancel₀ _ h2]; ring
    · intro ⟨a0, a1⟩ _ ⟨b0, b1⟩ _ heq
      exact Prod.ext (congrFun heq 0) (congrFun heq 1)
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨(x 0, x 1), Finset.mem_univ _, funext fun k => ?_⟩
      fin_cases k
      · rfl
      · rfl
      · change (c - u 0 * x 0 - u 1 * x 1) / u 2 = x 2
        exact (div_eq_iff h2).mpr (by linear_combination -hx.2)

private lemma card_centralizer_class2Mat3 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (A : Matrix (Fin 3) (Fin 3) K) (hA : isClass2Mat3 A) :
    (Finset.univ.filter fun B : Matrix (Fin 3) (Fin 3) K => A * B = B * A).card =
      Fintype.card K ^ 5 := by
  obtain ⟨a, v, w, hv, hw, hsub⟩ := hA
  have hcomm_eq : ∀ B : Matrix (Fin 3) (Fin 3) K,
      A * B = B * A ↔ Matrix.vecMulVec v w * B = B * Matrix.vecMulVec v w := by
    intro B
    have hAeq : A = a • 1 + Matrix.vecMulVec v w := by rw [← hsub]; abel
    rw [hAeq]
    simp [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨g, hg⟩ := exists_gl3_map_e0 v hv
  let u : Fin 3 → K := (g : Matrix (Fin 3) (Fin 3) K).vecMul w
  have hu : u ≠ 0 := by
    intro h
    apply hw
    have : ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) K)).vecMul u = 0 := by simp [h]
    rw [Matrix.vecMul_vecMul] at this
    simpa [u, Units.mul_inv] using this
  have hconj_eq : ∀ B : Matrix (Fin 3) (Fin 3) K,
      Matrix.vecMulVec v w * B = B * Matrix.vecMulVec v w ↔
      Matrix.vecMulVec (Pi.single 0 1) u *
        ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) K) * B * (g : Matrix (Fin 3) (Fin 3) K)) =
      ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) K) * B * (g : Matrix (Fin 3) (Fin 3) K)) *
        Matrix.vecMulVec (Pi.single 0 1) u := by
    intro B
    have hM : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K) * Matrix.vecMulVec v w *
        (g : Matrix (Fin 3) (Fin 3) K) = Matrix.vecMulVec (Pi.single 0 1) u := by
      ext i j
      have h1 : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K).mulVec v = Pi.single 0 1 := by
        have := congrArg (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K).mulVec hg
        have hgu : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K) * (g : Matrix (Fin 3) (Fin 3) K) = 1 := g.inv_mul
        rw [Matrix.mulVec_mulVec, hgu, Matrix.one_mulVec] at this
        exact this.symm
      calc ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) K) * Matrix.vecMulVec v w *
              (g : Matrix (Fin 3) (Fin 3) K)) i j
          = ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) K).mulVec v i) *
              ((g : Matrix (Fin 3) (Fin 3) K).vecMul w j) := by
            simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.vecMul,
              dotProduct, Fin.sum_univ_three]
            ring
        _ = Matrix.vecMulVec (Pi.single 0 1) u i j := by rw [h1]; rfl
    constructor
    · intro h
      rw [← hM]
      calc (↑g⁻¹ * Matrix.vecMulVec v w * g) * (↑g⁻¹ * B * g)
          = ↑g⁻¹ * (Matrix.vecMulVec v w * B) * g := by simp [mul_assoc, Units.mul_inv]
        _ = ↑g⁻¹ * (B * Matrix.vecMulVec v w) * g := by rw [h]
        _ = (↑g⁻¹ * B * g) * (↑g⁻¹ * Matrix.vecMulVec v w * g) := by simp [mul_assoc, Units.mul_inv]
    · intro h
      rw [← hM] at h
      have h1 := congrArg (fun M => (g : Matrix (Fin 3) (Fin 3) K) * M * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K)) h
      simpa [mul_assoc, Units.mul_inv, Units.inv_mul] using h1
  have hbij :
      (Finset.univ.filter fun B : Matrix (Fin 3) (Fin 3) K => A * B = B * A).card =
      (Finset.univ.filter fun C : Matrix (Fin 3) (Fin 3) K =>
        Matrix.vecMulVec (Pi.single 0 1) u * C = C * Matrix.vecMulVec (Pi.single 0 1) u).card := by
    apply Finset.card_bij
      (fun B _ => (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K) * B * (g : Matrix (Fin 3) (Fin 3) K))
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      exact (hconj_eq B).mp ((hcomm_eq B).mp hB)
    · intro B₁ _ B₂ _ heq
      have := congrArg (fun M => (g : Matrix (Fin 3) (Fin 3) K) * M * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K)) heq
      simpa [mul_assoc, Units.mul_inv, Units.inv_mul] using this
    · intro C hC
      refine ⟨(g : Matrix (Fin 3) (Fin 3) K) * C * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K), ?_, by
        simp [mul_assoc, Units.inv_mul, Units.mul_inv]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      rw [hcomm_eq, hconj_eq]
      simpa [mul_assoc, Units.inv_mul, Units.mul_inv] using hC
  rw [hbij]
  have hchar : ∀ C : Matrix (Fin 3) (Fin 3) K,
      Matrix.vecMulVec (Pi.single 0 1) u * C = C * Matrix.vecMulVec (Pi.single 0 1) u ↔
      C 1 0 = 0 ∧ C 2 0 = 0 ∧
      u 0 * C 0 1 + u 1 * C 1 1 + u 2 * C 2 1 = C 0 0 * u 1 ∧
      u 0 * C 0 2 + u 1 * C 1 2 + u 2 * C 2 2 = C 0 0 * u 2 := by
    intro C
    have ⟨j₀, hj₀⟩ : ∃ j : Fin 3, u j ≠ 0 := Function.ne_iff.mp hu
    constructor
    · intro h
      have h10 : C 1 0 = 0 := by
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 1 j₀) h
        simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three] at this
        exact this.resolve_right hj₀
      have h20 : C 2 0 = 0 := by
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 2 j₀) h
        simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three] at this
        exact this.resolve_right hj₀
      have hc1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 1) h
      have hc2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 2) h
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three] at hc1 hc2
      exact ⟨h10, h20, hc1, hc2⟩
    · rintro ⟨h10, h20, hc1, hc2⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three, h10, h20]
      · ring
      · exact hc1
      · exact hc2
  have hsum :
      (Finset.univ.filter fun C : Matrix (Fin 3) (Fin 3) K =>
        Matrix.vecMulVec (Pi.single 0 1) u * C = C * Matrix.vecMulVec (Pi.single 0 1) u).card =
      ∑ μ : K,
        (Finset.univ.filter fun x : Fin 3 → K => u 0 * x 0 + u 1 * x 1 + u 2 * x 2 = μ * u 1).card *
        (Finset.univ.filter fun y : Fin 3 → K => u 0 * y 0 + u 1 * y 1 + u 2 * y 2 = μ * u 2).card := by
    let T := Finset.univ.sigma fun μ : K =>
      (Finset.univ.filter fun x : Fin 3 → K => u 0 * x 0 + u 1 * x 1 + u 2 * x 2 = μ * u 1) ×ˢ
      (Finset.univ.filter fun y : Fin 3 → K => u 0 * y 0 + u 1 * y 1 + u 2 * y 2 = μ * u 2)
    have hT : T.card =
        ∑ μ : K,
          (Finset.univ.filter fun x : Fin 3 → K => u 0 * x 0 + u 1 * x 1 + u 2 * x 2 = μ * u 1).card *
          (Finset.univ.filter fun y : Fin 3 → K => u 0 * y 0 + u 1 * y 1 + u 2 * y 2 = μ * u 2).card := by
      simp [T, Finset.card_sigma, Finset.card_product]
    rw [← hT]
    apply Finset.card_bij (fun C _ => ⟨C 0 0, (fun i => C i 1, fun i => C i 2)⟩)
    · intro C hC
      obtain ⟨_, _, hc1, hc2⟩ := (hchar C).mp (Finset.mem_filter.mp hC).2
      simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, Finset.mem_filter,
        true_and]
      exact ⟨hc1, hc2⟩
    · intro C₁ h₁ C₂ h₂ heq
      obtain ⟨h10₁, h20₁, _, _⟩ := (hchar C₁).mp (Finset.mem_filter.mp h₁).2
      obtain ⟨h10₂, h20₂, _, _⟩ := (hchar C₂).mp (Finset.mem_filter.mp h₂).2
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
      ext i j
      fin_cases j
      · fin_cases i
        · exact heq.1
        · exact h10₁.trans h10₂.symm
        · exact h20₁.trans h20₂.symm
      · exact congrFun heq.2.1 i
      · exact congrFun heq.2.2 i
    · intro ⟨μ, ⟨x, y⟩⟩ hmem
      simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, Finset.mem_filter,
        true_and] at hmem
      let C : Matrix (Fin 3) (Fin 3) K :=
        Matrix.of ![![μ, x 0, y 0], ![0, x 1, y 1], ![0, x 2, y 2]]
      refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchar C).mpr ?_⟩, ?_⟩
      · exact ⟨rfl, rfl, hmem.1, hmem.2⟩
      · refine Sigma.ext rfl (heq_of_eq ?_)
        exact Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl)
  rw [hsum]
  simp_rw [card_hyperplane_fin3 u hu]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
  ring

private lemma indep3_of_det_ne_zero {K : Type} [Field K] (u v w : Fin 3 → K)
    (hdet : (Matrix.of fun i j : Fin 3 =>
      if j = 0 then u i else if j = 1 then v i else w i).det ≠ 0) :
    ∀ c₀ c₁ c₂ : K, c₀ • u + c₁ • v + c₂ • w = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  intro c₀ c₁ c₂ h
  let M : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i j => if j = 0 then u i else if j = 1 then v i else w i
  have hmul : M.mulVec ![c₀, c₁, c₂] = 0 := by
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
    change M i 0 * c₀ + M i 1 * c₁ + M i 2 * c₂ = 0
    have hM0 : M i 0 = u i := rfl
    have hM1 : M i 1 = v i := rfl
    have hM2 : M i 2 = w i := rfl
    rw [hM0, hM1, hM2]
    linear_combination hi
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hz : ![c₀, c₁, c₂] = 0 := by
    have := congrArg (↑hu.unit⁻¹ : Matrix (Fin 3) (Fin 3) K).mulVec hmul
    have hinv : (↑hu.unit⁻¹ : Matrix (Fin 3) (Fin 3) K) * M = 1 := hu.unit.inv_mul
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  exact ⟨congrFun hz 0, congrFun hz 1, congrFun hz 2⟩

private lemma det_ne_zero_of_indep3 {K : Type} [Field K] (u v w : Fin 3 → K)
    (hind : ∀ c₀ c₁ c₂ : K, c₀ • u + c₁ • v + c₂ • w = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) :
    (Matrix.of fun i j : Fin 3 =>
      if j = 0 then u i else if j = 1 then v i else w i).det ≠ 0 := by
  intro hdet
  let M : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i j => if j = 0 then u i else if j = 1 then v i else w i
  have hni : ¬ Function.Injective M.mulVecLin := by
    intro hinj
    have hbij := LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨f, hf⟩ := LinearMap.exists_rightInverse_of_surjective M.mulVecLin
      (LinearMap.range_eq_top.mpr hbij)
    let N : Matrix (Fin 3) (Fin 3) K := LinearMap.toMatrix' f
    have hMN : M * N = 1 := by
      have := congrArg LinearMap.toMatrix' hf
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
      have hM : LinearMap.toMatrix' M.mulVecLin = M := by
        ext i j; simp [LinearMap.toMatrix'_apply, mulVec_single_apply]
      rw [hM] at this
      exact this
    have : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [hdet, zero_mul] at this
    exact zero_ne_one this
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hni
  push Not at hni
  obtain ⟨c, hc_ker, hc_ne⟩ := hni
  have hlin : c 0 • u + c 1 • v + c 2 • w = 0 := by
    ext i
    have hi := congrFun (LinearMap.mem_ker.mp hc_ker) i
    change M.mulVec c i = 0 at hi
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one,
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination hi
  obtain ⟨h0, h1, h2⟩ := hind (c 0) (c 1) (c 2) hlin
  apply hc_ne; ext i; fin_cases i <;> assumption

private lemma exists_non_eigenvec3 {K : Type} [Field K] (A : Matrix (Fin 3) (Fin 3) K)
    (h1 : ¬ isScalarMat3 A) :
    ∃ v : Fin 3 → K, ∀ c d : K, c • v + d • A.mulVec v = 0 → c = 0 ∧ d = 0 := by
  by_contra hall
  push Not at hall
  have hprop : ∀ v : Fin 3 → K, v ≠ 0 → ∃ lam : K, A.mulVec v = lam • v := by
    intro v hv
    obtain ⟨c, d, hcd, hne⟩ := hall v
    by_cases hd : d = 0
    · subst hd
      have hc : c ≠ 0 := fun hc' => hne hc' rfl
      simp only [zero_smul, add_zero] at hcd
      exact absurd ((smul_eq_zero.mp hcd).resolve_left hc) hv
    · refine ⟨-c / d, ?_⟩
      have : d • A.mulVec v = (-c) • v := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hcd
      calc A.mulVec v = d⁻¹ • (d • A.mulVec v) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
        _ = d⁻¹ • ((-c) • v) := by rw [this]
        _ = (-c / d) • v := by rw [smul_smul, div_eq_inv_mul]
  obtain ⟨a₀, ha₀⟩ := hprop (Pi.single 0 1) (by intro h; have := congrFun h 0; simp at this)
  obtain ⟨a₁, ha₁⟩ := hprop (Pi.single 1 1) (by intro h; have := congrFun h 1; simp at this)
  obtain ⟨a₂, ha₂⟩ := hprop (Pi.single 2 1) (by intro h; have := congrFun h 2; simp at this)
  obtain ⟨b₁, hb₁⟩ := hprop (Pi.single 0 1 + Pi.single 1 1)
    (by intro h; have := congrFun h 0; simp at this)
  obtain ⟨b₂, hb₂⟩ := hprop (Pi.single 0 1 + Pi.single 2 1)
    (by intro h; have := congrFun h 0; simp at this)
  have h01 : a₀ = a₁ := by
    have h := hb₁
    rw [Matrix.mulVec_add, ha₀, ha₁] at h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    exact e0.trans e1.symm
  have h02 : a₀ = a₂ := by
    have h := hb₂
    rw [Matrix.mulVec_add, ha₀, ha₂] at h
    have e0 := congrFun h 0
    have e2 := congrFun h 2
    simp at e0 e2
    exact e0.trans e2.symm
  refine h1 ⟨a₀, ?_⟩
  ext i j
  fin_cases j
  · have := congrFun ha₀ i; fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  · have := congrFun ha₁ i; rw [← h01] at this
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  · have := congrFun ha₂ i; rw [← h02] at this
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this

private lemma quad_ne_zero_of_non_class12 {K : Type} [Field K]
    (A : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) (t d : K)
    (h1 : ¬ isScalarMat3 A) (h2 : ¬ isClass2Mat3 A)
    (hv : ∀ c e : K, c • v + e • A.mulVec v = 0 → c = 0 ∧ e = 0)
    (hne_rank1 : ∀ a b : K, (A - a • 1) * (A - b • 1) ≠ 0) :
    A * A - t • A + d • (1 : Matrix (Fin 3) (Fin 3) K) ≠ 0 := by
  let P : Matrix (Fin 3) (Fin 3) K := A * A - t • A + d • 1
  intro hP0
  by_cases hroot : ∃ a : K, a * a - t * a + d = 0
  · obtain ⟨a, ha⟩ := hroot
    have hfac : (A - a • 1) * (A - (t - a) • 1) = A * A - t • A + d • 1 := by
      calc (A - a • 1) * (A - (t - a) • 1)
          = A * A - (t - a) • A - a • A + (a * (t - a)) • (1 : Matrix (Fin 3) (Fin 3) K) := by
            simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              Matrix.one_mul, smul_smul]
            ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = A * A - t • A + d • 1 := by
            have hd : a * (t - a) = d := by linear_combination -ha
            rw [hd]
            ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
    change A * A - t • A + d • 1 = 0 at hP0
    rw [hP0] at hfac
    exact hne_rank1 a (t - a) hfac
  · push Not at hroot
    have hWdim : Module.finrank K (Submodule.span K ({v, A.mulVec v} : Set (Fin 3 → K))) ≤ 2 := by
      calc _ ≤ ({v, A.mulVec v} : Finset (Fin 3 → K)).card := by
            have := finrank_span_le_card (R := K) (s := ({v, A.mulVec v} : Set (Fin 3 → K)))
            simpa using this
        _ ≤ 2 := Finset.card_le_two
    have hex_u : ∃ u : Fin 3 → K, u ∉ Submodule.span K ({v, A.mulVec v} : Set (Fin 3 → K)) := by
      by_contra h; push Not at h
      have htop : ⊤ ≤ Submodule.span K ({v, A.mulVec v} : Set (Fin 3 → K)) := fun x _ => h x
      have hfin3 : Module.finrank K (Fin 3 → K) = 3 := by simp
      have : 3 ≤ 2 := calc
        3 = Module.finrank K (Fin 3 → K) := hfin3.symm
        _ = Module.finrank K (⊤ : Submodule K (Fin 3 → K)) := (finrank_top K _).symm
        _ ≤ _ := Submodule.finrank_mono htop
        _ ≤ 2 := hWdim
      omega
    obtain ⟨u, hu⟩ := hex_u
    have hA2 : A * A = t • A - d • 1 := by
      ext i j
      have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i j) hP0
      simp only [P, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at h0 ⊢
      linear_combination h0
    have hU_ind : ∀ α β : K, α • u + β • A.mulVec u = 0 → α = 0 ∧ β = 0 := by
      intro α β h
      by_cases hβ : β = 0
      · subst hβ; simp only [zero_smul, add_zero] at h
        exact ⟨(smul_eq_zero.mp h).resolve_right (fun hu0 => hu (hu0 ▸ Submodule.zero_mem _)), rfl⟩
      · have hAu : A.mulVec u = (-α / β) • u := by
          have : β • A.mulVec u = (-α) • u := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h
          calc A.mulVec u = β⁻¹ • (β • A.mulVec u) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
            _ = (-α / β) • u := by rw [this, smul_smul, div_eq_inv_mul]
        have hPu : (A * A - t • A + d • 1).mulVec u = 0 := by
          rw [hP0, Matrix.zero_mulVec]
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_smul, smul_smul] at hPu
        have hcoeff : ((-α / β) * (-α / β) - t * (-α / β) + d) • u = 0 := by
          rw [← hPu]; ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
        exact absurd ((smul_eq_zero.mp hcoeff).resolve_right
          (fun hu0 => hu (hu0 ▸ Submodule.zero_mem _))) (hroot (-α / β))
    have hW_dim2 : Module.finrank K (Submodule.span K ({v, A.mulVec v} : Set (Fin 3 → K))) = 2 := by
      have hind : LinearIndependent K ![v, A.mulVec v] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have := hv (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
        intro i; fin_cases i <;> tauto
      have hrng : Set.range ![v, A.mulVec v] = {v, A.mulVec v} := by
        ext x; simp [Fin.exists_fin_two, or_comm]
      rw [← hrng, finrank_span_eq_card hind, Fintype.card_fin]
    have hU_dim2 : Module.finrank K (Submodule.span K ({u, A.mulVec u} : Set (Fin 3 → K))) = 2 := by
      have hind : LinearIndependent K ![u, A.mulVec u] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have := hU_ind (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
        intro i; fin_cases i <;> tauto
      have hrng : Set.range ![u, A.mulVec u] = {u, A.mulVec u} := by
        ext x; simp [Fin.exists_fin_two, or_comm]
      rw [← hrng, finrank_span_eq_card hind, Fintype.card_fin]
    let W : Submodule K (Fin 3 → K) := Submodule.span K {v, A.mulVec v}
    let U : Submodule K (Fin 3 → K) := Submodule.span K {u, A.mulVec u}
    have hinf_pos : 0 < Module.finrank K (W ⊓ U : Submodule K (Fin 3 → K)) := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W U
      have hle3 : Module.finrank K (W ⊔ U : Submodule K (Fin 3 → K)) ≤ 3 :=
        (Submodule.finrank_le _).trans (by simp)
      change Module.finrank K (Submodule.span K {v, A.mulVec v}) = 2 at hW_dim2
      change Module.finrank K (Submodule.span K {u, A.mulVec u}) = 2 at hU_dim2
      change Module.finrank K W = 2 at hW_dim2
      change Module.finrank K U = 2 at hU_dim2
      omega
    obtain ⟨⟨z, hzW, hzU⟩, hz_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
    have hz0 : z ≠ 0 := fun h => hz_ne (Subtype.ext h)
    change z ∈ Submodule.span K {u, A.mulVec u} at hzU
    rw [Submodule.mem_span_pair] at hzU
    obtain ⟨α, β, hz_eq⟩ := hzU
    have hαβ : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h; push Not at h; apply hz0; rw [← hz_eq, h.1, h.2]; simp
    have hWinv : ∀ x ∈ W, A.mulVec x ∈ W := by
      intro x hx
      rw [Submodule.mem_span_pair] at hx
      obtain ⟨p, q, rfl⟩ := hx
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA2]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    have hcomb : ((t * β + α) • z - β • A.mulVec z) ∈ W :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hzW) (Submodule.smul_mem _ _ (hWinv z hzW))
    have hcomb_eq : (t * β + α) • z - β • A.mulVec z =
        (α * α + t * α * β + d * β * β) • u := by
      rw [← hz_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hA2, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hquad_ne : α * α + t * α * β + d * β * β ≠ 0 := by
      by_cases hβ : β = 0
      · subst hβ; simp [hαβ.resolve_right (not_not.mpr rfl)]
      · intro h0
        apply hroot (-α / β)
        have : β * β * ((-α / β) * (-α / β) - t * (-α / β) + d) = 0 := by
          field_simp [hβ]; linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hβ hβ)
    rw [hcomb_eq] at hcomb
    have huW : u ∈ W := by
      have := Submodule.smul_mem W (α * α + t * α * β + d * β * β)⁻¹ hcomb
      rw [smul_smul, inv_mul_cancel₀ hquad_ne, one_smul] at this
      exact this
    exact hu huW

private lemma exists_cyclic_vector3 {K : Type} [Field K] (A : Matrix (Fin 3) (Fin 3) K)
    (h1 : ¬ isScalarMat3 A) (h2 : ¬ isClass2Mat3 A) :
    ∃ v : Fin 3 → K,
      ∀ c₀ c₁ c₂ : K, c₀ • v + c₁ • A.mulVec v + c₂ • (A * A).mulVec v = 0 →
        c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hne_rank1 : ∀ a b : K, (A - a • 1) * (A - b • 1) ≠ 0 := by
    intro a b hprod
    have hrk_le1 : ∀ X : Matrix (Fin 3) (Fin 3) K,
        Module.finrank K (LinearMap.range X.mulVecLin) ≤ 1 →
        X ≠ 0 → isRankOneMat3 X := by
      intro X hle hne
      have hpos : 0 < Module.finrank K (LinearMap.range X.mulVecLin) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        by_contra hbot
        push Not at hbot
        have : LinearMap.range X.mulVecLin = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro y hy
          exact congrArg Subtype.val (hbot ⟨y, hy⟩)
        apply hne; ext i j
        have hmem : X.mulVec (Pi.single j 1) ∈ LinearMap.range X.mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [this, Submodule.mem_bot] at hmem
        rw [← mulVec_single_apply X i j]; exact congrFun hmem i
      have heq1 : Module.finrank K (LinearMap.range X.mulVecLin) = 1 := le_antisymm hle hpos
      obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      have hv0 : v ≠ 0 := fun hz => hv_ne (Subtype.ext hz)
      have hspan : ∀ x : Fin 3 → K, X.mulVec x ∈ Submodule.span K ({v} : Set (Fin 3 → K)) := by
        intro x
        have hsub : Submodule.span K ({(⟨v, hv_mem⟩ : LinearMap.range X.mulVecLin)} : Set _) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by
            rw [finrank_span_singleton hv_ne, heq1])
        have hx : (⟨X.mulVec x, ⟨x, rfl⟩⟩ : LinearMap.range X.mulVecLin) ∈
            Submodule.span K ({(⟨v, hv_mem⟩ : LinearMap.range X.mulVecLin)} : Set _) := by
          rw [hsub]; trivial
        rw [Submodule.mem_span_singleton] at hx ⊢
        obtain ⟨c, hc⟩ := hx
        exact ⟨c, congrArg Subtype.val hc⟩
      let w : Fin 3 → K := fun j => Classical.choose (Submodule.mem_span_singleton.mp (hspan (Pi.single j 1)))
      have hw_spec : ∀ j : Fin 3, w j • v = X.mulVec (Pi.single j 1) := fun j =>
        Classical.choose_spec (Submodule.mem_span_singleton.mp (hspan (Pi.single j 1)))
      have hXeq : X = Matrix.vecMulVec v w := by
        ext i j
        have := congrFun (hw_spec j) i
        rw [mulVec_single_apply] at this; simp [Matrix.vecMulVec_apply, ← this, mul_comm]
      have hw0 : w ≠ 0 := by
        intro hz; apply hne; rw [hXeq, hz]; ext i j; simp [Matrix.vecMulVec_apply]
      exact ⟨v, w, hv0, hw0, hXeq⟩
    have hXa_ne : A - a • 1 ≠ 0 := fun hz => h1 ⟨a, sub_eq_zero.mp hz⟩
    have hXb_ne : A - b • 1 ≠ 0 := fun hz => h1 ⟨b, sub_eq_zero.mp hz⟩
    have hsub_rk : LinearMap.range (A - b • 1).mulVecLin ≤ LinearMap.ker (A - a • 1).mulVecLin := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change (A - a • 1).mulVec ((A - b • 1).mulVec x) = 0
      rw [Matrix.mulVec_mulVec, hprod, Matrix.zero_mulVec]
    have hrn_a := LinearMap.finrank_range_add_finrank_ker (A - a • 1).mulVecLin
    have hrn_b := LinearMap.finrank_range_add_finrank_ker (A - b • 1).mulVecLin
    have hfin3 : Module.finrank K (Fin 3 → K) = 3 := by simp
    rw [hfin3] at hrn_a hrn_b
    by_cases hab : a = b
    · subst hab
      have hle := Submodule.finrank_mono hsub_rk
      exact h2 ⟨a, hrk_le1 (A - a • 1) (by omega) hXa_ne⟩
    · have hdisj : Disjoint (LinearMap.ker (A - a • 1).mulVecLin)
          (LinearMap.ker (A - b • 1).mulVecLin) := by
        rw [Submodule.disjoint_def]
        intro x hxa hxb
        have ha : A.mulVec x = a • x := by
          have := LinearMap.mem_ker.mp hxa
          change (A - a • 1).mulVec x = 0 at this
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
          exact sub_eq_zero.mp this
        have hb : A.mulVec x = b • x := by
          have := LinearMap.mem_ker.mp hxb
          change (A - b • 1).mulVec x = 0 at this
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
          exact sub_eq_zero.mp this
        have : (a - b) • x = 0 := by rw [sub_smul, ← ha, ← hb, sub_self]
        exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)
      have hker_sum : Module.finrank K (LinearMap.ker (A - a • 1).mulVecLin) +
          Module.finrank K (LinearMap.ker (A - b • 1).mulVecLin) ≤ 3 := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.ker (A - a • 1).mulVecLin) (LinearMap.ker (A - b • 1).mulVecLin)
        rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
        have hle3 : Module.finrank K ((LinearMap.ker (A - a • 1).mulVecLin ⊔
            LinearMap.ker (A - b • 1).mulVecLin : Submodule K (Fin 3 → K))) ≤ 3 :=
          (Submodule.finrank_le _).trans (le_of_eq hfin3)
        omega
      have hle_ab := Submodule.finrank_mono hsub_rk
      have hpos_a : 0 < Module.finrank K (LinearMap.range (A - a • 1).mulVecLin) := by
        by_contra h0; push Not at h0
        have := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
        apply hXa_ne; ext i j
        have hmem : (A - a • 1).mulVec (Pi.single j 1) ∈ LinearMap.range (A - a • 1).mulVecLin :=
          ⟨Pi.single j 1, rfl⟩
        have hz : (⟨_, hmem⟩ : LinearMap.range (A - a • 1).mulVecLin) = 0 := Subsingleton.elim _ _
        rw [← mulVec_single_apply (A - a • 1) i j]; exact congrFun (congrArg Subtype.val hz) i
      have hpos_b : 0 < Module.finrank K (LinearMap.range (A - b • 1).mulVecLin) := by
        by_contra h0; push Not at h0
        have := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
        apply hXb_ne; ext i j
        have hmem : (A - b • 1).mulVec (Pi.single j 1) ∈ LinearMap.range (A - b • 1).mulVecLin :=
          ⟨Pi.single j 1, rfl⟩
        have hz : (⟨_, hmem⟩ : LinearMap.range (A - b • 1).mulVecLin) = 0 := Subsingleton.elim _ _
        rw [← mulVec_single_apply (A - b • 1) i j]; exact congrFun (congrArg Subtype.val hz) i
      by_cases hra : Module.finrank K (LinearMap.range (A - a • 1).mulVecLin) ≤ 1
      · exact h2 ⟨a, hrk_le1 (A - a • 1) hra hXa_ne⟩
      · exact h2 ⟨b, hrk_le1 (A - b • 1) (by omega) hXb_ne⟩
  obtain ⟨v, hv⟩ := exists_non_eigenvec3 A h1
  by_cases hcyc : ∀ c₀ c₁ c₂ : K,
      c₀ • v + c₁ • A.mulVec v + c₂ • (A * A).mulVec v = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0
  · exact ⟨v, hcyc⟩
  · push Not at hcyc
    obtain ⟨c₀, c₁, c₂, hdep, hne⟩ := hcyc
    have hc2 : c₂ ≠ 0 := by
      intro hz; subst hz; simp only [zero_smul, add_zero] at hdep
      obtain ⟨h0, h1'⟩ := hv c₀ c₁ hdep
      exact hne h0 h1' rfl
    let t : K := -c₁ / c₂
    let d : K := c₀ / c₂
    let P : Matrix (Fin 3) (Fin 3) K := A * A - t • A + d • 1
    have hPv : P.mulVec v = 0 := by
      have : c₂ • (A * A).mulVec v = (-c₀) • v + (-c₁) • A.mulVec v := by
        rw [neg_smul, neg_smul]
        have := eq_neg_of_add_eq_zero_right hdep
        rw [this]; abel
      have hA2 : (A * A).mulVec v = (-c₀ / c₂) • v + (-c₁ / c₂) • A.mulVec v := by
        calc (A * A).mulVec v = c₂⁻¹ • (c₂ • (A * A).mulVec v) := by
              rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
          _ = c₂⁻¹ • ((-c₀) • v + (-c₁) • A.mulVec v) := by rw [this]
          _ = (-c₀ / c₂) • v + (-c₁ / c₂) • A.mulVec v := by
              rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
      simp only [P, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hA2, t, d]
      ext i; simp; field_simp [hc2]; ring
    have hPAv : P.mulVec (A.mulVec v) = 0 := by
      have hAP : A * P = P * A := by
        have htA : A * (t • A) = (t • A) * A := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
        have hd1 : A * (d • (1 : Matrix (Fin 3) (Fin 3) K)) = (d • 1) * A := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
        change A * (A * A - t • A + d • 1) = (A * A - t • A + d • 1) * A
        rw [mul_add, add_mul, mul_sub, sub_mul, htA, hd1, mul_assoc]
      calc P.mulVec (A.mulVec v) = (P * A).mulVec v := Matrix.mulVec_mulVec v P A
        _ = (A * P).mulVec v := by rw [hAP]
        _ = A.mulVec (P.mulVec v) := (Matrix.mulVec_mulVec v A P).symm
        _ = 0 := by rw [hPv, Matrix.mulVec_zero]
    have hP_ne : P ≠ 0 := quad_ne_zero_of_non_class12 A v t d h1 h2 hv hne_rank1
    -- Now P ≠ 0, so pick u with P.mulVec u ≠ 0!
    have hex_u : ∃ u : Fin 3 → K, P.mulVec u ≠ 0 := by
      by_contra hall
      apply hP_ne
      ext i j
      have hz : P.mulVec (Pi.single j 1) = 0 :=
        Classical.byContradiction fun hne => hall ⟨Pi.single j 1, hne⟩
      rw [← mulVec_single_apply P i j, hz]
      rfl
    obtain ⟨u, huP⟩ := hex_u
    have hbasis_ind : ∀ c₀ c₁ c₂ : K,
        c₀ • v + c₁ • A.mulVec v + c₂ • u = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
      intro c₀ c₁ c₂ h
      have hP0 := congrArg P.mulVec h
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hPv, hPAv, smul_zero, smul_zero, zero_add, zero_add, Matrix.mulVec_zero] at hP0
      have hc2' : c₂ = 0 := (smul_eq_zero.mp hP0).resolve_right huP
      subst hc2'; simp only [zero_smul, add_zero] at h
      obtain ⟨h0, h1'⟩ := hv c₀ c₁ h
      exact ⟨h0, h1', rfl⟩
    have hbasis_span : ∀ x : Fin 3 → K,
        ∃ c₀ c₁ c₂ : K, x = c₀ • v + c₁ • A.mulVec v + c₂ • u := by
      let M : Matrix (Fin 3) (Fin 3) K :=
        Matrix.of fun i j => if j = 0 then v i else if j = 1 then A.mulVec v i else u i
      have hdet : M.det ≠ 0 := det_ne_zero_of_indep3 v (A.mulVec v) u hbasis_ind
      have huM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
      intro x
      let c := (↑huM.unit⁻¹ : Matrix (Fin 3) (Fin 3) K).mulVec x
      refine ⟨c 0, c 1, c 2, ?_⟩
      have hx : M.mulVec c = x := by
        have hinv : M * (↑huM.unit⁻¹ : Matrix (Fin 3) (Fin 3) K) = 1 := huM.unit.mul_inv
        dsimp only [c]; rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      ext i
      have hi := congrFun hx i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
      change M i 0 * c 0 + M i 1 * c 1 + M i 2 * c 2 = x i at hi
      have hM0 : M i 0 = v i := rfl
      have hM1 : M i 1 = A.mulVec v i := rfl
      have hM2 : M i 2 = u i := rfl
      rw [hM0, hM1, hM2] at hi
      change x i = c 0 * v i + c 1 * A.mulVec v i + c 2 * u i
      linear_combination -hi
    have hA2v : (A * A).mulVec v = t • A.mulVec v - d • v := by
      have : P.mulVec v = 0 := hPv
      simp only [P, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
      ext i; have hi := congrFun this i; simp at hi ⊢; linear_combination hi
    -- Decompose A u = r₀ v + r₁ A v + μ u
    obtain ⟨r₀, r₁, μ, hAu_eq⟩ := hbasis_span (A.mulVec u)
    let r : Fin 3 → K := r₀ • v + r₁ • A.mulVec v
    have hAu : A.mulVec u = μ • u + r := by rw [hAu_eq]; simp [r]; abel
    have hPr : P.mulVec r = 0 := by
      simp [r, Matrix.mulVec_add, Matrix.mulVec_smul, hPv, hPAv]
    have hA_on_r : A.mulVec r = (-d * r₁) • v + (r₀ + t * r₁) • A.mulVec v := by
      simp only [r, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA2v]
      ext i; simp; ring
    -- Case split on whether r and A r are independent
    by_cases hr_ind : ∀ α β : K, α • r + β • A.mulVec r = 0 → α = 0 ∧ β = 0
    · refine ⟨u, fun a₀ a₁ a₂ h => ?_⟩
      have hA2u : (A * A).mulVec u = μ • (μ • u + r) + A.mulVec r := by
        rw [← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_add, Matrix.mulVec_smul, hAu]
      have hexp :
          (a₀ + a₁ * μ + a₂ * μ * μ) • u +
          (a₁ + a₂ * μ) • r +
          a₂ • A.mulVec r = 0 := by
        rw [hAu, hA2u] at h
        rw [← h]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      -- r and A r are in span{v, A v}, so coeff of u is 0
      have hr_u : (a₁ + a₂ * μ) • r + a₂ • A.mulVec r =
          ((a₁ + a₂ * μ) * r₀ + a₂ * (-d * r₁)) • v +
          ((a₁ + a₂ * μ) * r₁ + a₂ * (r₀ + t * r₁)) • A.mulVec v := by
        simp only [r, hA_on_r]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [add_assoc, hr_u] at hexp
      have hcomb : ((a₁ + a₂ * μ) * r₀ + a₂ * (-d * r₁)) • v +
          ((a₁ + a₂ * μ) * r₁ + a₂ * (r₀ + t * r₁)) • A.mulVec v +
          (a₀ + a₁ * μ + a₂ * μ * μ) • u = 0 := by
        rw [← hexp]; abel
      have hu_c : a₀ + a₁ * μ + a₂ * μ * μ = 0 := (hbasis_ind _ _ _ hcomb).2.2
      have hcomb2 : (a₁ + a₂ * μ) • r + a₂ • A.mulVec r = 0 := by
        rw [hr_u]
        have ⟨h0, h1', _⟩ := hbasis_ind _ _ _ hcomb
        rw [h0, h1', zero_smul, zero_smul, add_zero]
      obtain ⟨h12, ha2⟩ := hr_ind (a₁ + a₂ * μ) a₂ hcomb2
      subst ha2
      have ha1 : a₁ = 0 := by simpa using h12
      subst ha1
      exact ⟨by simpa using hu_c, rfl, rfl⟩
    · -- Helper: if there exists an eigenvector u' of A with A u' = μ u' and P u' ≠ 0, then w = u' + v is cyclic
      have hfrom_eig : ∀ (u' : Fin 3 → K) (μ' : K),
          A.mulVec u' = μ' • u' → P.mulVec u' ≠ 0 →
          ∀ a₀ a₁ a₂ : K,
            a₀ • (u' + v) + a₁ • A.mulVec (u' + v) + a₂ • (A * A).mulVec (u' + v) = 0 →
            a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
        intro u' μ' hAu' hu'P
        have hmu_ne : μ' * μ' - t * μ' + d ≠ 0 := by
          intro h0; apply hu'P
          simp only [P, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            ← Matrix.mulVec_mulVec, hAu', Matrix.mulVec_smul, smul_smul]
          ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          linear_combination h0 * u' i
        have hind' : ∀ c₀ c₁ c₂ : K,
            c₀ • v + c₁ • A.mulVec v + c₂ • u' = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
          intro c₀ c₁ c₂ h
          have hP0 := congrArg P.mulVec h
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hPv, hPAv, smul_zero, zero_add,
            Matrix.mulVec_zero] at hP0
          have hc2' : c₂ = 0 := (smul_eq_zero.mp hP0).resolve_right hu'P
          subst hc2'; simp only [zero_smul, add_zero] at h
          obtain ⟨h0, h1'⟩ := hv c₀ c₁ h
          exact ⟨h0, h1', rfl⟩
        intro a₀ a₁ a₂ h
        have hA2u' : (A * A).mulVec u' = (μ' * μ') • u' := by
          rw [← Matrix.mulVec_mulVec, hAu', Matrix.mulVec_smul, hAu', smul_smul]
        rw [Matrix.mulVec_add, Matrix.mulVec_add, hAu', hA2u', hA2v] at h
        have hcomb : (a₀ - a₂ * d) • v + (a₁ + a₂ * t) • A.mulVec v +
            (a₀ + a₁ * μ' + a₂ * (μ' * μ')) • u' = 0 := by
          rw [← h]; ext i; simp; ring
        obtain ⟨e0, e1, e2⟩ := hind' _ _ _ hcomb
        have ha2 : a₂ * (μ' * μ' - t * μ' + d) = 0 := by linear_combination e2 - μ' * e1 - e0
        have ha20 : a₂ = 0 := (mul_eq_zero.mp ha2).resolve_right hmu_ne
        subst ha20
        exact ⟨by linear_combination e0, by linear_combination e1, rfl⟩
      by_cases hr0 : r = 0
      · rw [hr0, add_zero] at hAu
        exact ⟨u + v, hfrom_eig u μ hAu huP⟩
      · push Not at hr_ind
        obtain ⟨α, β, hdep_r, hne_r⟩ := hr_ind
        have hβ : β ≠ 0 := by
          intro hz; subst hz; simp only [zero_smul, add_zero] at hdep_r
          exact hne_r ((smul_eq_zero.mp hdep_r).resolve_right hr0) rfl
        let lam : K := -α / β
        have hAr : A.mulVec r = lam • r := by
          have : β • A.mulVec r = (-α) • r := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hdep_r
          calc A.mulVec r = β⁻¹ • (β • A.mulVec r) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
            _ = lam • r := by rw [this, smul_smul]; dsimp only [lam]; rw [div_eq_inv_mul]
        have hplam : lam * lam - t * lam + d = 0 := by
          have : P.mulVec r = (lam * lam - t * lam + d) • r := by
            simp only [P, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              ← Matrix.mulVec_mulVec, hAr, Matrix.mulVec_smul, smul_smul]
            ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hPr] at this
          exact (smul_eq_zero.mp this.symm).resolve_right hr0
        by_cases hlm : lam = μ
        · subst hlm
          let lam' : K := t - lam
          by_cases hll' : lam' = lam
          · -- (A - lam I)^2 = P kills v, A v, and u, contradicting P ≠ 0
            exfalso
            have hP_u : P.mulVec u = 0 := by
              have hfac : P = (A - lam • 1) * (A - lam • 1) := by
                have ht2 : t = 2 * lam := by dsimp [lam'] at hll'; linear_combination hll'
                have hd2 : d = lam * lam := by rw [ht2] at hplam; linear_combination hplam
                simp only [P, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
                  Matrix.mul_one, smul_smul, ht2, hd2]
                ext i j; simp; ring
              rw [hfac, ← Matrix.mulVec_mulVec]
              have h1u : (A - lam • 1).mulVec u = r := by
                rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAu]; abel
              rw [h1u, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAr, sub_self]
            apply hP_ne; ext i j
            obtain ⟨c₀, c₁, c₂, hsp⟩ := hbasis_span (Pi.single j 1)
            have : P.mulVec (Pi.single j 1) = 0 := by
              rw [hsp, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
                Matrix.mulVec_smul, Matrix.mulVec_smul, hPv, hPAv, hP_u]
              simp
            rw [← mulVec_single_apply P i j]; exact congrFun this i
          · -- lam' ≠ lam: let v' = (A - lam I) v, eigenvector for lam'; w = u + v' is cyclic!
            let v' : Fin 3 → K := (A - lam • 1).mulVec v
            have hv'_ne : v' ≠ 0 := by
              intro hz
              dsimp only [v'] at hz
              rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hz
              have : (-lam) • v + (1 : K) • A.mulVec v = 0 := by
                rw [neg_smul, one_smul]; rw [← hz]; abel
              exact one_ne_zero (hv (-lam) 1 this).2
            have hAv' : A.mulVec v' = lam' • v' := by
              have hfac : (A - lam' • 1) * (A - lam • 1) = P := by
                calc (A - lam' • 1) * (A - lam • 1)
                    = A * A - lam • A - lam' • A + (lam' * lam) • (1 : Matrix (Fin 3) (Fin 3) K) := by
                      simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                        Matrix.one_mul, smul_smul]
                      ext i j
                      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                      ring
                  _ = P := by
                      have hd : lam' * lam = d := by dsimp only [lam']; linear_combination -hplam
                      have hs : lam + lam' = t := by dsimp only [lam']; ring
                      dsimp only [P]; rw [hd, ← hs]
                      ext i j
                      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                      ring
              have h0 : (A - lam' • 1).mulVec v' = 0 := by
                change (A - lam' • 1).mulVec ((A - lam • 1).mulVec v) = 0
                rw [Matrix.mulVec_mulVec, hfac, hPv]
              rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
              exact sub_eq_zero.mp h0
            have hind_rv : ∀ c₀ c₁ c₂ : K,
                c₀ • u + c₁ • r + c₂ • v' = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
              intro c₀ c₁ c₂ h
              have hP0 := congrArg P.mulVec h
              have hPv' : P.mulVec v' = 0 := by
                simp [v', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                  Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, hPv, hPAv]
              simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hPr, hPv', smul_zero, add_zero,
                Matrix.mulVec_zero] at hP0
              have hc0 : c₀ = 0 := (smul_eq_zero.mp hP0).resolve_right huP
              subst hc0; simp only [zero_smul, zero_add] at h
              have hA0 := congrArg (A - lam • 1).mulVec h
              simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec,
                Matrix.smul_mulVec, Matrix.one_mulVec, hAr, hAv', sub_self, smul_zero, zero_add,
                Matrix.mulVec_zero] at hA0
              have : (c₂ * (lam' - lam)) • v' = 0 := by
                rw [← hA0, ← sub_smul, smul_smul]
              have hc2' : c₂ = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv'_ne)).resolve_right
                (sub_ne_zero.mpr hll')
              subst hc2'; simp only [zero_smul, add_zero] at h
              exact ⟨rfl, (smul_eq_zero.mp h).resolve_right hr0, rfl⟩
            refine ⟨u + v', fun a₀ a₁ a₂ h => ?_⟩
            -- Rewrite in terms of B = A - lam • 1
            let B : Matrix (Fin 3) (Fin 3) K := A - lam • 1
            have hBu : B.mulVec u = r := by
              simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAu]
            have hBr : B.mulVec r = 0 := by
              simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAr]
            have hBv' : B.mulVec v' = (lam' - lam) • v' := by
              simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv', sub_smul]
            have hA_eq : A = B + lam • 1 := by simp [B]
            have hA2_eq : A * A = B * B + (2 * lam) • B + (lam * lam) • 1 := by
              rw [hA_eq]; ext i j
              simp [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; ring
            have hBw : B.mulVec (u + v') = r + (lam' - lam) • v' := by
              rw [Matrix.mulVec_add, hBu, hBv']
            have hB2w : (B * B).mulVec (u + v') = ((lam' - lam) * (lam' - lam)) • v' := by
              rw [← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_add, hBr, zero_add,
                Matrix.mulVec_smul, hBv', smul_smul]
            rw [hA2_eq, hA_eq] at h
            simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hBw, hB2w] at h
            have hcomb :
                (a₀ + a₁ * lam + a₂ * (lam * lam)) • u +
                (a₁ + a₂ * (2 * lam)) • r +
                (a₀ + (a₁ + a₂ * (2 * lam)) * (lam' - lam) +
                  a₂ * ((lam' - lam) * (lam' - lam)) + a₁ * lam + a₂ * (lam * lam)) • v' = 0 := by
              rw [← h]; ext i; simp; ring
            obtain ⟨e0, e1, e2⟩ := hind_rv _ _ _ hcomb
            have ha2_eq : a₂ * ((lam' - lam) * (lam' - lam)) = 0 := by
              linear_combination e2 - e0 - (lam' - lam) * e1
            have ha20 : a₂ = 0 := (mul_eq_zero.mp ha2_eq).resolve_right
              (mul_ne_zero (sub_ne_zero.mpr hll') (sub_ne_zero.mpr hll'))
            subst ha20
            exact ⟨by linear_combination e0 - lam * e1, by linear_combination e1, rfl⟩
        · -- lam ≠ μ: shift u to eigenvector u' = u + (μ - lam)⁻¹ • r
          let u' : Fin 3 → K := u + (μ - lam)⁻¹ • r
          have hml : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlm)
          have hAu' : A.mulVec u' = μ • u' := by
            simp only [u', Matrix.mulVec_add, Matrix.mulVec_smul, hAu, hAr, smul_add, smul_smul]
            ext i; simp; field_simp [hml]; ring
          have hu'P : P.mulVec u' ≠ 0 := by
            simp [u', Matrix.mulVec_add, Matrix.mulVec_smul, hPr, huP]
          exact ⟨u' + v, hfrom_eig u' μ hAu' hu'P⟩

private lemma card_centralizer_class3Mat3 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (A : Matrix (Fin 3) (Fin 3) K) (h1 : ¬ isScalarMat3 A) (h2 : ¬ isClass2Mat3 A) :
    (Finset.univ.filter fun B : Matrix (Fin 3) (Fin 3) K => A * B = B * A).card =
      Fintype.card K ^ 3 := by
  obtain ⟨v, hv⟩ := exists_cyclic_vector3 A h1 h2
  let M : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i j => if j = 0 then v i else if j = 1 then A.mulVec v i else (A * A).mulVec v i
  have hdet : M.det ≠ 0 := det_ne_zero_of_indep3 v (A.mulVec v) ((A * A).mulVec v) hv
  have huM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hspan : ∀ x : Fin 3 → K,
      ∃ c₀ c₁ c₂ : K, x = c₀ • v + c₁ • A.mulVec v + c₂ • (A * A).mulVec v := by
    intro x
    let c := (↑huM.unit⁻¹ : Matrix (Fin 3) (Fin 3) K).mulVec x
    refine ⟨c 0, c 1, c 2, ?_⟩
    have hx : M.mulVec c = x := by
      have hinv : M * (↑huM.unit⁻¹ : Matrix (Fin 3) (Fin 3) K) = 1 := huM.unit.mul_inv
      dsimp only [c]; rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    ext i; have hi := congrFun hx i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
    change M i 0 * c 0 + M i 1 * c 1 + M i 2 * c 2 = x i at hi
    have hM0 : M i 0 = v i := rfl
    have hM1 : M i 1 = A.mulVec v i := rfl
    have hM2 : M i 2 = (A * A).mulVec v i := rfl
    rw [hM0, hM1, hM2] at hi
    change x i = c 0 * v i + c 1 * A.mulVec v i + c 2 * (A * A).mulVec v i
    linear_combination -hi
  have hmem : ∀ B : Matrix (Fin 3) (Fin 3) K,
      A * B = B * A ↔
      ∃ c₀ c₁ c₂ : K, B = c₀ • 1 + c₁ • A + c₂ • (A * A) := by
    intro B
    constructor
    · intro hAB
      obtain ⟨c₀, c₁, c₂, hc⟩ := hspan (B.mulVec v)
      refine ⟨c₀, c₁, c₂, ?_⟩
      let D := B - (c₀ • 1 + c₁ • A + c₂ • (A * A))
      have hDv : D.mulVec v = 0 := by
        simp [D, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hc]
      have hAD : A * D = D * A := by
        simp only [D, mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, mul_assoc, hAB]
      have hDAv : D.mulVec (A.mulVec v) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hAD, ← Matrix.mulVec_mulVec, hDv, Matrix.mulVec_zero]
      have hDA2v : D.mulVec ((A * A).mulVec v) = 0 := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hAD, ← Matrix.mulVec_mulVec,
          hDAv, Matrix.mulVec_zero]
      have hD0 : D = 0 := by
        ext i j
        obtain ⟨d₀, d₁, d₂, hd⟩ := hspan (Pi.single j 1)
        have : D.mulVec (Pi.single j 1) = 0 := by
          rw [hd, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, Matrix.mulVec_smul, hDv, hDAv, hDA2v]
          simp
        rw [← mulVec_single_apply D i j]; exact congrFun this i
      exact sub_eq_zero.mp hD0
    · rintro ⟨c₀, c₁, c₂, rfl⟩
      simp [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  have hinj : Function.Injective
      (fun c : K × K × K => c.1 • (1 : Matrix (Fin 3) (Fin 3) K) + c.2.1 • A + c.2.2 • (A * A)) := by
    intro ⟨a₀, a₁, a₂⟩ ⟨b₀, b₁, b₂⟩ h
    have hv0 := congrArg (fun X : Matrix (Fin 3) (Fin 3) K => X.mulVec v) h
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0
    have : (a₀ - b₀) • v + (a₁ - b₁) • A.mulVec v + (a₂ - b₂) • (A * A).mulVec v = 0 := by
      ext i; have hi := congrFun hv0 i; simp at hi ⊢; linear_combination hi
    obtain ⟨h0, h1', h2'⟩ := hv _ _ _ this
    exact Prod.ext (sub_eq_zero.mp h0) (Prod.ext (sub_eq_zero.mp h1') (sub_eq_zero.mp h2'))
  have hbij :
      (Finset.univ : Finset (K × K × K)).card =
      (Finset.univ.filter fun B : Matrix (Fin 3) (Fin 3) K => A * B = B * A).card := by
    apply Finset.card_bij
      (fun c _ => c.1 • (1 : Matrix (Fin 3) (Fin 3) K) + c.2.1 • A + c.2.2 • (A * A))
    · intro ⟨c₀, c₁, c₂⟩ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _).mpr ⟨c₀, c₁, c₂, rfl⟩⟩
    · intro c₁ _ c₂ _ h
      exact hinj h
    · intro B hB
      obtain ⟨c₀, c₁, c₂, hc⟩ := (hmem B).mp (Finset.mem_filter.mp hB).2
      exact ⟨(c₀, c₁, c₂), Finset.mem_univ _, hc.symm⟩
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
  ring

private lemma part7_mat3 (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    let q := Fintype.card K
    Fintype.card (Matrix (Fin 3) (Fin 3) K) = q ^ 9 ∧
    commutingPairs (Matrix (Fin 3) (Fin 3) K) =
      q ^ 12 + q ^ 11 + 2 * q ^ 10 - 2 * q ^ 8 - 2 * q ^ 7 + q ^ 5 ∧
    ¬ Fintype.card (Matrix (Fin 3) (Fin 3) K) ∣ commutingPairs (Matrix (Fin 3) (Fin 3) K) := by
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hcard : Fintype.card (Matrix (Fin 3) (Fin 3) K) = q ^ 9 := card_matrix_fin3 K
  have hcp : commutingPairs (Matrix (Fin 3) (Fin 3) K) =
      q ^ 12 + q ^ 11 + 2 * q ^ 10 - 2 * q ^ 8 - 2 * q ^ 7 + q ^ 5 := by
    let f : Matrix (Fin 3) (Fin 3) K → ℕ :=
      fun A => (Finset.univ.filter fun B : Matrix (Fin 3) (Fin 3) K => A * B = B * A).card
    have hsplit : commutingPairs (Matrix (Fin 3) (Fin 3) K) = ∑ A, f A := by
      unfold commutingPairs
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A _ => ?_
      change _ = (Finset.univ.filter fun B : Matrix (Fin 3) (Fin 3) K => A * B = B * A).card
      rw [Finset.card_filter]
    rw [hsplit]
    let S1 := Finset.univ.filter fun A : Matrix (Fin 3) (Fin 3) K => isScalarMat3 A
    let S2 := Finset.univ.filter fun A : Matrix (Fin 3) (Fin 3) K => isClass2Mat3 A
    let S3 := Finset.univ.filter fun A : Matrix (Fin 3) (Fin 3) K =>
      ¬ isScalarMat3 A ∧ ¬ isClass2Mat3 A
    have hS1 : S1.card = q := by
      apply Finset.card_bij (fun A _ => A 0 0)
      · intro _ _; simp
      · intro A₁ h₁ A₂ h₂ heq
        obtain ⟨a₁, rfl⟩ := (Finset.mem_filter.mp h₁).2
        obtain ⟨a₂, rfl⟩ := (Finset.mem_filter.mp h₂).2
        simp at heq; rw [heq]
      · intro a _
        exact ⟨a • 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩, by simp⟩
    have hS2 : S2.card = q * (q ^ 3 - 1) * (q ^ 2 + q + 1) := card_class2Mat3 K
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro A h₁ h₂
      exact class1_disjoint_class2 (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]
      intro A h₁₂ h₃
      rcases (Finset.mem_filter.mp h₃).2 with ⟨hn1, hn2⟩
      rcases Finset.mem_union.mp h₁₂ with h₁ | h₂
      · exact hn1 (Finset.mem_filter.mp h₁).2
      · exact hn2 (Finset.mem_filter.mp h₂).2
    have huniv : S1 ∪ S2 ∪ S3 = Finset.univ := by
      ext A
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hS3 : S3.card = q ^ 9 - q - q * (q ^ 3 - 1) * (q ^ 2 + q + 1) := by
      have ht : S1.card + S2.card + S3.card = q ^ 9 := by
        rw [← Finset.card_union_of_disjoint hdisj12,
            ← Finset.card_union_of_disjoint hdisj12_3, huniv, Finset.card_univ, hcard]
      rw [hS1, hS2] at ht
      omega
    have hsum : ∑ A, f A = ∑ A ∈ S1, f A + ∑ A ∈ S2, f A + ∑ A ∈ S3, f A := by
      rw [← huniv, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
    have hsum1 : ∑ A ∈ S1, f A = q * q ^ 9 := by
      trans ∑ _ ∈ S1, q ^ 9
      · refine Finset.sum_congr rfl fun A hA => ?_
        obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp hA).2
        have : (Finset.univ.filter fun B : Matrix (Fin 3) (Fin 3) K =>
            (a • 1) * B = B * (a • 1)) = Finset.univ := by
          ext B; simp [Matrix.mul_smul, Matrix.smul_mul]
        simp [f, this, hcard]
      · rw [Finset.sum_const, smul_eq_mul, hS1]
    have hsum2 : ∑ A ∈ S2, f A = q * (q ^ 3 - 1) * (q ^ 2 + q + 1) * q ^ 5 := by
      trans ∑ _ ∈ S2, q ^ 5
      · exact Finset.sum_congr rfl fun A hA =>
          card_centralizer_class2Mat3 A (Finset.mem_filter.mp hA).2
      · rw [Finset.sum_const, smul_eq_mul, hS2]
    have hsum3 : ∑ A ∈ S3, f A = (q ^ 9 - q - q * (q ^ 3 - 1) * (q ^ 2 + q + 1)) * q ^ 3 := by
      trans ∑ _ ∈ S3, q ^ 3
      · refine Finset.sum_congr rfl fun A hA => ?_
        rcases (Finset.mem_filter.mp hA).2 with ⟨hn1, hn2⟩
        exact card_centralizer_class3Mat3 A hn1 hn2
      · rw [Finset.sum_const, smul_eq_mul, hS3]
    rw [hsum, hsum1, hsum2, hsum3]
    have hle_c1 : q ≤ q ^ 9 := Nat.le_self_pow (by norm_num) q
    have hle_c12 : q + q * (q ^ 3 - 1) * (q ^ 2 + q + 1) ≤ q ^ 9 := by
      have ht : S1.card + S2.card ≤ q ^ 9 := by
        rw [← Finset.card_union_of_disjoint hdisj12]
        exact (Finset.card_le_univ _).trans (le_of_eq hcard)
      rwa [hS1, hS2] at ht
    have hle_c2 : q * (q ^ 3 - 1) * (q ^ 2 + q + 1) ≤ q ^ 9 - q := by omega
    have hle_1 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
    have hle_r1 : 2 * q ^ 8 ≤ q ^ 12 + q ^ 11 + 2 * q ^ 10 := by
      have : q ^ 8 ≤ q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hle_r2 : 2 * q ^ 7 ≤ q ^ 12 + q ^ 11 + 2 * q ^ 10 - 2 * q ^ 8 := by
      have h8 : 2 * q ^ 8 ≤ 2 * q ^ 10 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by norm_num))
      have h7 : 2 * q ^ 7 ≤ q ^ 11 := by
        calc 2 * q ^ 7 ≤ q * q ^ 7 := Nat.mul_le_mul_right _ hq2
          _ = q ^ 8 := by ring
          _ ≤ q ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    zify [hle_c1, hle_c2, hle_1, hle_r1, hle_r2]
    ring
  have hndvd : ¬ Fintype.card (Matrix (Fin 3) (Fin 3) K) ∣
      commutingPairs (Matrix (Fin 3) (Fin 3) K) := by
    rw [hcard, hcp]
    rintro ⟨k, hk⟩
    have hqpos : 0 < q := by omega
    have hle_r1 : 2 * q ^ 8 ≤ q ^ 12 + q ^ 11 + 2 * q ^ 10 := by
      have : q ^ 8 ≤ q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hle_r2 : 2 * q ^ 7 ≤ q ^ 12 + q ^ 11 + 2 * q ^ 10 - 2 * q ^ 8 := by
      have h8 : 2 * q ^ 8 ≤ 2 * q ^ 10 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by norm_num))
      have h7 : 2 * q ^ 7 ≤ q ^ 11 := by
        calc 2 * q ^ 7 ≤ q * q ^ 7 := Nat.mul_le_mul_right _ hq2
          _ = q ^ 8 := by ring
          _ ≤ q ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hz : (q : ℤ) ^ 9 * k =
        (q : ℤ) ^ 12 + q ^ 11 + 2 * q ^ 10 - 2 * q ^ 8 - 2 * q ^ 7 + q ^ 5 := by
      zify [hle_r1, hle_r2] at hk; exact hk.symm
    have hdvd_z : (q : ℤ) ∣ 1 :=
      ⟨(q : ℤ) ^ 3 * k - (q ^ 6 + q ^ 5 + 2 * q ^ 4 - 2 * q ^ 2 - 2 * q), by
        have hq5_ne : (q : ℤ) ^ 5 ≠ 0 := by positivity
        apply mul_left_cancel₀ hq5_ne
        linear_combination -hz⟩
    have hdvd_n : q ∣ 1 := by exact_mod_cast hdvd_z
    have := Nat.le_of_dvd (by norm_num) hdvd_n
    omega
  exact ⟨hcard, hcp, hndvd⟩

/-! ### Part 8: Steinberg's 3-nilpotent semigroup family -/

private lemma part8_steinberg_gen (n : ℕ) (R : Fin n → Fin n → Bool) :
    letI := steinbergSemigroup n R
    (∀ x : SteinbergS n, x * steinbergZero n = steinbergZero n ∧ steinbergZero n * x = steinbergZero n) ∧
    (∀ x y z : SteinbergS n, x * y * z = steinbergZero n) ∧
    Fintype.card (SteinbergS n) = n + 2 ∧
    semigroupCommutingPairs (SteinbergS n) =
      (n + 2) ^ 2 -
        (Finset.univ.filter fun p : Fin n × Fin n => R p.1 p.2 ≠ R p.2 p.1).card := by
  letI := steinbergSemigroup n R
  have hzero : ∀ x : SteinbergS n, x * steinbergZero n = steinbergZero n ∧ steinbergZero n * x = steinbergZero n := by
    intro x
    cases x with
    | none => exact ⟨rfl, rfl⟩
    | some x' => cases x' <;> exact ⟨rfl, rfl⟩
  have hnil : ∀ x y z : SteinbergS n, x * y * z = steinbergZero n := by
    intro x y z
    have hL : steinbergMul n R x y = none ∨ steinbergMul n R x y = some none := by
      cases x with
      | none => exact Or.inl rfl
      | some x' =>
        cases x' with
        | none => exact Or.inl rfl
        | some i =>
          cases y with
          | none => exact Or.inl rfl
          | some y' =>
            cases y' with
            | none => exact Or.inl rfl
            | some j =>
              change (if R i j then some none else none) = none ∨
                (if R i j then some none else none) = some none
              cases R i j
              · exact Or.inl rfl
              · exact Or.inr rfl
    change steinbergMul n R (steinbergMul n R x y) z = none
    rcases hL with h | h <;> rw [h] <;> rfl
  have hcard : Fintype.card (SteinbergS n) = n + 2 := by
    change Fintype.card (Option (Option (Fin n))) = n + 2; simp
  have hbad :
      (Finset.univ.filter fun p : Fin n × Fin n => R p.1 p.2 ≠ R p.2 p.1).card =
      (Finset.univ.filter fun p : SteinbergS n × SteinbergS n => p.1 * p.2 ≠ p.2 * p.1).card := by
    apply Finset.card_bij (fun p _ => ((some (some p.1) : SteinbergS n), (some (some p.2) : SteinbergS n)))
    · intro ⟨i, j⟩ hij
      have hij' : R i j ≠ R j i := (Finset.mem_filter.mp hij).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change steinbergMul n R (some (some i)) (some (some j)) ≠
        steinbergMul n R (some (some j)) (some (some i))
      intro heq
      change (if R i j then some none else none) = (if R j i then some none else none) at heq
      apply hij'
      cases h1 : R i j <;> cases h2 : R j i
      · rfl
      · rw [h1, h2] at heq; simp at heq
      · rw [h1, h2] at heq; simp at heq
      · rfl
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      simp only [Prod.mk.injEq, Option.some.injEq] at heq
      exact Prod.ext heq.1 heq.2
    · intro ⟨a, b⟩ hab
      have hne : steinbergMul n R a b ≠ steinbergMul n R b a := (Finset.mem_filter.mp hab).2
      clear hab
      cases a with
      | none => exact absurd (show steinbergMul n R none b = steinbergMul n R b none by
          cases b with | none => rfl | some b' => cases b' <;> rfl) hne
      | some a' =>
        cases a' with
        | none => exact absurd (show steinbergMul n R (some none) b = steinbergMul n R b (some none) by
            cases b with | none => rfl | some b' => cases b' <;> rfl) hne
        | some i =>
          cases b with
          | none => exact absurd (show steinbergMul n R (some (some i)) none =
              steinbergMul n R none (some (some i)) from rfl) hne
          | some b' =>
            cases b' with
            | none => exact absurd (show steinbergMul n R (some (some i)) (some none) =
                steinbergMul n R (some none) (some (some i)) from rfl) hne
            | some j =>
              refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              intro hR
              apply hne
              change (if R i j then some none else none) = (if R j i then some none else none)
              rw [hR]
  have hcp : semigroupCommutingPairs (SteinbergS n) =
      (n + 2) ^ 2 -
        (Finset.univ.filter fun p : Fin n × Fin n => R p.1 p.2 ≠ R p.2 p.1).card := by
    have h := card_filter_add_not (fun p : SteinbergS n × SteinbergS n => p.1 * p.2 = p.2 * p.1)
    rw [Fintype.card_prod, hcard] at h
    have hbad' : (Finset.univ.filter fun p : SteinbergS n × SteinbergS n =>
        ¬ (p.1 * p.2 = p.2 * p.1)).card =
        (Finset.univ.filter fun p : Fin n × Fin n => R p.1 p.2 ≠ R p.2 p.1).card := hbad.symm
    rw [hbad'] at h
    have hsq : (n + 2) * (n + 2) = (n + 2) ^ 2 := by ring
    rw [hsq] at h
    unfold semigroupCommutingPairs
    omega
  exact ⟨hzero, hnil, hcard, hcp⟩

private lemma card_upper_pairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = n * (n - 1) / 2 := by
  have hswap : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ h; exact ⟨(b, a), by simpa using h, rfl⟩
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    trans (Finset.univ : Finset (Fin n)).card
    · exact Finset.card_bij (fun p _ => p.1)
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h => by
          rw [Finset.mem_filter] at h₁ h₂
          exact Prod.ext h (h₁.2.symm.trans (h.trans h₂.2)))
        (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    · simp
  have hdisj1 : Disjoint (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj2 : Disjoint ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1))
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) := by
    rw [Finset.disjoint_left]; intro p h12 heq
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 heq
    rcases h12 with h1 | h2
    · exact ne_of_lt h1 heq
    · exact ne_of_gt h2 heq
  have huniv : ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1)) ∪
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) = Finset.univ := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
  have htot := congrArg Finset.card huniv
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      ← hswap, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have hmul : n * (n - 1) = n * n - n := Nat.mul_sub_one n n
  omega

private lemma part8_steinberg_exists (n k : ℕ) (hk : k ≤ n * (n - 1) / 2) :
    ∃ R : Fin n → Fin n → Bool,
      letI := steinbergSemigroup n R
      semigroupCommutingPairs (SteinbergS n) = (n + 2) ^ 2 - 2 * k := by
  let U := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  have hU : k ≤ U.card := by rwa [card_upper_pairs]
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hU
  let R : Fin n → Fin n → Bool := fun i j => decide ((i, j) ∈ T)
  refine ⟨R, ?_⟩
  letI := steinbergSemigroup n R
  rw [(part8_steinberg_gen n R).2.2.2]
  have hrev_lt : ∀ {i j : Fin n}, (i, j) ∈ T → (j, i) ∉ T := by
    intro i j h1 h2
    exact lt_asymm (Finset.mem_filter.mp (hTU h1)).2 (Finset.mem_filter.mp (hTU h2)).2
  let T' := T.image Prod.swap
  have hdisj : Disjoint T T' := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [T', Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h2
    obtain ⟨a, b, hab, rfl, rfl⟩ := h2
    exact hrev_lt h1 hab
  have hset : (Finset.univ.filter fun p : Fin n × Fin n => R p.1 p.2 ≠ R p.2 p.1) = T ∪ T' := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, T',
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, R]
    constructor
    · intro hne
      by_cases h1 : (i, j) ∈ T
      · exact Or.inl h1
      · right
        by_cases h2 : (j, i) ∈ T
        · exact ⟨j, i, h2, rfl, rfl⟩
        · exfalso; apply hne; simp [h1, h2]
    · rintro (h1 | ⟨a, b, hab, rfl, rfl⟩)
      · simp [h1, hrev_lt h1]
      · simp [hab, hrev_lt hab]
  rw [hset, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective T Prod.swap_injective, hTcard]
  ring_nf

private lemma part8_steinberg_ndvd (n : ℕ) (hn : 2 ≤ n) :
    ∃ R : Fin n → Fin n → Bool,
      letI := steinbergSemigroup n R
      ¬ Fintype.card (SteinbergS n) ∣ semigroupCommutingPairs (SteinbergS n) := by
  have hk : 1 ≤ n * (n - 1) / 2 := by
    have : 2 ≤ n * (n - 1) := calc 2 = 2 * 1 := by norm_num
      _ ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    omega
  obtain ⟨R, hR⟩ := part8_steinberg_exists n 1 hk
  refine ⟨R, ?_⟩
  letI := steinbergSemigroup n R
  rw [(part8_steinberg_gen n R).2.2.1, hR]
  rintro ⟨m, hm⟩
  have h2 : 2 ≤ (n + 2) ^ 2 := by nlinarith
  have hz : (n + 2 : ℤ) * m = (n + 2 : ℤ) ^ 2 - 2 := by zify [h2] at hm; exact hm.symm
  have hdvd_z : (n + 2 : ℤ) ∣ 2 := ⟨(n + 2 : ℤ) - m, by linear_combination hz⟩
  have hdvd_n : n + 2 ∣ 2 := by exact_mod_cast hdvd_z
  have := Nat.le_of_dvd (by norm_num) hdvd_n
  omega

/-! ### Part 1: Parent checks -/

private lemma end_fin2_comm : commutingPairs (Function.End (Fin 2)) = 10 := by
  let e : Function.End (Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun f => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl }
  let app (p : Fin 2 × Fin 2) (i : Fin 2) : Fin 2 := if i = 0 then p.1 else p.2
  have h : commutingPairs (Function.End (Fin 2)) =
      (Finset.univ.filter fun pq : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
        (app pq.1 (app pq.2 0), app pq.1 (app pq.2 1)) =
        (app pq.2 (app pq.1 0), app pq.2 (app pq.1 1))).card := by
    unfold commutingPairs
    apply Finset.card_bij (fun fg _ => (e fg.1, e fg.2))
    · intro ⟨f, g⟩ hfg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfg ⊢
      have h0 := congrFun hfg 0
      have h1 := congrFun hfg 1
      have ha : ∀ (h : Function.End (Fin 2)) (i : Fin 2), app (e h) i = h i := fun h i => by
        fin_cases i <;> rfl
      simp only [ha]
      exact Prod.ext h0 h1
    · intro ⟨f₁, g₁⟩ _ ⟨f₂, g₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (e.injective heq.1) (e.injective heq.2)
    · intro ⟨p, q⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      refine ⟨(e.symm p, e.symm q), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext i
      fin_cases i
      · exact congrArg Prod.fst hpq
      · exact congrArg Prod.snd hpq
  rw [h]
  decide

private lemma end_fin3_comm : commutingPairs (Function.End (Fin 3)) = 141 := by
  let e : Function.End (Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun f => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c⟩ => rfl }
  let app (p : Fin 3 × Fin 3 × Fin 3) (i : Fin 3) : Fin 3 :=
    match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
  have h : commutingPairs (Function.End (Fin 3)) =
      ∑ p : Fin 3 × Fin 3 × Fin 3,
        (Finset.univ.filter fun q : Fin 3 × Fin 3 × Fin 3 =>
          (app p (app q 0), app p (app q 1), app p (app q 2)) =
          (app q (app p 0), app q (app p 1), app q (app p 2))).card := by
    unfold commutingPairs
    have hbij :
        (Finset.univ.filter fun fg : Function.End (Fin 3) × Function.End (Fin 3) =>
          fg.1 * fg.2 = fg.2 * fg.1).card =
        (Finset.univ.filter fun pq : (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) =>
          (app pq.1 (app pq.2 0), app pq.1 (app pq.2 1), app pq.1 (app pq.2 2)) =
          (app pq.2 (app pq.1 0), app pq.2 (app pq.1 1), app pq.2 (app pq.1 2))).card := by
      apply Finset.card_bij (fun fg _ => (e fg.1, e fg.2))
      · intro ⟨f, g⟩ hfg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfg ⊢
        have ha : ∀ (h : Function.End (Fin 3)) (i : Fin 3), app (e h) i = h i := fun h i => by
          fin_cases i <;> rfl
        simp only [ha]
        exact Prod.ext (congrFun hfg 0) (Prod.ext (congrFun hfg 1) (congrFun hfg 2))
      · intro ⟨f₁, g₁⟩ _ ⟨f₂, g₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (e.injective heq.1) (e.injective heq.2)
      · intro ⟨p, q⟩ hpq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
        refine ⟨(e.symm p, e.symm q), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext i; fin_cases i
        · exact congrArg Prod.fst hpq
        · exact congrArg (Prod.fst ∘ Prod.snd) hpq
        · exact congrArg (Prod.snd ∘ Prod.snd) hpq
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_filter]
  rw [h]
  decide

private lemma part1_parent :
    Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 ∧
      commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 88 ∧
      ¬ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∣
        commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      Fintype.card (Function.End (Fin 2)) = 4 ∧ commutingPairs (Function.End (Fin 2)) = 10 ∧
      ¬ Fintype.card (Function.End (Fin 2)) ∣ commutingPairs (Function.End (Fin 2)) ∧
      Fintype.card (Function.End (Fin 3)) = 27 ∧ commutingPairs (Function.End (Fin 3)) = 141 ∧
      ¬ Fintype.card (Function.End (Fin 3)) ∣ commutingPairs (Function.End (Fin 3)) := by
  have hm := part6_mat2 (ZMod 2)
  have hz2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hc2 : Fintype.card (Function.End (Fin 2)) = 4 := by
    change Fintype.card (Fin 2 → Fin 2) = 4; simp
  have hc3 : Fintype.card (Function.End (Fin 3)) = 27 := by
    change Fintype.card (Fin 3 → Fin 3) = 27; simp
  refine ⟨?_, ?_, ?_, hc2, end_fin2_comm, ?_, hc3, end_fin3_comm, ?_⟩
  · simpa [hz2] using hm.1
  · simpa [hz2] using hm.2.1
  · simpa [hz2] using hm.2.2.1
  · rw [hc2, end_fin2_comm]; norm_num
  · rw [hc3, end_fin3_comm]; norm_num

end OMA.P_mo_404249_c2

open OMA.S_mo_404249_c2 OMA.P_mo_404249_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_404249_c2.main :=
  ⟨part1_parent, part2_group, part3_yuan, part4_mixed, part5_corner,
   part6_mat2, part7_mat3, ⟨part8_steinberg_gen, part8_steinberg_exists, part8_steinberg_ndvd⟩⟩
