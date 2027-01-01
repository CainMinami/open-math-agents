import OMAStatements.S_mo_299998_c2

open scoped Pointwise
open OMA.S_mo_299998_c2 MulAction

private lemma countOrbits {G X : Type} [Group G] [MulAction G X] [Finite G] [Finite X]
    (d : ℕ) (h : ∀ x : X, Nat.card (orbit G x) = d) :
    Nat.card X = d * Nat.card (Quotient (orbitRel G X)) := by
  classical
  let inst := Fintype.ofFinite (Quotient (orbitRel G X))
  rw [Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer G X), Nat.card_sigma]
  simp_rw [← Nat.card_congr (orbitEquivQuotientStabilizer G _), h]
  simp [Nat.card_eq_fintype_card, mul_comm]

private lemma invariantDvd {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (S : Set G) (h : ∀ a ∈ H, ∀ x ∈ S, a * x ∈ S) : Nat.card H ∣ S.ncard := by
  let X : SubMulAction H G := ⟨S, fun a {_} hx => h a a.property _ hx⟩
  have hf : ∀ x : X, stabilizer H x = ⊥ := by
    intro x
    apply eq_bot_iff.mpr
    intro a ha
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply mul_right_cancel (b := x.val)
    rw [show ((1 : H) : G) = 1 from rfl, one_mul]
    exact congrArg Subtype.val (mem_stabilizer_iff.mp ha)
  change Nat.card H ∣ Nat.card X
  rw [Nat.card_congr (selfEquivOrbitsQuotientProd hf), Nat.card_prod]
  exact dvd_mul_left _ _

private lemma cyclicOrbit (n : ℕ) (s : subsets n) :
    Nat.card (orbit (Cycle n) s) = qInt 1 (2*n+1) := by
  let H := stabilizer (Cycle n) s
  have hd : Nat.card H ∣ n := by
    have hs : s.val.ncard = n := s.property
    conv_rhs => rw [← hs]
    apply invariantDvd
    intro a ha x hx
    have he : a • s.val = s.val := congrArg Subtype.val (mem_stabilizer_iff.mp ha)
    exact he ▸ (Set.smul_mem_smul_set hx : a • x ∈ a • s.val)
  have hc : Nat.card (Cycle n) = 2*n+1 := Nat.card_zmod _
  have hd' := H.card_subgroup_dvd_card
  rw [hc] at hd'
  have hh : Nat.card H = 1 := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd 2)).mp hd')
  have he := Nat.card_congr (orbitProdStabilizerEquivGroup (Cycle n) s)
  rw [Nat.card_prod, hc, hh, mul_one] at he
  simpa [qInt] using he

private lemma binom (n : ℕ) : (2*n+1).choose n = (2*n+1) * catalan n := by
  have h := Nat.choose_mul_succ_eq (2*n) n
  rw [show 2*n+1-n = n+1 by omega, ← Nat.centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
  rw [← h, Nat.succ_eq_add_one]
  ring

private lemma smallDivisor (q n d : ℕ) (hq : 1 ≤ q)
    (a : d ∣ q^n - 1) (b : d ∣ q^(2*n+1) - 1) : d ∣ q - 1 := by
  have h : 1 ≡ q^n [MOD d] := (Nat.modEq_iff_dvd' (Nat.one_le_pow n q hq)).mpr a
  have k : 1 ≡ q^(2*n+1) [MOD d] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ q hq)).mpr b
  have t := (h.pow 2).mul_right q
  rw [one_pow, one_mul, ← pow_mul, Nat.mul_comm n 2, ← pow_succ] at t
  exact (Nat.modEq_iff_dvd' hq).mp (k.trans t.symm)

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]
omit [Finite F] [Finite E] in
private lemma scalarFix (n : ℕ) (W : planes F E n) (a : Fˣ) :
    Units.map (algebraMap F E).toMonoidHom a ∈ stabilizer Eˣ W := by
  let b := Units.map (algebraMap F E).toMonoidHom a
  apply mem_stabilizer_iff.mpr
  apply Subtype.ext
  change b.val • W.val = W.val
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  have hb : ∀ y : E, b.val • y = (a : F) • y := fun y => (Algebra.smul_def _ _).symm
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hb]
    exact W.val.smul_mem _ hy
  · intro hx
    refine ⟨(↑a⁻¹ : F) • x, W.val.smul_mem _ hx, ?_⟩
    rw [hb, smul_smul, Units.mul_inv, one_smul]

private lemma fieldOrbit (n : ℕ) (hd : Module.finrank F E = 2*n+1) (W : planes F E n) :
    Nat.card (orbit Eˣ W) = qInt (Nat.card F) (2*n+1) := by
  let H := stabilizer Eˣ W
  let S : Set Eˣ := {x | x.val ∈ W.val}
  have hi : Units.val '' S = (W.val : Set E) \ {0} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, u.ne_zero⟩
    · rintro ⟨hx, hn⟩
      exact ⟨Units.mk0 x hn, hx, rfl⟩
  have hs : Nat.card H ∣ S.ncard := by
    apply invariantDvd
    intro a ha x hx
    have he : a.val • W.val = W.val := congrArg Subtype.val (mem_stabilizer_iff.mp ha)
    have hm := Submodule.smul_mem_pointwise_smul x.val a.val W.val hx
    rw [he] at hm
    exact hm
  rw [← Set.ncard_image_of_injective S Units.val_injective, hi,
    Set.ncard_sdiff_singleton_of_mem W.val.zero_mem] at hs
  change Nat.card H ∣ Nat.card W.val - 1 at hs
  have hw : Module.finrank F W.val = n := W.property
  rw [Module.natCard_eq_pow_finrank (K := F) (V := W.val), hw] at hs
  have hc : Nat.card Eˣ = Nat.card F ^ (2*n+1) - 1 := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := F), hd]
  have hp : 0 < Nat.card F - 1 := Nat.card_units F ▸ (Nat.card_pos (α := Fˣ))
  have hh : Nat.card H = Nat.card F - 1 := by
    apply le_antisymm
    · exact Nat.le_of_dvd hp (smallDivisor _ n _ Nat.card_pos hs (hc ▸ H.card_subgroup_dvd_card))
    rw [← Nat.card_units]
    exact Nat.card_le_card_of_injective (fun a : Fˣ => (⟨_, scalarFix n W a⟩ : H))
      (fun _ _ h => Units.map_injective (f := (algebraMap F E).toMonoidHom)
        (algebraMap F E).injective (congrArg Subtype.val h))
  have he := Nat.card_congr (orbitProdStabilizerEquivGroup Eˣ W)
  rw [Nat.card_prod, hc, hh] at he
  apply Nat.eq_of_mul_eq_mul_right hp
  exact he.trans (geom_sum_mul_of_one_le (show 1 ≤ Nat.card F from Nat.card_pos) _).symm


private abbrev Frames (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :=
  {v : Fin n → V // LinearIndependent K v}

private lemma frameCount (n : ℕ) (F E : Type) [Field F] [Field E] [Algebra F E]
    [Finite F] [Finite E] :
    Nat.card (Frames F E n) =
      Nat.card (Σ W : planes F E n, Frames F W.val n) := by
  let f : (Σ W : planes F E n, Frames F W.val n) → Frames F E n :=
    fun ⟨W,v⟩ => ⟨W.val.subtype ∘ v.val, v.property.map' _ (Submodule.ker_subtype _)⟩
  have spanEq (W : planes F E n) (v : Frames F W.val n) :
      Submodule.span F (Set.range (f ⟨W,v⟩).val) = W.val := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (v.val i).property
    · rw [finrank_span_eq_card (f ⟨W,v⟩).property, Fintype.card_fin]
      exact (show Module.finrank F W.val = n from W.property).symm
  symm
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨W,v⟩ ⟨U,w⟩ h
    have hu : W = U := Subtype.ext (by rw [← spanEq W v, h, spanEq U w])
    subst U
    have hv : v = w := Subtype.ext (funext fun i => Subtype.ext
      (congrArg (fun t : Frames F E n => t.val i) h))
    rw [hv]
  · intro v
    let W : planes F E n := ⟨Submodule.span F (Set.range v.val), by
      change Module.finrank F (Submodule.span F (Set.range v.val)) = n
      rw [finrank_span_eq_card v.property, Fintype.card_fin]⟩
    let w : Fin n → W.val := fun i => ⟨v.val i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hw : LinearIndependent F w := LinearIndependent.of_comp W.val.subtype
      (show LinearIndependent F (W.val.subtype ∘ w) from v.property)
    exact ⟨⟨W, w, hw⟩, rfl⟩

private def factor (q n : ℕ) := ∏ i ∈ Finset.range n, ((q-1)*q^i)

private lemma framesFormula (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [Finite K] [Finite V] (d n : ℕ) (hd : Module.finrank K V = d) (hn : n ≤ d) :
    Nat.card (Frames K V n) = falling (Nat.card K) d n * factor (Nat.card K) n := by
  let inst := Fintype.ofFinite K
  have h := card_linearIndependent (K := K) (V := V) (k := n) (by omega)
  rw [hd, ← Nat.card_eq_fintype_card] at h
  refine h.trans ?_
  unfold falling factor
  rw [← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  have hi : i.val ≤ d := i.isLt.le.trans hn
  unfold qInt
  rw [← mul_assoc, geom_sum_mul_of_one_le (show 1 ≤ Nat.card K from Nat.card_pos),
    Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hi]

private lemma grassmannCount (n : ℕ) (hd : Module.finrank F E = 2*n+1) :
    falling (Nat.card F) (2*n+1) n = Nat.card (planes F E n) * falling (Nat.card F) n n := by
  classical
  let inst := Fintype.ofFinite (planes F E n)
  have hw (W : planes F E n) := framesFormula F W.val n n W.property le_rfl
  have h := frameCount n F E
  rw [framesFormula F E _ _ hd (by omega), Nat.card_sigma] at h
  simp_rw [hw] at h
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    ← mul_assoc] at h
  have hp : 0 < Nat.card F - 1 := Nat.card_units F ▸ (Nat.card_pos (α := Fˣ))
  apply Nat.eq_of_mul_eq_mul_right _ h
  exact Finset.prod_pos fun i _ => Nat.mul_pos hp (pow_pos Nat.card_pos _)

private lemma rotationResult :
    (∀ n : ℕ,
      catalanRule 1 n (catalan n) ∧
      (∀ s : subsets n, Nat.card (MulAction.orbit (Cycle n) s) = qInt 1 (2*n+1)) ∧
      Nat.card (Quotient (MulAction.orbitRel (Cycle n) (subsets n))) = catalan n ∧
      (2*n+1).choose n = qInt 1 (2*n+1) * catalan n) := by
    intro n
    have hc : Nat.card (Cycle n) = 2*n+1 := Nat.card_zmod _
    have hs : Nat.card (subsets n) = (2*n+1).choose n := by
      change {s : Set (Cycle n) | s.ncard = n}.ncard = _
      simpa [Set.ncard_univ, hc] using Set.ncard_powerset_ncard (Set.finite_univ (α := Cycle n)) n
    have h := countOrbits _ (cyclicOrbit n)
    have hb : (2*n+1).choose n = qInt 1 (2*n+1) * catalan n := by simpa [qInt] using binom n
    refine ⟨?_, cyclicOrbit n, Nat.eq_of_mul_eq_mul_left (by simp [qInt])
      (h.symm.trans (hs.trans hb)), hb⟩
    have hf (d : ℕ) : falling 1 d n = d.descFactorial n := by
      simp [falling, qInt, Nat.descFactorial_eq_prod_range]
    unfold catalanRule
    rw [hf, hf, Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, hb, mul_comm]

set_option maxHeartbeats 800000 in
private lemma extensionResult :
    (∀ (n : ℕ) (F E : Type) [Field F] [Field E] [Algebra F E] [Finite F] [Finite E],
      Module.finrank F E = 2*n+1 →
      catalanRule (Nat.card F) n (Nat.card (Quotient (MulAction.orbitRel Eˣ (planes F E n)))) ∧
      (∀ W : planes F E n, Nat.card (MulAction.orbit Eˣ W) = qInt (Nat.card F) (2*n+1)) ∧
      Nat.card (planes F E n) = qInt (Nat.card F) (2*n+1) *
        Nat.card (Quotient (MulAction.orbitRel Eˣ (planes F E n)))) := by
    intro n F E _ _ _ _ _ hd
    have h := countOrbits (G := Eˣ) (X := planes F E n) (qInt (Nat.card F) (2*n+1))
      (fieldOrbit (F := F) (E := E) n hd)
    refine ⟨?_, fieldOrbit (F := F) (E := E) n hd, h⟩
    unfold catalanRule
    rw [grassmannCount (F := F) (E := E) n hd, h]

theorem OMA.solution : type_of% @OMA.S_mo_299998_c2.main :=
  ⟨rotationResult, extensionResult⟩
