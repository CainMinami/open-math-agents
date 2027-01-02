import OMAStatements.S_mo_365106_c2

section
open OMA.S_mo_365106_c2 MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

private noncomputable abbrev qm (I : Ideal (Poly K n)) (a : Multi n) :=
  Ideal.Quotient.mk I (monomial a (1 : K))

private theorem qm_add (I : Ideal (Poly K n)) (a b : Multi n) :
    qm I (a + b) = qm I a * qm I b := by
  rw [← map_mul, monomial_mul, mul_one]

private theorem qm_top (I : Ideal (Poly K n)) : Submodule.span K (Set.range (qm I)) = ⊤ := by
  rw [show qm I = (Ideal.Quotient.mkₐ K I).toLinearMap ∘ basisMonomials (Fin n) K from rfl,
    Set.range_comp, ← Submodule.map_span, (basisMonomials _ K).span_eq, Submodule.map_top,
    LinearMap.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective K I

private theorem pr_le (I : Ideal (Poly K n)) {a b : Multi n} (h : a ≤ b) :
    principal I b ≤ principal I a :=
  Ideal.span_singleton_le_span_singleton.mpr
    (map_dvd _ (monomial_dvd_monomial.mpr ⟨.inr h, dvd_rfl⟩))

private theorem present_rows {P : Type} [PartialOrder P] (I : Ideal (Poly K n))
    (L : (Poly K n ⧸ I) →ₗ[K] (Multi n → K)) (f : Multi n → K)
    (hi : Function.Injective L) (h : ∀ a, L (qm I a) = row f a) :
    Presents P (principal I) ↔ Presents P (blockSpace f) := by
  let g : Ideal (Poly K n ⧸ I) ↪o Submodule K (Multi n → K) :=
    .ofMapLEIff (fun J ↦ (J.restrictScalars K).map L) fun _ _ ↦
      Submodule.map_le_map_iff_of_injective hi _ _
  have hg : g ∘ principal I = blockSpace f := funext fun a ↦ by
    change ((principal I a).restrictScalars K).map L = _
    rw [principal, Ideal.span, ← Submodule.span_smul_of_span_eq_top (qm_top I), Set.smul_singleton,
      Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    exact congrArg (fun v ↦ Submodule.span K (Set.range v)) (funext fun b ↦
      show L (qm I b * qm I a) = row f (a + b) by rw [mul_comm, ← qm_add, h])
  have u : ↥(Set.range (principal I) \ {⊥}) ≃o ↥(g '' (Set.range (principal I) \ {⊥})) :=
    ⟨Equiv.Set.image g _ g.injective, fun {a b} ↦ g.le_iff_le (a := a.1) (b := b.1)⟩
  rw [Set.image_sdiff g.injective, ← Set.range_comp, Set.image_singleton,
    show g ⊥ = ⊥ from Submodule.map_bot _, hg] at u
  exact ⟨fun ⟨v⟩ ↦ ⟨v.trans u⟩, fun ⟨v⟩ ↦ ⟨v.trans u.symm⟩⟩

private theorem qm_strict (I : Ideal (Poly K n)) {N : ℕ}
    (h : ∀ a : Multi n, N ≤ a.degree → monomial a (1 : K) ∈ I)
    (a b : Multi n) (hb : b ≠ 0) (ha : principal I a ≠ ⊥) :
    principal I (a + b) < principal I a := by
  refine lt_of_le_not_ge (pr_le I le_self_add) fun hh ↦ ha (Ideal.span_singleton_eq_bot.mpr ?_)
  obtain ⟨v, hv⟩ : qm I (a + b) ∣ qm I a := Ideal.span_singleton_le_span_singleton.mp hh
  rw [qm_add, mul_assoc] at hv
  have hn : IsNilpotent (qm I b) := ⟨N, by
    rw [← map_pow, monomial_pow, one_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact h _ (by simpa using Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero
      ((Finsupp.degree_eq_zero_iff b).not.mpr hb)))⟩
  exact ((Commute.all _ v).isNilpotent_mul_right hn).isUnit_one_sub.mul_left_eq_zero.mp
    (by rw [mul_sub, mul_one, ← hv, sub_self])

private theorem degree_bound {P : Type} [PartialOrder P] [Finite P]
    (I : Ideal (Poly K n)) {N : ℕ}
    (h : ∀ a : Multi n, N ≤ a.degree → monomial a (1 : K) ∈ I)
    (e : P ≃o {J // J ∈ Set.range (principal I) ∧ J ≠ ⊥})
    (a : Multi n) (ha : principal I a ≠ ⊥) : a.degree < Nat.card P := by
  let S (b : Multi n) : Set P := {x | principal I b ≤ (e x).val}
  suffices ∀ m (b : Multi n), b.degree = m → principal I b ≠ ⊥ → m < (S b).ncard from
    (this _ a rfl ha).trans_le (Set.ncard_le_card _)
  intro m
  induction m with
  | zero =>
    exact fun b _ hb ↦ (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨e.symm ⟨_, ⟨b, rfl⟩, hb⟩, by simp [S]⟩
  | succ m ih =>
    intro b hd hb
    obtain ⟨c, hc, hdeg⟩ := Finsupp.exists_le_degree_eq b m (by omega)
    obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hc
    have hn := ne_bot_of_le_ne_bot hb (pr_le I (le_self_add : c ≤ c + d))
    have hlt := qm_strict I h c d (by rintro rfl; simp_all) hn
    exact (ih c hdeg hn).nat_succ_le.trans_lt (Set.ncard_lt_ncard <| Set.ssubset_iff_exists.mpr
      ⟨fun x hx ↦ hlt.le.trans hx, e.symm ⟨_, ⟨_, rfl⟩, hb⟩, by simp [S, hlt.not_ge]⟩)

private theorem dimension_bound {P : Type} [PartialOrder P] [Finite P]
    (I : Ideal (Poly K n)) (h : Admissible I)
    (e : P ≃o {J // J ∈ Set.range (principal I) ∧ J ≠ ⊥}) :
    n ≤ Nat.card P := by
  have hn (i : Fin n) : principal I (Finsupp.single i 1) ≠ ⊥ := fun hi ↦ by
    simpa using h.2 _ (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.span_singleton_eq_bot.mp hi))
      (Finsupp.single i 1) (by simp)
  have hu : Function.Injective fun i ↦ e.symm ⟨_, ⟨_, rfl⟩, hn i⟩ := by
    intro i j hij
    have hem : qm I (Finsupp.single i 1) ∈ principal I (Finsupp.single j 1) :=
      (congrArg Subtype.val (e.symm.injective hij)).le (Ideal.mem_span_singleton_self _)
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hem
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    by_contra hne
    simpa [coeff_mul_X', Ne.symm hne] using
      h.2 (X i - p * X j) (Ideal.Quotient.eq.mp hv.symm) (Finsupp.single i 1) (by simp)
  simpa using Nat.card_le_card_of_injective _ hu

private theorem quotient_local (I : Ideal (Poly K n)) (h : Admissible I) :
    IsLocalRing (Poly K n ⧸ I) := by
  obtain ⟨N, hN⟩ := h.1
  let c : Poly K n ⧸ I →+* K :=
    Ideal.Quotient.lift I constantCoeff fun p hp ↦ h.2 p hp 0 (by simp)
  have hc : (RingHom.ker c).IsMaximal := RingHom.ker_isMaximal_of_surjective c fun x ↦
    ⟨Ideal.Quotient.mk I (C x), constantCoeff_C _ x⟩
  refine .of_unique_max_ideal ⟨_, hc, fun J hJ ↦ (hc.eq_of_le hJ.ne_top fun x hx ↦ ?_).symm⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hX (i) : Ideal.Quotient.mk I (X i) ∈ J := hJ.isPrime.mem_of_pow_mem N (by
    rw [← map_pow, X_pow_eq_monomial,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hN _ (Finsupp.degree_single i N).ge)]
    exact J.zero_mem)
  refine (Ideal.span_le.mpr (Set.image_subset_iff.mpr fun i _ ↦ hX i) :
    Ideal.span (X '' Set.univ) ≤ J.comap (Ideal.Quotient.mk I))
    (mem_ideal_span_X_image.mpr fun m hm ↦ ?_)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (show m ≠ 0 by rintro rfl; exact mem_support_iff.mp hm hx)
  exact ⟨i, trivial, hi⟩

private noncomputable def rowMap (I : Ideal (Poly K n))
    (t : (Poly K n ⧸ I) →ₗ[K] K) : (Poly K n ⧸ I) →ₗ[K] (Multi n → K) :=
  LinearMap.pi fun b ↦ t.comp (LinearMap.mulRight K (qm I b))

private theorem rowMap_inj (I : Ideal (Poly K n)) (t : (Poly K n ⧸ I) →ₗ[K] K)
    (ht : ∀ x, (∀ y, t (x * y) = 0) → x = 0) : Function.Injective (rowMap I t) :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦ ht x <| LinearMap.congr_fun <|
    LinearMap.ext_on_range (qm_top I) (f := t.comp (LinearMap.mulLeft K x)) (g := 0) (congrFun hx)

private theorem lc_row (I : Ideal (Poly K n)) (t : (Poly K n ⧸ I) →ₗ[K] K) (f : Multi n → K)
    (h : ∀ a, rowMap I t (qm I a) = row f a) (p : Poly K n) :
    Finsupp.linearCombination K (row f) (AddMonoidAlgebra.coeff p) =
      rowMap I t (Ideal.Quotient.mk I p) := by
  rw [← funext h]
  exact (Finsupp.apply_linearCombination K ((rowMap I t).comp (Ideal.Quotient.mkₐ K I).toLinearMap)
    (basisMonomials (Fin n) K) _).symm.trans
    (congrArg _ ((basisMonomials _ K).linearCombination_repr p))

theorem OMA.solution : type_of% @OMA.S_mo_365106_c2.main := by
  intro K _ n P _
  constructor
  · rintro ⟨I, hI, _, ⟨_, t, ht⟩, ⟨e⟩⟩
    obtain ⟨N, hN⟩ := hI.1
    have : Finite P := by
      have := ((Finsupp.finite_of_degree_lt (σ := Fin n) N).image (principal I)).to_subtype
      refine Finite.of_injective (β := principal I '' {a | a.degree < N})
        (fun p ↦ ⟨(e p).val, ?_⟩) fun p q h ↦ e.injective (Subtype.ext (congrArg Subtype.val h :))
      obtain ⟨⟨a, ha⟩, h0⟩ := (e p).property
      exact ⟨a, not_le.mp fun hh ↦ h0 (ha ▸ Ideal.span_singleton_eq_bot.mpr
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hN _ hh))), ha⟩
    let f (a : Multi n) := t (qm I a)
    have hm (a : Multi n) : rowMap I t (qm I a) = row f a :=
      funext fun b ↦ congrArg t (qm_add I a b).symm
    have hi := rowMap_inj I t ht
    refine ⟨dimension_bound I hI e, f, fun a ha ↦ ?_, fun c hc a ha ↦ ?_,
      (present_rows I _ f hi hm).mp ⟨e⟩⟩
    · have h0 : qm I a = 0 := Ideal.span_singleton_eq_bot.mp
        (of_not_not fun h ↦ (degree_bound I hN e a h).not_ge ha)
      exact (congrArg t h0).trans (map_zero t)
    · exact hI.2 (AddMonoidAlgebra.ofCoeff c) (Ideal.Quotient.eq_zero_iff_mem.mp
        ((map_eq_zero_iff _ hi).mp ((lc_row I t f hm _).symm.trans hc))) a ha
  · rintro ⟨_, f, hf, hs, hp⟩
    let φ := (basisMonomials (Fin n) K).constr K f
    let I : Ideal (Poly K n) :=
      { carrier := {p | ∀ r, φ (p * r) = 0}
        zero_mem' := by simp
        add_mem' := fun hp hq r ↦ by simp [add_mul, hp r, hq r]
        smul_mem' := fun c _ hp r ↦ by rw [smul_eq_mul, mul_comm c, mul_assoc]; exact hp _ }
    let t : (Poly K n ⧸ I) →ₗ[K] K :=
      (I.restrictScalars K).liftQ φ fun p hp ↦ by simpa using hp 1
    have hm (a : Multi n) : rowMap I t (qm I a) = row f a := funext fun b ↦
      (congrArg t (qm_add I a b).symm).trans ((basisMonomials (Fin n) K).constr_basis K f _)
    have ht (x : Poly K n ⧸ I) (hx : ∀ y, t (x * y) = 0) : x = 0 := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr fun r ↦ hx (Ideal.Quotient.mk I r)
    have hi := rowMap_inj I t ht
    have had : Admissible I := by
      refine ⟨⟨Nat.card P, fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hi ?_)⟩,
        fun p hp a ha ↦ hs (AddMonoidAlgebra.coeff p) ((lc_row I t f hm p).trans ?_) a ha⟩
      · exact (hm a).trans ((show row f a = 0 from funext fun b ↦
          hf _ (ha.trans (Finsupp.degree_mono le_self_add))).trans (map_zero _).symm)
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    refine ⟨I, had, quotient_local I had, ⟨?_, t, ht⟩, (present_rows I _ f hi hm).mpr hp⟩
    obtain ⟨N, hN⟩ := had.1
    refine ⟨Submodule.fg_def.mpr ⟨_, (Finsupp.finite_of_degree_lt N).image (qm I), ?_⟩⟩
    rw [eq_top_iff, ← qm_top I, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    by_cases ha : a.degree < N
    · exact Submodule.subset_span ⟨a, ha, rfl⟩
    · rw [show qm I a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hN a (by omega))]
      exact zero_mem _

end
