import OMAStatements.S_mo_111235_c2

open NumberField NumberField.IsCMField NumberField.Units OMA.S_mo_111235_c2
open scoped ComplexConjugate
variable (K : Type) [Field K] [NumberField K] [IsCMField K]

private theorem fundamental_exists (h : Module.finrank ℚ K = 4) :
    ∃ ε : (𝓞 K)ˣ, Fundamental K ε := by
  have hr : NumberField.Units.rank K = 1 := by
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero]
    rw [IsTotallyComplex.finrank] at h
    omega
  let i : Fin (NumberField.Units.rank K) := ⟨0, by omega⟩
  have hi : (Finset.univ : Finset (Fin (NumberField.Units.rank K))) = {i} := by
    ext j
    have : j = i := Fin.ext (by omega)
    simp [this]
  refine ⟨fundSystem K i, fun u => ?_⟩
  have hu := exist_unique_eq_mul_prod K u
  simp only [hi, Finset.prod_singleton] at hu
  obtain ⟨⟨z,f⟩,hf,huniq⟩ := hu
  refine ⟨(z, f i), hf, ?_⟩
  rintro ⟨w,m⟩ hm
  exact congrArg (fun t : torsion K × (Fin (NumberField.Units.rank K) → ℤ) =>
    (t.1, t.2 i)) (huniq (w, fun _ => m) hm)

private theorem weil_iff (q : ℕ) (x : 𝓞 K) :
    Weil K q x ↔ x * ringOfIntegersComplexConj K x = (q : 𝓞 K) := by
  rw [RingOfIntegers.ext_iff]
  have aux (σ : K →+* ℂ) :
      σ ((↑(x * ringOfIntegersComplexConj K x : 𝓞 K)) : K) = σ (↑(q : 𝓞 K) : K) ↔
        ‖σ (x : K)‖ ^ 2 = (q : ℝ) := by
    change σ ((x : K) * complexConj K x) = σ (q : K) ↔ _
    simp only [map_mul, complexEmbedding_complexConj, map_natCast,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  exact ⟨fun h => let σ : K →+* ℂ := Classical.choice inferInstance
                  σ.injective ((aux σ).mpr (h σ)), fun h σ => (aux σ).mp (congrArg σ h)⟩

private theorem balanced_iff (p n : ℕ) (a : 𝓞 K) :
    Ideal.span {a} ∈ balanced K p n ↔
      Associated (a * ringOfIntegersComplexConj K a) ((p : 𝓞 K) ^ n) := by
  unfold balanced
  rw [Set.mem_ofPred_eq, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton]
  rfl

private theorem norm_form (ε : (𝓞 K)ˣ) (ξ : torsion K) (k : ℤ) :
    unitNorm K (ξ.val * ε ^ k) = unitNorm K ε ^ k := by
  unfold unitNorm
  rw [map_mul, map_zpow, unitsComplexConj_torsion, mul_zpow]
  change ξ.val * ε ^ k * (ξ.val⁻¹ * _) = _
  rw [mul_mul_mul_comm, mul_inv_cancel, one_mul]

private theorem norm_coord (ε : (𝓞 K)ˣ) (k : ℤ) :
    ∃ η : torsion K, unitNorm K ε ^ k = η.val * ε ^ (k + k) := by
  refine ⟨(unitsMulComplexConjInv K ε)⁻¹ ^ k, ?_⟩
  rw [Subgroup.coe_zpow, Subgroup.coe_inv, unitsMulComplexConjInv_apply,
    zpow_add, ← mul_zpow, ← mul_zpow]
  unfold unitNorm
  congr 1
  group
  exact mul_comm _ _

private theorem relativeNorm_mul_unit (a : 𝓞 K) (u : (𝓞 K)ˣ) :
    a * u.val * ringOfIntegersComplexConj K (a * u.val) =
      a * ringOfIntegersComplexConj K a * (unitNorm K u).val := by
  rw [map_mul]
  change _ = a * ringOfIntegersComplexConj K a * (u.val * ringOfIntegersComplexConj K u.val)
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_111235_c2.main := by
  intro K _ _ _ hK p n q hp hn hq
  have hpos : 0 < q := by
    rw [hq]
    exact lt_trans Nat.zero_lt_one (one_lt_pow₀ hp.one_lt hn.ne')
  have hcast : (q : 𝓞 K) = (p : 𝓞 K) ^ n := by rw [hq, Nat.cast_pow]
  refine ⟨?_, ?_, ?_⟩
  · apply (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K)
      (Ideal.absNorm (Ideal.span {(q : 𝓞 K)}))).subset
    intro I hI
    apply Nat.le_of_dvd
    · rw [Ideal.absNorm_span_natCast]
      exact pow_pos hpos _
    apply Ideal.absNorm_dvd_absNorm_of_le
    rw [hcast, ← Ideal.span_singleton_pow, ← (show I * _ = _ from hI)]
    exact Ideal.mul_le_left
  · intro x hx
    apply (balanced_iff K p n x).mpr
    rw [(weil_iff K q x).mp hx, hcast]
  obtain ⟨ε, he⟩ := fundamental_exists K hK
  refine ⟨ε, he, ?_⟩
  intro I hI a ha
  subst I
  have hass := (balanced_iff K p n a).mp hI
  rw [← hcast] at hass
  obtain ⟨d, hd⟩ := hass
  obtain ⟨⟨ζ,m⟩, hm, hu⟩ := he d
  change d = ζ.val * ε ^ m at hm
  refine ⟨d, ζ, m, hd, hm, ?_⟩
  intro x
  constructor
  · rintro ⟨hx, hi⟩
    obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp hi.symm
    have hx' := (weil_iff K q _).mp hx
    rw [relativeNorm_mul_unit] at hx'
    have ha0 : a * ringOfIntegersComplexConj K a ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hd
      exact (Nat.cast_ne_zero.mpr hpos.ne' : (q : 𝓞 K) ≠ 0) hd.symm
    have hd' : d = unitNorm K u := Units.ext (mul_left_cancel₀ ha0 (hd.trans hx'.symm))
    obtain ⟨⟨ξ,k⟩, hk, _⟩ := he u
    change u = ξ.val * ε ^ k at hk
    rw [hk, norm_form] at hd'
    obtain ⟨η,hη⟩ := norm_coord K ε k
    have hmk : k + k = m := congrArg Prod.snd (hu (η,k+k) (hd'.trans hη))
    have hk' : m / 2 = k := by omega
    rw [hk']
    exact ⟨⟨k, hmk.symm⟩, hd', ξ, by rw [hk]⟩
  · rintro ⟨_, htest, ξ, rfl⟩
    refine ⟨(weil_iff K q _).mpr ?_, Ideal.span_singleton_eq_span_singleton.mpr
      (Associated.symm ⟨ξ.val * ε ^ (m / 2), rfl⟩)⟩
    rw [relativeNorm_mul_unit, norm_form, ← htest]
    exact hd
