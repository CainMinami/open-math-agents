import OMAStatements.S_mo_495297_c2

namespace OMA.S_mo_495297_c2_proof

open OMA.S_mo_495297_c2 Polynomial Complex

noncomputable def p : ℚ[X] := X ^ 3 - C 2

lemma pc_p : pc p = X ^ 3 - C (2 : ℂ) := by
  simp [pc, p]

lemma eval_pc_p (z : ℂ) : (pc p).eval z = z ^ 3 - 2 := by
  rw [pc_p]; simp

lemma natDegree_p : p.natDegree = 3 := by
  rw [p]
  compute_degree!

lemma p_ne_zero : p ≠ 0 := by
  intro h0
  have := natDegree_p
  rw [h0] at this
  simp at this

lemma no_rat_root_p (q : ℚ) : p.eval q ≠ 0 := by
  intro h
  simp only [p, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
  have hnum : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hq : q = q.num / q.den := (Rat.num_div_den q).symm
    rw [hq, div_pow] at h
    have hd : (q.den : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr q.den_nz)
    field_simp at h
    linarith
  have hint : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hnum
  have h2dvd_num : (2 : ℤ) ∣ q.num := by
    have h2 : (2 : ℤ) ∣ q.num ^ 3 := ⟨(q.den : ℤ) ^ 3, hint⟩
    exact Int.prime_two.dvd_of_dvd_pow h2
  rcases h2dvd_num with ⟨k, hk⟩
  have h2dvd_den : (2 : ℤ) ∣ (q.den : ℤ) := by
    have h2 : (2 : ℤ) ∣ (q.den : ℤ) ^ 3 := ⟨2 * k ^ 3, by rw [hk] at hint; linarith⟩
    exact Int.prime_two.dvd_of_dvd_pow h2
  have h2num : 2 ∣ q.num.natAbs := ⟨k.natAbs, by omega⟩
  have h2den : 2 ∣ q.den := by exact_mod_cast h2dvd_den
  have hcop := Nat.dvd_gcd h2num h2den
  rw [q.reduced] at hcop
  omega

lemma irreducible_p : Irreducible p := by
  constructor
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_p] at this
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by rintro rfl; simp [p_ne_zero] at hab
    have hb0 : b ≠ 0 := by rintro rfl; simp [p_ne_zero] at hab
    have hdeg : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, natDegree_p]
    have hno1 (q : ℚ[X]) (hq : q.natDegree = 1) (hdvd : q ∣ p) : False := by
      have hlc : q.coeff 1 ≠ 0 := by
        rw [← hq]; exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hq)
      let r : ℚ := -q.coeff 0 / q.coeff 1
      have hr : q.eval r = 0 := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : q.natDegree ≤ 1)]
        simp [r]
        field_simp
        ring
      rcases hdvd with ⟨c, hc⟩
      apply no_rat_root_p r
      rw [hc, eval_mul, hr, zero_mul]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      have h0 : a.coeff 0 ≠ 0 := by
        intro hc; apply ha0; rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]
      exact (isUnit_iff_ne_zero.mpr h0).map C
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have h0 : b.coeff 0 ≠ 0 := by
          intro hc; apply hb0; rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc, map_zero]
        exact (isUnit_iff_ne_zero.mpr h0).map C
      · exfalso
        have : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases this with h1 | h1
        · exact hno1 a h1 ⟨b, hab⟩
        · exact hno1 b h1 ⟨a, by rw [mul_comm, hab]⟩

lemma zero_not_mem_critVal : (0 : ℂ) ∉ critVal p := by
  rintro ⟨z, hz, hz0⟩
  rw [pc_p] at hz hz0
  simp only [derivative_sub, derivative_pow, derivative_X, derivative_C, sub_zero, eval_mul,
    eval_natCast, eval_pow, eval_X, mul_one, Nat.cast_ofNat] at hz
  have hz' : z = 0 := by
    have : z ^ 2 = 0 := by
      rcases mul_eq_zero.mp hz with h3 | hz2
      · norm_num at h3
      · exact hz2
    exact eq_zero_of_pow_eq_zero this
  rw [hz'] at hz0
  simp at hz0

lemma neg_two_mem_critVal : (-2 : ℂ) ∈ critVal p := by
  refine ⟨0, ?_, ?_⟩ <;> rw [pc_p] <;> simp

lemma cube_root_two_exists : ∃ z₀ : Fiber p 0, True := by
  have hr : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨⟨Complex.ofReal ((2 : ℝ) ^ (1 / 3 : ℝ)), ?_⟩, trivial⟩
  rw [eval_pc_p, ← Complex.ofReal_pow, hr]
  norm_num

/-- Subgroup of fiber permutations acting by multiplication by a cube root of unity. -/
def rotSubgroup : Subgroup (Equiv.Perm (Fiber p 0)) where
  carrier := {σ | ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ ∀ z : Fiber p 0, (σ z).1 = ζ * z.1}
  mul_mem' := by
    rintro σ τ ⟨ζ₁, hζ₁, hσ⟩ ⟨ζ₂, hζ₂, hτ⟩
    refine ⟨ζ₁ * ζ₂, by rw [mul_pow, hζ₁, hζ₂, one_mul], fun z => ?_⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hσ, hτ, mul_assoc]
  one_mem' := ⟨1, one_pow 3, fun z => by simp⟩
  inv_mem' := by
    rintro σ ⟨ζ, hζ, hσ⟩
    refine ⟨ζ⁻¹, by rw [inv_pow, hζ, inv_one], fun z => ?_⟩
    have h1 := hσ (σ⁻¹ z)
    have hinv : σ (σ⁻¹ z) = z := by simp
    rw [hinv] at h1
    have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
    rw [h1, inv_mul_cancel_left₀ hζ0]

lemma monodromy_le_rot : monodromyGroup p 0 ≤ rotSubgroup := by
  rw [monodromyGroup, Subgroup.closure_le]
  rintro σ ⟨γ, hγ, hlift⟩
  obtain ⟨z₀, _⟩ := cube_root_two_exists
  obtain ⟨Γ₀, hΓ₀⟩ := hlift z₀
  have hΓ₀_ne : ∀ t, Γ₀ t ≠ 0 := by
    intro t ht
    have h1 := hΓ₀ t
    rw [eval_pc_p, ht] at h1
    simp only [zero_pow (by decide : 3 ≠ 0), zero_sub] at h1
    exact hγ t (h1 ▸ neg_two_mem_critVal)
  have hz₀_ne : z₀.1 ≠ 0 := by
    simpa [Γ₀.source] using hΓ₀_ne 0
  let ζ : ℂ := (σ z₀).1 / z₀.1
  have hζ3 : ζ ^ 3 = 1 := by
    have h1 : (σ z₀).1 ^ 3 = 2 := by
      have := (σ z₀).2; rw [eval_pc_p] at this; linear_combination this
    have h2 : z₀.1 ^ 3 = 2 := by
      have := z₀.2; rw [eval_pc_p] at this; linear_combination this
    simp only [ζ, div_pow, h1, h2]
    norm_num
  refine ⟨ζ, hζ3, fun z => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hlift z
  let f : unitInterval → ℂ := fun t => Γ t / Γ₀ t
  have hf_cont : Continuous f := Γ.continuous.div Γ₀.continuous hΓ₀_ne
  have hf_cube : ∀ t, (f t) ^ 3 = 1 := by
    intro t
    have h1 := hΓ t
    have h2 := hΓ₀ t
    rw [eval_pc_p] at h1 h2
    have h3 : (Γ t) ^ 3 = (Γ₀ t) ^ 3 := by linear_combination h1 - h2
    simp only [f, div_pow, h3]
    exact div_self (pow_ne_zero 3 (hΓ₀_ne t))
  have hfin : ({w : ℂ | w ^ 3 = 1} : Set ℂ).Finite := by
    have hne : (X ^ 3 - 1 : ℂ[X]) ≠ 0 := by
      intro h0; have := congrArg (eval 0) h0; simp at this
    have : {w : ℂ | w ^ 3 = 1} = (X ^ 3 - 1 : ℂ[X]).roots.toFinset := by
      ext w
      simp [hne, sub_eq_zero]
    rw [this]
    exact Finset.finite_toSet _
  have hconst : f 1 = f 0 := by
    by_contra hne
    have hrange : Set.range f ⊆ {w : ℂ | w ^ 3 = 1} := by
      rintro _ ⟨t, rfl⟩; exact hf_cube t
    have hfin_r : (Set.range f).Finite := hfin.subset hrange
    have hpre : IsPreconnected (Set.range f) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image f hf_cont.continuousOn
    have hU : IsOpen ({f 0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have hV : IsOpen ((Set.range f \ {f 0})ᶜ : Set ℂ) :=
      (hfin_r.sdiff).isClosed.isOpen_compl
    have hcov : Set.range f ⊆ ({f 0}ᶜ : Set ℂ) ∪ ((Set.range f \ {f 0})ᶜ : Set ℂ) := by
      intro x hx
      by_cases hx0 : x = f 0
      · right; simp [hx0]
      · left; exact hx0
    have h1 : (Set.range f ∩ ({f 0}ᶜ : Set ℂ)).Nonempty := ⟨f 1, ⟨1, rfl⟩, hne⟩
    have h2 : (Set.range f ∩ ((Set.range f \ {f 0})ᶜ : Set ℂ)).Nonempty :=
      ⟨f 0, ⟨0, rfl⟩, by simp⟩
    obtain ⟨x, hx, hx1, hx2⟩ := hpre _ _ hU hV hcov h1 h2
    exact hx2 ⟨hx, hx1⟩
  simp only [f, Γ.source, Γ.target, Γ₀.source, Γ₀.target] at hconst
  have hσz₀_ne : (σ z₀).1 ≠ 0 := by
    simpa [Γ₀.target] using hΓ₀_ne 1
  simp only [ζ]
  field_simp [hz₀_ne, hσz₀_ne] at hconst ⊢
  linear_combination hconst

lemma monodromy_pow_three (g : monodromyGroup p 0) : g ^ 3 = 1 := by
  have hg : g.1 ∈ rotSubgroup := monodromy_le_rot g.2
  rcases hg with ⟨ζ, hζ, hact⟩
  apply Subtype.ext
  ext z
  simp only [Subgroup.coe_pow, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq]
  change (g.1 (g.1 (g.1 z))).1 = z.1
  rw [hact, hact, hact]
  linear_combination z.1 * hζ

lemma gal_has_order_two : ∃ τ : p.Gal, τ ^ 2 = 1 ∧ τ ≠ 1 := by
  let f : p.SplittingField →ₐ[ℚ] ℂ :=
    Polynomial.SplittingField.lift p (IsAlgClosed.splits (p.map (algebraMap ℚ ℂ)))
  have hf_inj : Function.Injective f := f.injective
  have hpmap_ne : p.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h0
    have := natDegree_p
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, h0] at this
    simp at this
  have hsplits_sf : Polynomial.Splits (p.map (algebraMap ℚ p.SplittingField)) :=
    Polynomial.SplittingField.splits p
  have hconj_mem : ∀ x : p.SplittingField, starRingEnd ℂ (f x) ∈ Set.range f := by
    intro x
    have hsub : Algebra.adjoin ℚ (p.rootSet p.SplittingField) = ⊤ :=
      Polynomial.SplittingField.adjoin_rootSet p
    have hx : x ∈ Algebra.adjoin ℚ (p.rootSet p.SplittingField) := by rw [hsub]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro r hr
      have hroot : Polynomial.aeval (starRingEnd ℂ (f r)) p = 0 := by
        have h1 : Polynomial.aeval (f r) p = 0 := by
          rw [Polynomial.aeval_algHom_apply, (Polynomial.mem_rootSet.mp hr).2, map_zero]
        simp only [p, map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_ofNat,
          sub_eq_zero] at h1 ⊢
        rw [← map_pow, h1]
        exact map_ofNat (starRingEnd ℂ) 2
      have hcard := Polynomial.Splits.roots_map hsplits_sf f.toRingHom
      have hcomp : f.toRingHom.comp (algebraMap ℚ p.SplittingField) = algebraMap ℚ ℂ :=
        f.comp_algebraMap
      rw [Polynomial.map_map, hcomp] at hcard
      have hmem : starRingEnd ℂ (f r) ∈ (p.map (algebraMap ℚ ℂ)).roots := by
        rw [Polynomial.mem_roots hpmap_ne, Polynomial.IsRoot.def, Polynomial.eval_map]
        exact hroot
      rw [hcard, Multiset.mem_map] at hmem
      rcases hmem with ⟨r', _, hr'⟩
      exact ⟨r', hr'⟩
    · intro q
      exact ⟨algebraMap ℚ p.SplittingField q, by simp⟩
    · rintro a b _ _ ⟨a', ha'⟩ ⟨b', hb'⟩
      exact ⟨a' + b', by simp [map_add, ha', hb']⟩
    · rintro a b _ _ ⟨a', ha'⟩ ⟨b', hb'⟩
      exact ⟨a' * b', by simp [map_mul, ha', hb']⟩
  have hspec : ∀ x, f (Classical.choose (hconj_mem x)) = starRingEnd ℂ (f x) :=
    fun x => Classical.choose_spec (hconj_mem x)
  let τ : p.Gal :=
    AlgEquiv.ofBijective
      { toFun := fun x => Classical.choose (hconj_mem x)
        map_one' := hf_inj (by rw [hspec 1]; simp)
        map_mul' := fun x y => hf_inj (by rw [hspec (x * y), map_mul, map_mul, map_mul, hspec x, hspec y])
        map_zero' := hf_inj (by rw [hspec 0]; simp)
        map_add' := fun x y => hf_inj (by rw [hspec (x + y), map_add, map_add, map_add, hspec x, hspec y])
        commutes' := fun q => hf_inj (by rw [hspec]; simp) }
      (by
        constructor
        · intro x y hxy
          have h1 := congrArg f hxy
          change f (Classical.choose (hconj_mem x)) = f (Classical.choose (hconj_mem y)) at h1
          rw [hspec x, hspec y] at h1
          exact hf_inj ((starRingEnd ℂ).injective h1)
        · intro y
          refine ⟨Classical.choose (hconj_mem y), hf_inj ?_⟩
          change f (Classical.choose (hconj_mem (Classical.choose (hconj_mem y)))) = f y
          rw [hspec, hspec]
          exact Complex.conj_conj (f y))
  have hτ_f : ∀ x, f (τ x) = starRingEnd ℂ (f x) := hspec
  refine ⟨τ, ?_, ?_⟩
  · ext x
    apply hf_inj
    change f (τ (τ x)) = f x
    rw [hτ_f, hτ_f, Complex.conj_conj]
  · intro h1
    let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
    let cbrt2 : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
    let r : ℂ := ω * Complex.ofReal cbrt2
    have hω3 : ω ^ 3 = 1 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      apply Complex.ext
      · simp [ω, pow_three]; linarith
      · simp [ω, pow_three]; linear_combination (-Real.sqrt 3 / 8) * hsq
    have hr_root : (p.map (algebraMap ℚ ℂ)).eval r = 0 := by
      change (pc p).eval r = 0
      rw [eval_pc_p]
      have h2 : (Complex.ofReal cbrt2) ^ 3 = 2 := by
        rw [← Complex.ofReal_pow]
        have hr : cbrt2 ^ 3 = 2 := by
          simp only [cbrt2]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [hr]
        norm_num
      rw [mul_pow, hω3, one_mul, h2, sub_self]
    have hcard := Polynomial.Splits.roots_map hsplits_sf f.toRingHom
    have hcomp : f.toRingHom.comp (algebraMap ℚ p.SplittingField) = algebraMap ℚ ℂ :=
      f.comp_algebraMap
    rw [Polynomial.map_map, hcomp] at hcard
    have hmem : r ∈ (p.map (algebraMap ℚ ℂ)).roots := by
      rw [Polynomial.mem_roots hpmap_ne]
      exact hr_root
    rw [hcard, Multiset.mem_map] at hmem
    rcases hmem with ⟨x, _, hx⟩
    have hfix : f (τ x) = f x := by rw [h1]; rfl
    have hx' : f x = r := hx
    rw [hτ_f, hx'] at hfix
    have him := congrArg Complex.im hfix
    have hr_im : r.im ≠ 0 := by
      have hpos : (0 : ℝ) < cbrt2 := Real.rpow_pos_of_pos (by norm_num) _
      have hsq : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      simp [r, ω]
      positivity
    simp at him
    exact hr_im (by linarith)

end OMA.S_mo_495297_c2_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495297_c2.main) := by
  intro h
  open OMA.S_mo_495297_c2 OMA.S_mo_495297_c2_proof in
  obtain ⟨e⟩ := h p irreducible_p (by rw [natDegree_p]; decide) 0 zero_not_mem_critVal
  obtain ⟨τ, hτ2, hτne⟩ := gal_has_order_two
  let g := e.symm τ
  have hg3 : g ^ 3 = 1 := monodromy_pow_three g
  have hg2 : g ^ 2 = 1 := by
    rw [← map_pow, hτ2, map_one]
  have hg1 : g = 1 := by
    have : g ^ 3 = g ^ 2 * g := pow_succ g 2
    rw [hg3, hg2, one_mul] at this
    exact this.symm
  have : τ = 1 := by
    calc τ = e g := (e.apply_symm_apply τ).symm
      _ = e 1 := by rw [hg1]
      _ = 1 := map_one e
  exact hτne this
