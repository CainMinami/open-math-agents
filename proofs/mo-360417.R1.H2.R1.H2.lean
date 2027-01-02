import OMAReductions.R_mo_360417_R1_H2_R1

-- Step mo-360417.R1.H2.R1.H2: hypothesis H2 of reduction mo-360417.R1.H2.R1
-- Credit: @PythonProgrammer77

open Polynomial

namespace MO360417H2

private lemma isCoprime_multiset_prod_right {R : Type*} [CommRing R] {a : R} {t : Multiset R}
    (ht : ∀ r ∈ t, IsCoprime a r) : IsCoprime a t.prod := by
  induction t using Multiset.induction_on with
  | empty => simp [isCoprime_one_right]
  | cons b s ih =>
    rw [Multiset.prod_cons]
    exact (ht b (Multiset.mem_cons_self b s)).mul_right
      (ih fun r hr => ht r (Multiset.mem_cons_of_mem hr))

private lemma separable_multiset_prod {F : Type*} [Field F] [PerfectField F]
    {s : Multiset F[X]} (hs_irr : ∀ r ∈ s, r.Monic ∧ Irreducible r) (hs_nodup : s.Nodup) :
    s.prod.Separable := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.separable_one]
  | cons a t ih =>
    rw [Multiset.nodup_cons] at hs_nodup
    obtain ⟨hat, ht_nodup⟩ := hs_nodup
    have ha_monic : a.Monic := (hs_irr a (Multiset.mem_cons_self a t)).1
    have ha_irr : Irreducible a := (hs_irr a (Multiset.mem_cons_self a t)).2
    have ht_irr : ∀ r ∈ t, r.Monic ∧ Irreducible r :=
      fun r hr => hs_irr r (Multiset.mem_cons_of_mem hr)
    have ht_sep : t.prod.Separable := ih ht_irr ht_nodup
    rw [Multiset.prod_cons]
    refine Polynomial.Separable.mul (PerfectField.separable_of_irreducible ha_irr) ht_sep ?_
    refine isCoprime_multiset_prod_right fun r hr => ?_
    have hr_monic : r.Monic := (ht_irr r hr).1
    have hr_irr : Irreducible r := (ht_irr r hr).2
    refine ha_irr.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    have hassoc : Associated a r := ha_irr.associated_of_dvd hr_irr hdvd
    have heq : a = r := Polynomial.eq_of_monic_of_associated ha_monic hr_monic hassoc
    exact hat (heq ▸ hr)

private lemma monic_multiset_prod {F : Type*} [CommSemiring F]
    {s : Multiset F[X]} (hs_monic : ∀ r ∈ s, r.Monic) :
    s.prod.Monic := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.monic_one]
  | cons a t ih =>
    rw [Multiset.prod_cons]
    exact (hs_monic a (Multiset.mem_cons_self a t)).mul
      (ih fun r hr => hs_monic r (Multiset.mem_cons_of_mem hr))

private lemma odd_prod_multiset {t : Multiset ℕ} (ht : ∀ d ∈ t, d % 2 = 1) :
    t.prod % 2 = 1 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have ha : a % 2 = 1 := ht a (Multiset.mem_cons_self a s)
    have hs : s.prod % 2 = 1 := ih (fun d hd => ht d (Multiset.mem_cons_of_mem hd))
    rw [Nat.mul_mod, ha, hs]

private lemma pow_q_pow_deg_eq_self {q : ℕ} [Fact q.Prime] {K : Type*} [Field K]
    [Algebra (ZMod q) K] {r : (ZMod q)[X]} (hr_monic : r.Monic) (hr_irr : Irreducible r)
    {x : K} (hx : aeval x r = 0) :
    x ^ (q ^ r.natDegree) = x := by
  have hmin : minpoly (ZMod q) x = r :=
    (minpoly.eq_of_irreducible_of_monic hr_irr hx hr_monic).symm
  have hint : IsIntegral (ZMod q) x := ⟨r, hr_monic, hx⟩
  let E := IntermediateField.adjoin (ZMod q) ({x} : Set K)
  have hfin : Module.finrank (ZMod q) E = r.natDegree := by
    dsimp only [E]
    rw [IntermediateField.adjoin.finrank hint, hmin]
  have hfd : FiniteDimensional (ZMod q) E := IntermediateField.adjoin.finiteDimensional hint
  have : Finite E := Module.finite_of_finite (ZMod q)
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = q ^ r.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod q) (V := E), ZMod.card q, hfin]
  let xE : E := ⟨x, IntermediateField.mem_adjoin_simple_self (ZMod q) x⟩
  have hpow : xE ^ Fintype.card E = xE := FiniteField.pow_card xE
  rw [hcard] at hpow
  exact congrArg Subtype.val hpow

private lemma pow_q_pow_mul_eq_self {K : Type*} [Field K] {q d M : ℕ} {x : K}
    (hx : x ^ (q ^ d) = x) (hd : d ∣ M) :
    x ^ (q ^ M) = x := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

private lemma exists_mem_zmod_of_pow_q_eq {q : ℕ} [Fact q.Prime] {K : Type*} [Field K]
    [Algebra (ZMod q) K] {x : K} (hx : x ^ q = x) :
    ∃ c : ZMod q, algebraMap (ZMod q) K c = x := by
  classical
  let P : K[X] := X ^ q - X
  have hq1 : 1 < q := (Fact.out : q.Prime).one_lt
  have hPne : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq1
  have hPdeg : P.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq K hq1
  let img : Finset K := Finset.univ.image (algebraMap (ZMod q) K)
  have himg_card : img.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod q) K).injective,
      Finset.card_univ, ZMod.card q]
  have himg_sub : img.val ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro y
    by_cases hy : y ∈ img.val
    · have hcnt1 : img.val.count y = 1 :=
        Multiset.count_eq_one_of_mem img.nodup hy
      rw [hcnt1]
      have hy' : y ∈ img := hy
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy'
      have hroot : P.IsRoot (algebraMap (ZMod q) K c) := by
        simp only [P, IsRoot, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
      exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((mem_roots hPne).mpr hroot))
    · simp [Multiset.count_eq_zero.mpr hy]
  have hcard_le : P.roots.card ≤ img.val.card := by
    calc P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      _ = q := hPdeg
      _ = img.val.card := himg_card.symm
  have heq : img.val = P.roots := Multiset.eq_of_le_of_card_le himg_sub hcard_le
  have hxmem : x ∈ P.roots := by
    rw [mem_roots hPne]
    simp [P, IsRoot, hx]
  rw [← heq] at hxmem
  have hximg : x ∈ img := hxmem
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hximg
  exact ⟨c, hc⟩

private lemma pow_q_ne_self_of_deg_two {q : ℕ} [Fact q.Prime] {K : Type*} [Field K]
    [Algebra (ZMod q) K] {r : (ZMod q)[X]} (hr_irr : Irreducible r) (hr_deg : r.natDegree = 2)
    {x : K} (hx : aeval x r = 0) :
    x ^ q ≠ x := by
  intro hxq
  obtain ⟨c, rfl⟩ := exists_mem_zmod_of_pow_q_eq hxq
  have heval : r.eval c = 0 := by
    apply (algebraMap (ZMod q) K).injective
    rw [map_zero]
    have h1 : aeval (algebraMap (ZMod q) K c) r = algebraMap (ZMod q) K (aeval c r) :=
      Polynomial.aeval_algebraMap_apply K c r
    have h2 : aeval c r = r.eval c := by
      rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    rw [← h2, ← h1]
    exact hx
  have hdvd : X - C c ∣ r := Polynomial.dvd_iff_isRoot.mpr heval
  have hdeg1 : (X - C c).natDegree = 1 := Polynomial.natDegree_X_sub_C c
  rcases hr_irr.dvd_iff.mp hdvd with hunit | hassoc
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  · obtain ⟨u, hu⟩ := hassoc
    have hu0 : (u : (ZMod q)[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hdeg_eq : (X - C c).natDegree = r.natDegree := by
      rw [← hu, Polynomial.natDegree_mul hr_irr.ne_zero u.ne_zero, hu0, add_zero]
    omega

private lemma pow_q_pow_odd_ne_self {q : ℕ} [Fact q.Prime] {K : Type*} [Field K]
    [Algebra (ZMod q) K] {r : (ZMod q)[X]} (hr_monic : r.Monic) (hr_irr : Irreducible r)
    (hr_deg : r.natDegree = 2) {x : K} (hx : aeval x r = 0) {M : ℕ} (hM : M % 2 = 1) :
    x ^ (q ^ M) ≠ x := by
  have hx2 : x ^ (q ^ 2) = x := by
    rw [← hr_deg]
    exact pow_q_pow_deg_eq_self hr_monic hr_irr hx
  have hM' : M = 2 * (M / 2) + 1 := by omega
  have hx2k : x ^ (q ^ (2 * (M / 2))) = x :=
    pow_q_pow_mul_eq_self hx2 (dvd_mul_right 2 (M / 2))
  rw [hM', pow_succ, pow_mul, hx2k]
  exact pow_q_ne_self_of_deg_two hr_irr hr_deg hx

private lemma dedekind_swap_of_red {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod q) K] {α : Type*} [Fintype α] [DecidableEq α]
    {s : Multiset (ZMod q)[X]} (hs_irr : ∀ r ∈ s, r.Monic ∧ Irreducible r)
    (hs_nodup : s.Nodup) (hs_two : s.countP (fun r => r.natDegree = 2) = 1)
    (hs_deg : ∀ r ∈ s, r.natDegree = 2 ∨ r.natDegree % 2 = 1)
    (red : α → K) (τ : Equiv.Perm α)
    (hprod : (Finset.univ : Finset α).prod (fun a => X - C (red a)) =
      s.prod.map (algebraMap (ZMod q) K))
    (hτ : ∀ a : α, red (τ a) = (red a) ^ q) :
    ∃ M : ℕ, (τ ^ M).IsSwap := by
  let ι : ZMod q →+* K := algebraMap (ZMod q) K
  have hfq_monic : s.prod.Monic := monic_multiset_prod fun r hr => (hs_irr r hr).1
  have hfq_sep : s.prod.Separable := separable_multiset_prod hs_irr hs_nodup
  have hfqK_sep : (s.prod.map ι).Separable := hfq_sep.map
  have hred_inj : Function.Injective red := by
    intro a₁ a₂ hEq
    by_contra hne
    have hdvd : (X - C (red a₁)) * (X - C (red a₁)) ∣ s.prod.map ι := by
      rw [← hprod]
      have h1 : (Finset.univ : Finset α).prod (fun a => X - C (red a)) =
          (X - C (red a₁)) * ((X - C (red a₂)) *
            ((Finset.univ.erase a₁).erase a₂).prod (fun a => X - C (red a))) := by
        rw [← Finset.mul_prod_erase (Finset.univ : Finset α) (fun a => X - C (red a))
          (Finset.mem_univ a₁)]
        congr 1
        rw [← Finset.mul_prod_erase (Finset.univ.erase a₁) (fun a => X - C (red a))
          (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ a₂⟩)]
      rw [h1, ← hEq, ← mul_assoc]
      exact dvd_mul_right _ _
    have hunit := hfqK_sep.squarefree (X - C (red a₁)) hdvd
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_X_sub_C] at h0
    omega
  have hτ_pow : ∀ (m : ℕ) (a : α), red ((τ ^ m) a) = (red a) ^ (q ^ m) := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ m ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, hτ, ih, ← pow_mul, ← pow_succ]
  have hcard_pos : 0 < (s.filter (fun r => r.natDegree = 2)).card := by
    rw [Multiset.countP_eq_card_filter] at hs_two
    omega
  obtain ⟨r₀, hr₀_flt⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
  have hr₀_mem : r₀ ∈ s := (Multiset.mem_filter.mp hr₀_flt).1
  have hr₀_deg : r₀.natDegree = 2 := (Multiset.mem_filter.mp hr₀_flt).2
  have hr₀_monic : r₀.Monic := (hs_irr r₀ hr₀_mem).1
  have hr₀_irr : Irreducible r₀ := (hs_irr r₀ hr₀_mem).2
  let s' : Multiset (ZMod q)[X] := s.erase r₀
  have hs_eq : s = r₀ ::ₘ s' := (Multiset.cons_erase hr₀_mem).symm
  have hs'_ne2 : ∀ r ∈ s', r.natDegree ≠ 2 := by
    intro r hr hdeg2
    have hflt_sub : ({r₀, r} : Multiset (ZMod q)[X]) ≤ s.filter (fun x => x.natDegree = 2) := by
      rw [hs_eq, Multiset.filter_cons_of_pos (p := fun x => x.natDegree = 2) s' hr₀_deg]
      refine Multiset.cons_le_cons r₀ ?_
      rw [Multiset.singleton_le]
      exact Multiset.mem_filter.mpr ⟨hr, hdeg2⟩
    have hle : 2 ≤ (s.filter (fun x => x.natDegree = 2)).card := by
      calc 2 = ({r₀, r} : Multiset (ZMod q)[X]).card := by simp
        _ ≤ (s.filter (fun x => x.natDegree = 2)).card := Multiset.card_le_card hflt_sub
    rw [Multiset.countP_eq_card_filter] at hs_two
    omega
  have hs'_odd : ∀ r ∈ s', r.natDegree % 2 = 1 := by
    intro r hr
    have hmem : r ∈ s := hs_eq ▸ Multiset.mem_cons_of_mem hr
    rcases hs_deg r hmem with h2 | hodd
    · exact absurd h2 (hs'_ne2 r hr)
    · exact hodd
  let M : ℕ := (s'.map Polynomial.natDegree).prod
  have hM_odd : M % 2 = 1 := by
    apply odd_prod_multiset
    intro d hd
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hd
    exact hs'_odd r hr
  have hfq_split : s.prod.map ι = r₀.map ι * (s'.map (Polynomial.map ι)).prod := by
    have h1 : s.prod = r₀ * s'.prod := by
      rw [hs_eq, Multiset.prod_cons]
    rw [h1, Polynomial.map_mul, Polynomial.map_multiset_prod]
  let A : Finset α := Finset.univ.filter (fun a => aeval (red a) r₀ = 0)
  have hsupp_eq : (τ ^ M).support = A := by
    ext a
    simp only [Equiv.Perm.mem_support, A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_contra hnot
      have hroot_fq : eval (red a) (s.prod.map ι) = 0 := by
        rw [← hprod, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
      rw [hfq_split, Polynomial.eval_mul] at hroot_fq
      have hr0_ne : eval (red a) (r₀.map ι) ≠ 0 := by
        rwa [Polynomial.eval_map, ← Polynomial.aeval_def]
      have hs'_zero : eval (red a) (s'.map (Polynomial.map ι)).prod = 0 :=
        (mul_eq_zero.mp hroot_fq).resolve_left hr0_ne
      rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hs'_zero
      obtain ⟨P_r, hPr_mem, hPr_zero⟩ := Multiset.mem_map.mp hs'_zero
      obtain ⟨r, hr_mem, rfl⟩ := Multiset.mem_map.mp hPr_mem
      have hr_aeval : aeval (red a) r = 0 := by
        rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
      have hr_monic : r.Monic := (hs_irr r (hs_eq ▸ Multiset.mem_cons_of_mem hr_mem)).1
      have hr_irr : Irreducible r := (hs_irr r (hs_eq ▸ Multiset.mem_cons_of_mem hr_mem)).2
      have hpow_d : (red a) ^ (q ^ r.natDegree) = red a :=
        pow_q_pow_deg_eq_self hr_monic hr_irr hr_aeval
      have hdvd_M : r.natDegree ∣ M :=
        Multiset.dvd_prod (Multiset.mem_map_of_mem Polynomial.natDegree hr_mem)
      have hpow_M : (red a) ^ (q ^ M) = red a :=
        pow_q_pow_mul_eq_self hpow_d hdvd_M
      exact hne (hred_inj (by rw [hτ_pow, hpow_M]))
    · intro hr0_zero hfix
      have hpow_M : (red a) ^ (q ^ M) = red a := by
        rw [← hτ_pow, hfix]
      exact pow_q_pow_odd_ne_self hr₀_monic hr₀_irr hr₀_deg hr0_zero hM_odd hpow_M
  have hr₀K_monic : (r₀.map ι).Monic := hr₀_monic.map ι
  have hr₀K_ne : r₀.map ι ≠ 0 := hr₀K_monic.ne_zero
  have hr₀K_dvd : r₀.map ι ∣ s.prod.map ι := ⟨_, hfq_split⟩
  have hfqK_splits : (s.prod.map ι).Splits := by
    rw [← hprod]
    exact Polynomial.Splits.prod (fun a _ => Polynomial.Splits.X_sub_C (red a))
  have hr₀K_splits : (r₀.map ι).Splits :=
    hfqK_splits.of_dvd (hfq_monic.map ι).ne_zero hr₀K_dvd
  have hr₀K_sep : (r₀.map ι).Separable := hfqK_sep.of_dvd hr₀K_dvd
  have hr₀K_roots_nodup : (r₀.map ι).roots.Nodup := Polynomial.nodup_roots hr₀K_sep
  have hr₀K_roots_card : (r₀.map ι).roots.card = 2 := by
    rw [← Splits.natDegree_eq_card_roots hr₀K_splits, hr₀_monic.natDegree_map, hr₀_deg]
  have hA_card : A.card = 2 := by
    have hbij : A.image red = (r₀.map ι).roots.toFinset := by
      ext y
      simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and,
        Multiset.mem_toFinset, Polynomial.mem_roots hr₀K_ne, Polynomial.IsRoot]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rwa [Polynomial.eval_map, ← Polynomial.aeval_def]
      · intro hy
        have hy_fq : eval y (s.prod.map ι) = 0 := by
          rw [hfq_split, Polynomial.eval_mul, hy, zero_mul]
        rw [← hprod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hy_fq
        obtain ⟨a, -, ha⟩ := hy_fq
        have hy_eq : y = red a := sub_eq_zero.mp (by simpa using ha)
        refine ⟨a, ?_, hy_eq.symm⟩
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← hy_eq]
        exact hy
    rw [← Finset.card_image_of_injective A hred_inj, hbij,
      Multiset.toFinset_card_of_nodup hr₀K_roots_nodup, hr₀K_roots_card]
  refine ⟨M, ?_⟩
  rw [← Equiv.Perm.card_support_eq_two, hsupp_eq, hA_card]

end MO360417H2

theorem OMA.solution : OMA.R_mo_360417_R1_H2_R1.H2 := by
  intro p hpodd hprime hp5 f hf hdeg hgood
  classical
  obtain ⟨q, hq_prime, s, hs_irr, hs_nodup, hs_prod, hs_two, hs_deg⟩ := hgood
  have : Fact q.Prime := ⟨hq_prime⟩
  have hf_monic : f.Monic := hf.1
  have hf_irr : Irreducible f := hf.2.1
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hfQ_monic : fQ.Monic := hf_monic.map _
  have hfQ_irr : Irreducible fQ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_monic.isPrimitive).mp hf_irr
  have hfQ_deg : fQ.natDegree = p := by
    dsimp only [fQ]
    rw [hf_monic.natDegree_map, hdeg]
  have hfQ_sep : fQ.Separable := hfQ_irr.separable
  let L := fQ.SplittingField
  have : Polynomial.IsSplittingField ℚ L fQ := Polynomial.IsSplittingField.splittingField fQ
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field hfQ_sep
  have hL_splits : (fQ.map (algebraMap ℚ L)).Splits := SplittingField.splits fQ
  have : Fact (fQ.map (algebraMap ℚ L)).Splits := ⟨hL_splits⟩
  have hL_sep : (fQ.map (algebraMap ℚ L)).Separable := hfQ_sep.map
  have hroot_card : Fintype.card (fQ.rootSet L) = p := by
    simp_rw [Polynomial.rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hL_sep),
      ← Splits.natDegree_eq_card_roots hL_splits,
      Polynomial.natDegree_map, hfQ_deg]
  let B := integralClosure ℤ L
  have : IsIntegralClosure B ℤ L := integralClosure.isIntegralClosure ℤ L
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L B
  let _ : MulSemiringAction fQ.Gal B := IsIntegralClosure.MulSemiringAction ℤ ℚ L B
  have : Algebra.IsInvariant ℤ B fQ.Gal := Algebra.isInvariant_of_isGalois ℤ ℚ L B
  have : SMulCommClass fQ.Gal ℤ B := by
    constructor
    intro g z b
    change galRestrict ℤ ℚ L B g (z • b) = z • galRestrict ℤ ℚ L B g b
    exact map_zsmul (galRestrict ℤ ℚ L B g) z b
  have : Algebra.IsIntegral ℤ B := Algebra.IsInvariant.isIntegral ℤ B fQ.Gal
  let P : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hP_max : P.IsMaximal := by
    have hq_int_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    exact PrincipalIdealRing.isMaximal_of_irreducible hq_int_prime.irreducible
  have : P.IsMaximal := hP_max
  have hP_le : (⊥ : Ideal B).comap (algebraMap ℤ B) ≤ P := by
    intro z hz
    simp only [Ideal.mem_comap, Ideal.mem_bot] at hz
    have hz0 : z = 0 := (FaithfulSMul.algebraMap_injective ℤ B) (by simpa using hz)
    simp [hz0]
  obtain ⟨Q, hQ_max, hQ_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hP_le
  have : Q.IsMaximal := hQ_max
  have : Q.LiesOver P := ⟨hQ_over.symm⟩
  let _ : Field (ℤ ⧸ P) := Ideal.Quotient.field P
  let _ : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let e_k : (ℤ ⧸ P) ≃+* ZMod q := Int.quotientSpanNatEquivZMod q
  let _ : Fintype (ℤ ⧸ P) := Fintype.ofEquiv (ZMod q) e_k.symm.toEquiv
  have hcard_k : Fintype.card (ℤ ⧸ P) = q := by
    rw [Fintype.card_congr e_k.toEquiv, ZMod.card q]
  have : Algebra.IsAlgebraic (ℤ ⧸ P) (B ⧸ Q) := by
    have : Algebra.IsIntegral (ℤ ⧸ P) (B ⧸ Q) := by
      constructor
      intro x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨g, hg_monic, hgb⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) b
      refine ⟨g.map (Ideal.Quotient.mk P), hg_monic.map _, ?_⟩
      have hcomm : (algebraMap (ℤ ⧸ P) (B ⧸ Q)).comp (Ideal.Quotient.mk P) =
          (Ideal.Quotient.mk Q).comp (algebraMap ℤ B) := by
        ext z
        simp [← Ideal.Quotient.algebraMap_eq]
      rw [Polynomial.eval₂_map, hcomm, ← Polynomial.eval₂_map, Polynomial.eval₂_hom,
        Polynomial.eval_map, hgb, map_zero]
    exact Algebra.IsIntegral.isAlgebraic (R := ℤ ⧸ P)
  let frob : (B ⧸ Q) ≃ₐ[ℤ ⧸ P] (B ⧸ Q) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ P) (B ⧸ Q)
  obtain ⟨φ_stab, hφ_stab⟩ := Ideal.Quotient.stabilizerHom_surjective fQ.Gal P Q frob
  let φ : fQ.Gal := φ_stab.val
  have hφ_red : ∀ b : B, Ideal.Quotient.mk Q (φ • b) = (Ideal.Quotient.mk Q b) ^ q := by
    intro b
    have h1 := AlgEquiv.ext_iff.mp hφ_stab (Ideal.Quotient.mk Q b)
    rw [Ideal.Quotient.stabilizerHom_apply] at h1
    change Ideal.Quotient.mk Q (φ • b) = frob (Ideal.Quotient.mk Q b) at h1
    rw [h1, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard_k]
  let ι : ZMod q →+* (B ⧸ Q) := (algebraMap (ℤ ⧸ P) (B ⧸ Q)).comp e_k.symm.toRingHom
  have hι_comp : ι.comp (Int.castRingHom (ZMod q)) =
      (Ideal.Quotient.mk Q).comp (algebraMap ℤ B) := by
    ext z
    simp only [RingHom.comp_apply, ι]
    have h1 : e_k.symm ((Int.castRingHom (ZMod q)) z) = Ideal.Quotient.mk P z := by
      have hc := Int.quotientSpanNatEquivZMod_comp_castRingHom q
      exact RingHom.ext_iff.mp hc z
    change (algebraMap (ℤ ⧸ P) (B ⧸ Q)) (e_k.symm ((Int.castRingHom (ZMod q)) z)) = _
    rw [h1]
    simp [← Ideal.Quotient.algebraMap_eq]
  have hα_int : ∀ α : fQ.rootSet L, IsIntegral ℤ (α : L) := by
    intro α
    refine ⟨f, hf_monic, ?_⟩
    have hmem := (Polynomial.mem_rootSet.mp α.2).2
    rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hmem
    have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L :=
      Subsingleton.elim _ _
    rwa [hcomp] at hmem
  let β : fQ.rootSet L → B := fun α => ⟨α.1, hα_int α⟩
  have hβ_val : ∀ α : fQ.rootSet L, algebraMap B L (β α) = α.1 := fun _ => rfl
  let red : fQ.rootSet L → (B ⧸ Q) := fun α => Ideal.Quotient.mk Q (β α)
  have hprod_L : (Finset.univ : Finset (fQ.rootSet L)).prod (fun α => X - C (α : L)) =
      fQ.map (algebraMap ℚ L) := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (hfQ_monic.map (algebraMap ℚ L))
      (by rw [← Splits.natDegree_eq_card_roots hL_splits])
    rw [← h1]
    have hnodup : (fQ.map (algebraMap ℚ L)).roots.Nodup := Polynomial.nodup_roots hL_sep
    have hfinset : (fQ.map (algebraMap ℚ L)).roots.toFinset.val = (fQ.map (algebraMap ℚ L)).roots :=
      (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnodup)
    rw [← hfinset]
    change (Finset.univ : Finset (fQ.rootSet L)).prod (fun α => X - C (α : L)) =
      (fQ.map (algebraMap ℚ L)).roots.toFinset.prod (fun a => X - C a)
    refine Finset.prod_bij (fun α _ => (α : L)) ?_ ?_ ?_ ?_
    · intro α _
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Polynomial.map_monic_ne_zero hfQ_monic)).mpr
        (by
          have h2 := (Polynomial.mem_rootSet.mp α.2).2
          rwa [Polynomial.aeval_def, ← Polynomial.eval_map] at h2))
    · intro α₁ _ α₂ _ h
      exact Subtype.ext h
    · intro y hy
      have hy' : y ∈ fQ.rootSet L := by
        rw [Polynomial.rootSet_def, Finset.mem_coe]
        simpa [Polynomial.aroots] using hy
      exact ⟨⟨y, hy'⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hprod_B : (Finset.univ : Finset (fQ.rootSet L)).prod (fun α => X - C (β α)) =
      f.map (algebraMap ℤ B) := by
    apply Polynomial.map_injective (algebraMap B L) (FaithfulSMul.algebraMap_injective B L)
    rw [Polynomial.map_prod, Polynomial.map_map]
    have hleft : (Finset.univ : Finset (fQ.rootSet L)).prod
        (fun α => (X - C (β α)).map (algebraMap B L)) =
        (Finset.univ : Finset (fQ.rootSet L)).prod (fun α => X - C (α : L)) := by
      refine Finset.prod_congr rfl fun α _ => ?_
      simp [hβ_val]
    rw [hleft, hprod_L]
    dsimp only [fQ]
    rw [Polynomial.map_map]
    exact congrArg (fun h => f.map h) (Subsingleton.elim _ _)
  have hprod_K : (Finset.univ : Finset (fQ.rootSet L)).prod (fun α => X - C (red α)) =
      s.prod.map ι := by
    have h := congrArg (Polynomial.map (Ideal.Quotient.mk Q)) hprod_B
    rw [Polynomial.map_prod, Polynomial.map_map] at h
    have hleft : (Finset.univ : Finset (fQ.rootSet L)).prod
        (fun α => (X - C (β α)).map (Ideal.Quotient.mk Q)) =
        (Finset.univ : Finset (fQ.rootSet L)).prod (fun α => X - C (red α)) := by
      refine Finset.prod_congr rfl fun α _ => ?_
      simp [red]
    rw [hleft] at h
    rw [h, hs_prod, Polynomial.map_map, hι_comp]
  let φ' : fQ.Gal := Polynomial.Gal.restrict fQ L (φ : Gal(L/ℚ))
  let τ : Equiv.Perm (fQ.rootSet L) := Polynomial.Gal.galActionHom fQ L φ'
  have hτ_val : ∀ α : fQ.rootSet L, ((τ α : fQ.rootSet L) : L) = (φ : L ≃ₐ[ℚ] L) α.1 :=
    fun α => @Polynomial.Gal.galActionHom_restrict ℚ _ fQ L _ _ ⟨hL_splits⟩ (φ : Gal(L/ℚ)) α
  have hτ_red : ∀ α : fQ.rootSet L, red (τ α) = (red α) ^ q := by
    intro α
    have hval : algebraMap B L (β (τ α)) = algebraMap B L (φ • β α) := by
      rw [hβ_val, hτ_val]
      exact (algebraMap_galRestrict_apply ℤ (φ : Gal(L/ℚ)) (β α)).symm
    have hβeq : β (τ α) = φ • β α := (FaithfulSMul.algebraMap_injective B L) hval
    dsimp only [red]
    rw [hβeq, hφ_red]
  obtain ⟨M, hswap⟩ : ∃ M : ℕ, (τ ^ M).IsSwap := by
    let _ : Algebra (ZMod q) (B ⧸ Q) := ι.toAlgebra
    exact MO360417H2.dedekind_swap_of_red hs_irr hs_nodup hs_two hs_deg red τ hprod_K hτ_red
  have hrange_top : (Polynomial.Gal.galActionHom fQ L).range = ⊤ := by
    apply Equiv.Perm.subgroup_eq_top_of_swap_mem (τ := τ ^ M)
    · rw [hroot_card]
      exact hprime
    · rw [hroot_card, Fintype.card_eq_nat_card]
      have hcard_range : Nat.card (Polynomial.Gal.galActionHom fQ L).range = Nat.card fQ.Gal :=
        Nat.card_congr
          (MonoidHom.ofInjective (Polynomial.Gal.galActionHom_injective fQ L)).toEquiv.symm
      rw [hcard_range]
      simpa only [hfQ_deg] using Polynomial.Gal.prime_degree_dvd_card hfQ_irr
        (by rw [hfQ_deg]; exact hprime)
    · exact ⟨φ' ^ M, map_pow (Polynomial.Gal.galActionHom fQ L) φ' M⟩
    · exact hswap
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom fQ L) := by
    refine ⟨Polynomial.Gal.galActionHom_injective fQ L, fun x => ?_⟩
    have hx : x ∈ (Polynomial.Gal.galActionHom fQ L).range := by
      rw [hrange_top]
      exact Subgroup.mem_top x
    exact hx
  let e_gal : fQ.Gal ≃* Equiv.Perm (fQ.rootSet L) :=
    MulEquiv.ofBijective (Polynomial.Gal.galActionHom fQ L) hbij
  let e_roots : fQ.rootSet L ≃ Fin p := Fintype.equivFinOfCardEq hroot_card
  let e_perm : Equiv.Perm (fQ.rootSet L) ≃* Equiv.Perm (Fin p) :=
    { toEquiv := Equiv.permCongr e_roots
      map_mul' := fun σ₁ σ₂ => by
        ext x
        simp [Equiv.permCongr_apply] }
  exact ⟨e_gal.trans e_perm⟩
