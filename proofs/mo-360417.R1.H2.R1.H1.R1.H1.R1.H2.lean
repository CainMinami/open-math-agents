import OMAReductions.R_mo_360417_R1_H2_R1_H1_R1_H1_R1

-- Credit: @PaulClark4AWC

open Polynomial

/-! Dedekind's criterion in the Frobenius direction: if the arithmetic Frobenius at a prime `Q`
over `q` (with `f mod q` separable) is a transposition of the roots, then `f mod q` factors into
distinct monic irreducibles, exactly one of degree two and the rest linear. -/

/-- In a field of characteristic `q`, the fixed points of `y ↦ y ^ q` come from `ZMod q`. -/
private lemma fixed_mem_range {k : Type*} [Field k] (q : ℕ) [Fact q.Prime] [CharP k q] {y : k}
    (hy : y ^ q = y) : ∃ c : ZMod q, ZMod.castHom dvd_rfl k c = y := by
  have h := (Subfield.mem_bot_iff_pow_eq_self k q).mpr hy
  rw [← ZMod.fieldRange_castHom_eq_bot q] at h
  exact h

/-- The finite-field step: the roots of `g` in `k` are permuted by `y ↦ y ^ q`, which fixes all
but two of them and swaps those two. Then `g` is one quadratic irreducible times distinct
linear factors. -/
private lemma finish {k : Type*} [Field k] (q : ℕ) [Fact q.Prime] [CharP k q]
    (T : Finset k) (α β : k) (hα : α ∈ T) (hβ : β ∈ T) (hαβ : α ≠ β)
    (hαq : α ^ q = β) (hβq : β ^ q = α)
    (hfix : ∀ y ∈ T, y ≠ α → y ≠ β → y ^ q = y)
    (g : (ZMod q)[X]) (hg : g.map (ZMod.castHom dvd_rfl k) = ∏ y ∈ T, (X - C y)) :
    ∃ s : Multiset (ZMod q)[X], (∀ r ∈ s, r.Monic ∧ Irreducible r) ∧ s.Nodup ∧ s.prod = g ∧
      s.countP (fun r => r.natDegree = 2) = 1 ∧
      ∀ r ∈ s, r.natDegree = 2 ∨ r.natDegree % 2 = 1 := by
  classical
  set ι := ZMod.castHom (dvd_refl q) k with hι
  have hsum : (α + β) ^ q = α + β := by rw [add_pow_char, hαq, hβq, add_comm]
  have hprod : (α * β) ^ q = α * β := by rw [mul_pow, hαq, hβq, mul_comm]
  obtain ⟨s0, hs0⟩ : ∃ c, ι c = α + β := fixed_mem_range q hsum
  obtain ⟨t0, ht0⟩ : ∃ c, ι c = α * β := fixed_mem_range q hprod
  set G : (ZMod q)[X] := X ^ 2 - C s0 * X + C t0 with hG
  have hGmap : G.map ι = (X - C α) * (X - C β) := by
    simp only [hG, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, hs0, ht0, C_add, C_mul]
    ring
  have hGdeg : G.natDegree = 2 := by
    rw [hG]; compute_degree!
  have hGmonic : G.Monic := by rw [hG]; monicity!
  have hGirr : Irreducible G := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hGdeg]; decide)
    intro c hc
    have h1 : (G.map ι).IsRoot (ι c) := hc.map
    rw [hGmap] at h1
    simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at h1
    have hcq : (ι c) ^ q = ι c := by rw [← map_pow, ZMod.pow_card]
    rcases h1 with h | h
    · rw [h, hαq] at hcq; exact hαβ hcq.symm
    · rw [h, hβq] at hcq; exact hαβ hcq
  set M : Finset (ZMod q) := Finset.univ.filter (fun c => ι c ∈ T ∧ ι c ≠ α ∧ ι c ≠ β) with hM
  have hMimg : M.image ι = (T.erase α).erase β := by
    ext y
    simp only [hM, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨c, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h3, h2, h1⟩
    · rintro ⟨h3, h2, h1⟩
      obtain ⟨c, rfl⟩ := fixed_mem_range q (hfix _ h1 h2 h3)
      exact ⟨c, ⟨h1, h2, h3⟩, rfl⟩
  have hlin : ∀ r ∈ M.val.map (fun c => X - C c), r.natDegree = 1 := by
    intro r hr
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hr
    exact natDegree_X_sub_C c
  refine ⟨G ::ₘ M.val.map (fun c => X - C c), ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases Multiset.mem_cons.mp hr with rfl | hr
    · exact ⟨hGmonic, hGirr⟩
    · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hr
      exact ⟨monic_X_sub_C c, irreducible_X_sub_C c⟩
  · rw [Multiset.nodup_cons]
    constructor
    · intro h
      have := hlin G h
      omega
    · refine Multiset.Nodup.map (fun a b h => ?_) M.nodup
      simpa using congrArg (fun r : (ZMod q)[X] => r.coeff 0) h
  · apply map_injective ι ι.injective
    rw [Polynomial.map_multiset_prod, Multiset.map_cons, Multiset.prod_cons, hGmap, hg,
      Multiset.map_map]
    have e1 : ((M.val.map ((Polynomial.map ι) ∘ fun c => X - C c))).prod =
        ∏ y ∈ (T.erase α).erase β, (X - C y) := by
      rw [← hMimg, Finset.prod_image (fun a _ b _ h => ι.injective h)]
      rw [Finset.prod_eq_multiset_prod]
      simp
    rw [e1, ← Finset.mul_prod_erase T _ hα, ← Finset.mul_prod_erase (T.erase α) _
      (Finset.mem_erase.mpr ⟨hαβ.symm, hβ⟩), mul_assoc]
  · rw [Multiset.countP_cons_of_pos (p := fun r : (ZMod q)[X] => r.natDegree = 2) _ hGdeg,
      Multiset.countP_eq_zero.mpr]
    intro r hr
    rw [hlin r hr]
    omega
  · intro r hr
    rcases Multiset.mem_cons.mp hr with rfl | hr
    · exact Or.inl hGdeg
    · right; rw [hlin r hr]

open OMA.S_mo_360417

/-- A Frobenius element that is a transposition forces the factorization pattern mod `q`. -/
theorem OMA.solution : OMA.R_mo_360417_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p hpodd hprime hp5 f hf hdeg
  dsimp only
  rintro ⟨q, hq, hsep, Q, hQ, hQunder, σ, ⟨a, b, hab, hσa, hσb, hσx⟩, hfrob⟩
  classical
  have : Fact q.Prime := ⟨hq⟩
  letI : IsFractionRing (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) ((f.map (Int.castRingHom ℚ)).SplittingField) := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ ((f.map (Int.castRingHom ℚ)).SplittingField) (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField))
  have t1 : ∀ x : (f.map (Int.castRingHom ℚ)).rootSet ((f.map (Int.castRingHom ℚ)).SplittingField), (σ • x).1 = σ x.1 := fun x => rfl
  -- the Frobenius congruence with the residue cardinality computed
  have hfr : ∀ x : (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)), galRestrict ℤ ℚ ((f.map (Int.castRingHom ℚ)).SplittingField) (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) σ x - x ^ q ∈ Q := by
    intro x
    have h := hfrob x
    rw [hQunder, Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv, Nat.card_zmod] at h
    exact h
  -- roots of (f.map (Int.castRingHom ℚ)) are algebraic integers
  have hint : ∀ x : ((f.map (Int.castRingHom ℚ)).SplittingField), aeval x (f.map (Int.castRingHom ℚ)) = 0 → x ∈ (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) := by
    intro x hx
    rw [mem_integralClosure_iff]
    refine ⟨f, hf.1, ?_⟩
    have h2 : aeval x f = 0 := (aeval_map_algebraMap ℚ x f).symm.trans hx
    rwa [aeval_def] at h2
  let liftB : ((f.map (Int.castRingHom ℚ)).SplittingField) → (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) := fun x => if h : x ∈ (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) then ⟨x, h⟩ else 0
  have hlift : ∀ x, x ∈ (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) → algebraMap (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) ((f.map (Int.castRingHom ℚ)).SplittingField) (liftB x) = x := by
    intro x h
    simp only [liftB, dif_pos h]
    rfl
  have hmemR : ∀ x : ((f.map (Int.castRingHom ℚ)).SplittingField), x ∈ ((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)) ↔ x ∈ (f.map (Int.castRingHom ℚ)).rootSet ((f.map (Int.castRingHom ℚ)).SplittingField) := by
    intro x
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
  have hRroot : ∀ x ∈ ((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)), aeval x (f.map (Int.castRingHom ℚ)) = 0 := fun x hx => (mem_aroots.mp hx).2
  have hFmon : (f.map (Int.castRingHom ℚ)).Monic := hf.1.map _
  have hprodL : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ((f.map (Int.castRingHom ℚ)).SplittingField)) = (((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)).map (fun x => X - C x)).prod :=
    (SplittingField.splits (f.map (Int.castRingHom ℚ))).eq_prod_roots_of_monic (hFmon.map _)
  have hprodB : f.map (algebraMap ℤ (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField))) = (((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)).map (fun x => X - C (liftB x))).prod := by
    apply Polynomial.map_injective (algebraMap (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) ((f.map (Int.castRingHom ℚ)).SplittingField)) (IsIntegralClosure.algebraMap_injective (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) ℤ ((f.map (Int.castRingHom ℚ)).SplittingField))
    have e1 : (f.map (algebraMap ℤ (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)))).map (algebraMap (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) ((f.map (Int.castRingHom ℚ)).SplittingField)) = f.map (Int.castRingHom ((f.map (Int.castRingHom ℚ)).SplittingField)) := by
      rw [Polynomial.map_map]; congr 1
    have e2 : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ((f.map (Int.castRingHom ℚ)).SplittingField)) = f.map (Int.castRingHom ((f.map (Int.castRingHom ℚ)).SplittingField)) := by
      rw [Polynomial.map_map]; congr 1
    rw [e1, ← e2, hprodL, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro x hx
    simp [hlift x (hint x (hRroot x hx))]
  -- the residue field
  have hQmax : Q.IsMaximal := by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ)
    change (Q.under ℤ).IsMaximal
    rw [hQunder]
    exact PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hq).irreducible
  letI : Field ((integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) ⧸ Q) := Ideal.Quotient.field Q
  have hkey : ∀ z : ℤ, algebraMap ℤ (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) z ∈ Q ↔ (q : ℤ) ∣ z := by
    intro z
    change z ∈ Q.under ℤ ↔ _
    rw [hQunder, Ideal.mem_span_singleton]
  have : CharP ((integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) ⧸ Q) q := by
    refine ⟨fun n => ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk Q) n, Ideal.Quotient.eq_zero_iff_mem]
    have e : (n : (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField))) = algebraMap ℤ (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) (n : ℤ) := by simp
    rw [e, hkey, Int.natCast_dvd_natCast]
  let red : ((f.map (Int.castRingHom ℚ)).SplittingField) → (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) ⧸ Q := fun x => Ideal.Quotient.mk Q (liftB x)
  let ι := ZMod.castHom (dvd_refl q) ((integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) ⧸ Q)
  have hg : (f.map (Int.castRingHom (ZMod q))).map ι =
      ((((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)).map red).map (fun y => X - C y)).prod := by
    rw [Polynomial.map_map]
    have e : ι.comp (Int.castRingHom (ZMod q)) = (Ideal.Quotient.mk Q).comp (algebraMap ℤ (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField))) :=
      RingHom.ext_int _ _
    rw [e, ← Polynomial.map_map, hprodB, Polynomial.map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    simp [red]
  have hnodup : (((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)).map red).Nodup := by
    have hs := hsep.map (f := ι)
    rw [hg] at hs
    have := nodup_roots hs
    rwa [roots_multiset_prod_X_sub_C] at this
  have hσR : ∀ x ∈ ((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)), σ x ∈ ((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)) := by
    intro x hx
    have := (σ • (⟨x, (hmemR x).mp hx⟩ : (f.map (Int.castRingHom ℚ)).rootSet ((f.map (Int.castRingHom ℚ)).SplittingField))).2
    rw [t1] at this
    exact (hmemR _).mpr this
  have hred : ∀ x ∈ ((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)), red (σ x) = red x ^ q := by
    intro x hx
    have hxB := hint x (hRroot x hx)
    have hσxB := hint (σ x) (hRroot _ (hσR x hx))
    have e : galRestrict ℤ ℚ ((f.map (Int.castRingHom ℚ)).SplittingField) (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) σ (liftB x) = liftB (σ x) := by
      apply IsIntegralClosure.algebraMap_injective (integralClosure ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)) ℤ ((f.map (Int.castRingHom ℚ)).SplittingField)
      rw [hlift _ hσxB]
      refine (algebraMap_galRestrict_apply ℤ (K := ℚ) σ (liftB x)).trans ?_
      rw [hlift x hxB]
      rfl
    have h := hfr (liftB x)
    rw [e] at h
    simp only [red]
    rw [← map_pow, Ideal.Quotient.eq]
    exact h
  have haR : a.1 ∈ ((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)) := (hmemR _).mpr a.2
  have hbR : b.1 ∈ ((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)) := (hmemR _).mpr b.2
  have hinj : ∀ x ∈ ((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)), ∀ y ∈ ((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)), red x = red y → x = y := Multiset.inj_on_of_nodup_map hnodup
  have hσa' : σ a.1 = b.1 := by rw [← t1, hσa]
  have hσb' : σ b.1 = a.1 := by rw [← t1, hσb]
  have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  refine ⟨q, hq, finish q (((f.map (Int.castRingHom ℚ)).aroots ((f.map (Int.castRingHom ℚ)).SplittingField)).map red).toFinset (red a.1) (red b.1)
    (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ haR))
    (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hbR))
    (fun h => hab' (hinj _ haR _ hbR h)) ?_ ?_ ?_ _ ?_⟩
  · rw [← hred _ haR, hσa']
  · rw [← hred _ hbR, hσb']
  · intro y hy hya hyb
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
    have hxa : (⟨x, (hmemR x).mp hx⟩ : (f.map (Int.castRingHom ℚ)).rootSet ((f.map (Int.castRingHom ℚ)).SplittingField)) ≠ a := by
      rintro rfl; exact hya rfl
    have hxb : (⟨x, (hmemR x).mp hx⟩ : (f.map (Int.castRingHom ℚ)).rootSet ((f.map (Int.castRingHom ℚ)).SplittingField)) ≠ b := by
      rintro rfl; exact hyb rfl
    have := congrArg Subtype.val (hσx _ hxa hxb)
    rw [t1] at this
    rw [← hred x hx, this]
  · rw [hg, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
