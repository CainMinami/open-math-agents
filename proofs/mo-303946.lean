import OMAStatements.S_mo_303946

open OMA.S_mo_303946 in
theorem OMA.solution : type_of% @OMA.S_mo_303946.main :=
  by
  classical
  intro k L _ _ _ h2 hdim σ (hσ : σ ≠ 1)
  have : FiniteDimensional k L := .of_finrank_pos (by omega)
  have hU : (Finset.univ : Finset (L ≃ₐ[k] L)) = {1, σ} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      ((AlgEquiv.card_le.trans_eq hdim).trans_eq (Finset.card_pair hσ.symm).symm)).symm
  have : IsGalois k L := .of_card_aut_eq_finrank k L
    (by rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hU, Finset.card_pair hσ.symm, hdim])
  have hm (τ : L ≃ₐ[k] L) : τ ∈ ({1, σ} : Finset _) := hU ▸ Finset.mem_univ τ
  have hi (x : L) : σ (σ x) = x := by
    have := hm (σ * σ)
    rw [Finset.mem_insert, Finset.mem_singleton, mul_eq_right] at this
    exact DFunLike.congr_fun (this.resolve_right hσ) x
  have hN (x : L) : algebraMap k L (Algebra.norm k x) = x * σ x := by
    rw [Algebra.norm_eq_prod_automorphisms, hU, Finset.prod_pair hσ.symm, AlgEquiv.one_apply]
  have hf (x : L) (h : σ x = x) : x ∈ Set.range (algebraMap k L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed x).2 fun τ => by
      rcases Finset.mem_insert.1 (hm τ) with rfl | h' <;> simp_all
  have h2L : (2 : L) ≠ 0 := map_ofNat (algebraMap k L) 2 ▸ (map_ne_zero _).2 h2
  have key (a b : L) : hopfMap σ !![a, -σ b; b, σ a] =
      !![algebraMap k L (Algebra.norm k a - Algebra.norm k b), σ (-2 * (a * b));
        -2 * (a * b), -algebraMap k L (Algebra.norm k a - Algebra.norm k b)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hopfMap, Matrix.mul_apply, hN, hi, map_ofNat] <;> ring
  refine Iff.trans (b := ∀ (z : k) (ζ : L), ∃ a b,
      Algebra.norm k a - Algebra.norm k b = z ∧ a * b = ζ)
    ⟨fun hs z ζ => ?_, fun hp y ⟨hT, ht⟩ => ?_⟩
    ⟨fun hp => ?_, fun ⟨_, _, he, d, hd, ι, hι⟩ z ζ => ?_⟩
  · obtain ⟨x, hx, e⟩ := hs !![algebraMap k L z, σ (-2 * ζ); -2 * ζ, -algebraMap k L z]
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [hi, map_ofNat],
        by simp [Matrix.trace_fin_two]⟩
    have h0 := congrFun (hx ![1, 0]) 0
    have h1 := congrFun (hx ![1, 0]) 1
    simp [jMap, Matrix.mulVec, dotProduct] at h0 h1
    rw [Matrix.eta_fin_two x, h0, h1, key] at e
    exact ⟨_, _, (algebraMap k L).injective (congrFun₂ e 0 0),
      mul_left_cancel₀ (neg_ne_zero.2 h2L) (congrFun₂ e 1 0)⟩
  · have h (i j) : σ (y j i) = y i j := congrFun₂ hT i j
    obtain ⟨z, hz⟩ := hf _ (h 0 0)
    obtain ⟨a, b, hab, hab'⟩ := hp z (y 1 0 / -2)
    refine ⟨!![a, -σ b; b, σ a], fun v => ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [jMap, Matrix.mulVec, dotProduct, hi] <;> ring
    · rw [key, hab, hab', mul_div_cancel₀ _ (neg_ne_zero.2 h2L), h, hz,
        neg_eq_of_add_eq_zero_right ((Matrix.trace_fin_two y).symm.trans ht), ← Matrix.eta_fin_two]
  · have h1 (z : k) (ζ : L) : IsSquare (z ^ 2 + Algebra.norm k ζ) := by
      obtain ⟨a, b, h, rfl⟩ := hp (2 * z) ζ
      exact ⟨z + Algebra.norm k b, by rw [map_mul, eq_add_of_sub_eq h]; ring⟩
    have hS (ζ : L) : IsSquare (Algebra.norm k ζ) := by simpa using h1 0 ζ
    obtain ⟨α, hα⟩ : ∃ α, σ α ≠ α := not_forall.1 fun h => hσ (AlgEquiv.ext h)
    have hι0 := sub_ne_zero.2 hα.symm
    have hσι : σ (α - σ α) = -(α - σ α) := by rw [map_sub, hi, neg_sub]
    generalize α - σ α = ι at hι0 hσι
    obtain ⟨c, hc⟩ := hf (ι ^ 2) (by rw [map_pow, hσι, neg_sq])
    have hcs : ¬IsSquare c := by
      rintro ⟨s, rfl⟩
      rw [map_mul, ← sq] at hc
      have : σ ι = ι := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc.symm with rfl | rfl <;> simp
      exact hι0 ((mul_eq_zero.1
        (show 2 * ι = 0 by linear_combination hσι - this)).resolve_left h2L)
    have hdS : IsSquare (-c) := by
      have : Algebra.norm k ι = -c :=
        (algebraMap k L).injective (by rw [hN, hσι, map_neg, hc]; ring)
      exact this ▸ hS ι
    let C : RingCone k :=
      { Submonoid.square k with
        zero_mem' := IsSquare.zero
        add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => hx ▸ hy ▸ by
          simpa [← sq, Algebra.norm_algebraMap, hdim] using h1 x (algebraMap k L y)
        eq_zero_of_mem_of_neg_mem' := fun (ha : IsSquare _) (hb : IsSquare _) => by
          by_contra h
          exact hcs (by simpa [neg_div_self h] using (hb.div ha).mul hdS) }
    have : HasMemOrNegMem C := ⟨fun z => show IsSquare z ∨ IsSquare (-z) by
      obtain ⟨a, b, h, hab⟩ := hp z 0
      rcases mul_eq_zero.1 hab with rfl | rfl <;> simp at h <;> simp [← h, hS]⟩
    let _ := LinearOrder.mkOfAddGroupCone C
    have := IsOrderedRing.mkOfCone C
    exact ⟨inferInstance, IsOrderedRing.toIsStrictOrderedRing k,
      fun a (ha : IsSquare (a - 0)) => by simpa using ha, -c,
      lt_of_le_of_ne (show IsSquare (-c - 0) by simpa using hdS)
        fun h => hcs ⟨0, by simpa using h⟩, ι, by rw [neg_neg, hc]⟩
  · have hσι : σ ι = -ι := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1
        (show σ ι ^ 2 = ι ^ 2 by rw [← map_pow, hι, σ.commutes]) with h | h
      · obtain ⟨c, hc⟩ := hf ι h
        have : c ^ 2 = -d := (algebraMap k L).injective (by rw [map_pow, hc, hι])
        linarith [sq_nonneg c]
      · exact h
    have hpos (ζ : L) : 0 ≤ Algebra.norm k ζ := by
      obtain ⟨u, hu⟩ := hf (ζ + σ ζ) (by rw [map_add, hi, add_comm])
      obtain ⟨v, hv⟩ := hf ((ζ - σ ζ) * ι) (by rw [map_mul, map_sub, hi, hσι]; ring)
      have : d * (4 * Algebra.norm k ζ) = d * u ^ 2 + v ^ 2 := (algebraMap k L).injective (by
        simp only [map_mul, map_add, map_pow, map_ofNat, hN, hu, hv]
        rw [map_neg] at hι
        linear_combination -(ζ - σ ζ) ^ 2 * hι)
      nlinarith [hd, mul_nonneg hd.le (sq_nonneg u), sq_nonneg v]
    obtain ⟨w, hw⟩ := he (z ^ 2 + 4 * Algebra.norm k ζ) (by have := hpos ζ; positivity)
    obtain ⟨t, ht⟩ : ∃ t, t = (|w| - z) / 2 := ⟨_, rfl⟩
    have hq : t * (t + z) = Algebra.norm k ζ := by
      rw [ht]
      linear_combination (1 / 4 : k) * sq_abs w - (1 / 4 : k) * hw
    have ht0 : 0 ≤ t := by
      have := sq_le_sq.1 (show z ^ 2 ≤ w ^ 2 by rw [sq w, ← hw]; linarith [hpos ζ])
      linarith [le_abs_self z]
    obtain ⟨r, hr⟩ := he t ht0
    by_cases h0 : t = 0
    · obtain rfl : ζ = 0 := Algebra.norm_eq_zero_iff.1 (by rw [← hq, h0, zero_mul])
      obtain ⟨s, hs⟩ := he z (by linarith [abs_nonneg w])
      exact ⟨algebraMap k L s, 0, by simp [Algebra.norm_algebraMap, hdim, sq, hs], mul_zero _⟩
    · have hr0 : algebraMap k L r ≠ 0 := (map_ne_zero _).2 fun h => h0 (by rw [hr, h, mul_zero])
      have hb : Algebra.norm k (algebraMap k L r) = t := by
        simp [Algebra.norm_algebraMap, hdim, sq, ← hr]
      refine ⟨ζ / algebraMap k L r, _, ?_, div_mul_cancel₀ _ hr0⟩
      have : Algebra.norm k (ζ / algebraMap k L r) * Algebra.norm k (algebraMap k L r)
          = Algebra.norm k ζ := by rw [← map_mul, div_mul_cancel₀ _ hr0]
      rw [hb, ← hq, mul_comm] at this
      rw [mul_left_cancel₀ h0 this, hb, add_sub_cancel_left]
