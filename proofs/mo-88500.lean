import OMAStatements.S_mo_88500

namespace OMA.S_mo_88500

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

private abbrev Coord (k : Type*) [Field k] (n : ℕ) := MvPolynomial (Fin (n + 1)) k

private abbrev Forms (k : Type*) [Field k] (n d : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d

private noncomputable instance : GradedAlgebra (homogeneousSubmodule (Fin (n + 1)) k) :=
  MvPolynomial.gradedAlgebra

private abbrev IsHomIdeal (I : Ideal (Coord k n)) : Prop :=
  I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) k)

private instance (d : ℕ) : Module.Finite k (Forms k n d) :=
  .of_fg (homogeneousSubmodule_fg _ _ _)

private theorem hf_antitone {I J : Ideal (Coord k n)} (hIJ : I ≤ J) (d : ℕ) :
    hilbertFunction J d ≤ hilbertFunction I d :=
  LinearMap.finrank_le_finrank_of_surjective
    (Submodule.factor_surjective (show equations I d ≤ equations J d from fun _ h => hIJ h))

private theorem homComponent_mul {a b : Coord k n} {e d : ℕ} (ha : a.IsHomogeneous e) :
    homogeneousComponent (e + d) (a * b) = a * homogeneousComponent d b := by
  simpa only [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply] using
    DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (Fin (n + 1)) k)
      (b := b) (j := d) ha

private theorem irr_power_membership {d : ℕ} {p : Coord k n} (hp : p.IsHomogeneous d) :
    p ∈ irrelevantIdeal k n ^ d :=
  (mem_pow_idealOfVars_iff d p).2 fun x hx => by
    rw [Finsupp.degree_eq_weight_one]
    exact (hp (mem_support_iff.1 hx)).ge

private theorem irr_le {P : Ideal (Coord k n)} (h : equations P 1 = ⊤) : irrelevantIdeal k n ≤ P :=
  Ideal.span_le.2 <| Set.range_subset_iff.2 fun i =>
    h.ge (Submodule.mem_top (x := ⟨X i, isHomogeneous_X k i⟩))

private theorem exists_regular_linear [Infinite k] (I : Ideal (Coord k n))
    (hI : IsSaturated I) : ∃ x : Forms k n 1,
      ∀ p : Coord k n, (x : Coord k n) * p ∈ I → p ∈ I := by
  have := (associatedPrimes.finite (Coord k n) (Coord k n ⧸ I)).to_subtype
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : associatedPrimes (Coord k n) (Coord k n ⧸ I) => equations P.1 1) fun P h => by
    obtain ⟨hP, z, hz⟩ := isAssociatedPrime_iff.1 P.2
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine hP.ne_top (hz.trans ?_)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hI 1 (Submodule.mem_colon.2 fun a ha => ?_)),
      Submodule.colon_singleton_zero]
    have hmem := irr_le h (by simpa using ha)
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot] at hmem
    exact (mul_comm a p ▸ (Ideal.Quotient.eq_zero_iff_mem (a := a * p)).1 hmem : p * a ∈ I)
  refine ⟨x, fun p hp => by_contra fun h => ?_⟩
  obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.1 <|
    (Set.ext_iff.1 (biUnion_associatedPrimes_eq_zero_divisors _ (Coord k n ⧸ I)) x.1).2
      ⟨Ideal.Quotient.mk I p, mt Ideal.Quotient.eq_zero_iff_mem.1 h,
        Ideal.Quotient.eq_zero_iff_mem.2 hp⟩
  exact hx ⟨P, hP⟩ hxP

private theorem homogeneous_colon {I : Ideal (Coord k n)} (hI : IsHomIdeal I) (b : ℕ) :
    IsHomIdeal (I.colon ((irrelevantIdeal k n ^ b : Ideal _) : Set _)) := by
  intro d p hp
  rw [irrelevantIdeal, pow_idealOfVars_eq_span, Ideal.span, Submodule.colon_span] at hp ⊢
  rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
  refine Submodule.mem_colon.2 fun _ ⟨s, hs, e⟩ => e ▸ ?_
  rw [smul_eq_mul, mul_comm, ← homComponent_mul (isHomogeneous_monomial 1 hs),
    mul_comm (monomial s _)]
  exact homogeneousComponent_mem_of_mem hI (Submodule.mem_colon.1 hp _ ⟨s, hs, rfl⟩) _

private theorem saturate {I : Ideal (Coord k n)} (hI : IsHomIdeal I) :
    ∃ J : Ideal (Coord k n), I ≤ J ∧ IsHomIdeal J ∧ IsSaturated J ∧
      ∃ N : ℕ, ∀ d ≥ N, hilbertFunction I d = hilbertFunction J d := by
  let B := irrelevantIdeal k n
  obtain ⟨b, hb⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance
    (⟨fun m => I.colon ((B ^ m : Ideal _) : Set _),
      fun _ _ h => Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right h)⟩ : ℕ →o Ideal (Coord k n))
  let J := I.colon ((B ^ b : Ideal _) : Set _)
  have hIJ : I ≤ J := Ideal.le_colon
  refine ⟨J, hIJ, homogeneous_colon hI b, fun m p hp => ?_, ?_⟩
  · rw [show J = I.colon ((B ^ (m + b) : Ideal _) : Set _) from hb _ (by omega)]
    refine Submodule.mem_colon.2 fun x hx => ?_
    rw [SetLike.mem_coe, pow_add] at hx
    refine Submodule.mul_induction_on hx (fun a ha c hc => ?_) fun _ _ h h' => ?_
    · simpa only [smul_eq_mul, mul_assoc] using
        Submodule.mem_colon.1 (Submodule.mem_colon.1 hp a ha) c hc
    · simpa only [smul_eq_mul, mul_add] using I.add_mem h h'
  · obtain ⟨c, hc⟩ := B.exists_pow_inf_eq_pow_smul (M := Coord k n) J
    refine ⟨b + c, fun d hd => ?_⟩
    have h := hc d (by omega)
    simp only [smul_eq_mul, Ideal.mul_top] at h
    have hinf : B ^ d ⊓ J ≤ I := h ▸
      (mul_le_mul' (Ideal.pow_le_pow_right (by omega : b ≤ d - c)) inf_le_right).trans
        (Ideal.mul_le.2 fun a ha p hp => mul_comm p a ▸ Submodule.mem_colon.1 hp a ha)
    rw [hilbertFunction, hilbertFunction,
      le_antisymm (show equations I d ≤ equations J d from fun _ h => hIJ h)
        fun p hp => hinf ⟨irr_power_membership p.2, hp⟩]

private theorem hilbert_cut {I : Ideal (Coord k n)} (hI : IsHomIdeal I)
    {x : Coord k n} {e : ℕ} (hx : x.IsHomogeneous e)
    (hreg : ∀ p : Coord k n, x * p ∈ I → p ∈ I) (d : ℕ) :
    hilbertFunction I (e + d) =
      hilbertFunction I d + hilbertFunction (I ⊔ Ideal.span {x}) (e + d) := by
  let K := I ⊔ Ideal.span {x}
  let L : Forms k n d →ₗ[k] Forms k n (e + d) :=
    ((LinearMap.mulLeft k x).domRestrict (Forms k n d)).codRestrict
      (Forms k n (e + d)) (fun p => hx.mul p.2)
  let f := (equations I d).mapQ (equations I (e + d)) L (fun p hp => I.mul_mem_left x hp)
  let g := Submodule.factor (show equations I (e + d) ≤ equations K (e + d) from
    fun _ h => Ideal.mem_sup_left h)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv => by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have h : L p ∈ equations I (e + d) := (Submodule.Quotient.mk_eq_zero _).1 hv
    exact (Submodule.Quotient.mk_eq_zero _).2 (hreg p h)
  have hfg : Function.Exact f g := by
    intro v
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine (Submodule.Quotient.mk_eq_zero _ (x := p)).trans ⟨fun hp => ?_, ?_⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      refine ⟨Submodule.Quotient.mk ⟨homogeneousComponent d q, homogeneousComponent_mem _ _⟩,
        (Submodule.Quotient.eq _).2 (?_ : x * homogeneousComponent d q - (p : Coord k n) ∈ I)⟩
      have h := congrArg (homogeneousComponent (e + d)) hab
      rw [map_add, mul_comm q x, homComponent_mul hx, Submodule.subtype_apply, homogeneousComponent_eq_self p.2] at h
      rw [← h, sub_add_cancel_right]
      exact I.neg_mem (homogeneousComponent_mem_of_mem hI ha _)
    · rintro ⟨w, hw⟩
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      have h : x * q - p ∈ I := (Submodule.Quotient.eq (equations I (e + d))).1 hw
      have := sub_mem (Ideal.mem_sup_right (S := I)
        (Ideal.mul_mem_right (q : Coord k n) _ (Ideal.mem_span_singleton_self x)))
        (Ideal.mem_sup_left h)
      rwa [sub_sub_cancel] at this
  have h := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (Submodule.factor_surjective _), finrank_top,
    hfg.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf, add_comm] at h
  exact h.symm

private theorem hf_zero_iff {I : Ideal (Coord k n)} (d : ℕ) :
    hilbertFunction I d = 0 ↔ equations I d = ⊤ :=
  Module.finrank_zero_iff.trans Submodule.Quotient.subsingleton_iff

private theorem raw_hilbert (d : ℕ) :
    hilbertFunction (⊥ : Ideal (Coord k n)) d = (n + d).choose n := by
  rw [hilbertFunction, (Submodule.quotEquivOfEqBot (equations (⊥ : Ideal (Coord k n)) d)
      (eq_bot_iff.2 fun p hp => Subtype.ext hp)).finrank_eq,
    homogeneousSubmodule_eq_finsupp_supported]
  refine (Module.finrank_eq_nat_card_basis (basisRestrictSupport k _)).trans
    ((Nat.card_congr (Sym.equivNatSum (Fin (n + 1)) d).symm).trans ?_)
  rw [Sym.natCard_sym_eq_choose, Nat.card_fin, show n + 1 + d - 1 = n + d by omega,
    Nat.choose_symm_add]

private theorem hilbert_from_eventual [Infinite k] (r : ℕ) {I : Ideal (Coord k n)}
    (hI : IsHomIdeal I) (hSat : IsSaturated I) (N : ℕ)
    (hN : ∀ d ≥ N, hilbertFunction I d + (d + r - 1).choose (r + 1) = (d + r + 1).choose (r + 1))
    (d : ℕ) : hilbertFunction I d + (d + r - 1).choose (r + 1) = (d + r + 1).choose (r + 1) := by
  have hI' : I ≠ ⊤ := by
    rintro rfl
    have h := hN (N + 1) (by omega)
    rw [(hf_zero_iff _).2 (by simp [equations]), zero_add, show N + 1 + r - 1 = N + r by omega,
      Nat.add_right_comm N 1, Nat.choose_succ_succ'] at h
    have := Nat.choose_pos (show r ≤ N + r + 1 by omega)
    have := Nat.choose_le_choose (r + 1) (Nat.le_add_right (N + r) 1)
    omega
  have h0 : hilbertFunction I 0 = 1 := by
    have h1 := hf_antitone (bot_le : ⊥ ≤ I) 0
    rw [raw_hilbert, add_zero, Nat.choose_self] at h1
    have : hilbertFunction I 0 ≠ 0 := fun h => hI' <| (Ideal.eq_top_iff_one I).2 <|
      ((hf_zero_iff 0).1 h).ge (Submodule.mem_top (x := ⟨1, isHomogeneous_one _ _⟩))
    omega
  obtain ⟨x, hx⟩ := exists_regular_linear I hSat
  let K := I ⊔ Ideal.span {(x : Coord k n)}
  have hcut (d : ℕ) :
      hilbertFunction I (d + 1) = hilbertFunction I d + hilbertFunction K (d + 1) := by
    simpa only [Nat.add_comm 1 d] using hilbert_cut hI x.2 hx d
  cases r with
  | zero =>
    simp only [add_zero, zero_add, Nat.choose_one_right] at hN ⊢
    have hmono : Monotone (hilbertFunction I) := monotone_nat_of_le_succ fun d => by
      rw [hcut]; omega
    have hlow : 2 ≤ hilbertFunction I 1 := by
      by_contra! hlt
      have h1 : hilbertFunction I 1 = hilbertFunction I 0 + hilbertFunction K 1 := hcut 0
      have hK := irr_le ((hf_zero_iff (I := K) 1).1 (by omega))
      have hall (d : ℕ) : hilbertFunction I d = 1 := by
        induction d with
        | zero => exact h0
        | succ d ih =>
          rw [hcut, ih, (hf_zero_iff (I := K) _).2 (eq_top_iff.2 fun p _ =>
            hK (Ideal.pow_le_self d.succ_ne_zero (irr_power_membership p.2)))]
      have := hN (N + 1) (by omega)
      rw [hall] at this
      omega
    rcases d with _ | d
    · omega
    · have := hmono (show 1 ≤ d + 1 by omega)
      have := hmono (show d + 1 ≤ d + 1 + N by omega)
      have := hN (d + 1 + N) (by omega)
      omega
  | succ r =>
    obtain ⟨J, hKJ, hJ, hJsat, M, hM⟩ := saturate (I := K)
      (hI.sup (Ideal.homogeneous_span _ _ fun y hy => hy ▸ ⟨1, x.2⟩))
    simp only [← add_assoc, Nat.add_sub_cancel] at hN ⊢
    have hJall := hilbert_from_eventual r hJ hJsat (N + M + 1) fun d hd => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
      have h₁ := hN d (by omega)
      have h₂ := hN (d + 1) (by omega)
      have h₃ := hcut d
      have p₁ := Nat.choose_succ_succ' (d + r + 2) (r + 1)
      have p₂ := Nat.choose_succ_succ' (d + r) (r + 1)
      rw [← hM (d + 1) (by omega)]
      simp only [Nat.add_right_comm _ 1, Nat.add_sub_cancel] at h₂ p₁ p₂ ⊢
      ring_nf at h₁ h₂ h₃ p₁ p₂ ⊢
      omega
    have hmono : Monotone fun d : ℕ =>
        (hilbertFunction I d : ℤ) + (d + r).choose (r + 1 + 1) - (d + r + 1 + 1).choose (r + 1 + 1) :=
      monotone_nat_of_le_succ fun d => by
        have h₁ := hf_antitone hKJ (d + 1)
        have h₂ := hJall (d + 1)
        have h₃ := hcut d
        have p₁ := Nat.choose_succ_succ' (d + r + 2) (r + 1)
        have p₂ := Nat.choose_succ_succ' (d + r) (r + 1)
        simp only [Nat.add_right_comm _ 1, Nat.add_sub_cancel] at h₂ p₁ p₂ ⊢
        ring_nf at h₁ h₂ h₃ p₁ p₂ ⊢
        omega
    have hlo := hmono (Nat.zero_le d)
    have hhi := hmono (Nat.le_add_right d N)
    have := hN (d + N) (by omega)
    simp [h0, Nat.choose_eq_zero_of_lt] at hlo
    dsimp only at hhi
    omega

private theorem quadric_hilbert {r : ℕ} {q : Coord k (r + 1)} (hq : q.IsHomogeneous 2)
    (hne : q ≠ 0) (d : ℕ) :
    hilbertFunction (Ideal.span {q}) (2 + d) + (2 + d + r - 1).choose (r + 1) =
      (2 + d + r + 1).choose (r + 1) := by
  have h := hilbert_cut (Ideal.IsHomogeneous.bot _) hq (fun p hp => by simpa [hne] using hp) d
  rw [bot_sup_eq, raw_hilbert, raw_hilbert] at h
  rw [show 2 + d + r - 1 = r + 1 + d by omega, show 2 + d + r + 1 = r + 1 + (2 + d) by omega]
  omega

end OMA.S_mo_88500

open OMA.S_mo_88500 in
theorem OMA.solution : type_of% @OMA.S_mo_88500.main := by
  intro k _ _ r n Y q hY hSat hq hqirr ⟨N, hN⟩
  have h1 := hilbert_from_eventual r hY hSat (N + 2) (fun d hd => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
    rw [hN (2 + d) (by omega)]
    exact quadric_hilbert hq hqirr.ne_zero d) 1
  rw [Nat.add_sub_cancel_left, Nat.choose_succ_self, add_zero, add_comm 1,
    Nat.choose_succ_self_right] at h1
  rw [show linearSpanEquations Y = equations Y 1 from csSup_Iic]
  exact h1
