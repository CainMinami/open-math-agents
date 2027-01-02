import OMAReductions.R_arxiv_2605_20131_R1

open MvPolynomial Finset

namespace OMAH2

variable {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]

lemma coeff_sumX {ι : Type*} [Fintype ι] (g : ι → Multiset σ) (hg : g.Injective) (d : σ →₀ ℕ)
    [Decidable (d.toMultiset ∈ Set.range g)] :
    coeff d (∑ i, ((g i).map (X : σ → MvPolynomial σ ℤ)).prod) =
      if d.toMultiset ∈ Set.range g then 1 else 0 := by
  have h i : ((g i).map (X : σ → MvPolynomial σ ℤ)).prod = monomial (g i).toFinsupp 1 := by
    rw [prod_multiset_map_count]; exact prod_X_pow_eq_monomial (s := (g i).toFinsupp)
  simp only [h, coeff_sum, coeff_monomial, Multiset.toFinsupp_eq_iff]
  split_ifs with hd
  · obtain ⟨i, hi⟩ := hd
    exact (Fintype.sum_eq_single i fun j hj => if_neg (hi ▸ hg.ne hj)).trans (if_pos hi)
  · exact sum_eq_zero fun i _ => if_neg fun e => hd ⟨i, e⟩

lemma coeff_hsymm (d : σ →₀ ℕ) (k : ℕ) :
    coeff d (hsymm σ ℤ k) = if d.degree = k then 1 else 0 := by
  classical
  exact (coeff_sumX _ Sym.coe_injective d).trans <| if_congr
    ⟨fun ⟨s, hs⟩ => (Finsupp.card_toMultiset d).symm.trans (hs ▸ s.2),
      fun h => ⟨⟨_, (Finsupp.card_toMultiset d).trans h⟩, rfl⟩⟩ rfl rfl

lemma coeff_msymm {n : ℕ} (d : σ →₀ ℕ) (la : Nat.Partition n) :
    coeff d (msymm σ ℤ la) = if d.support.val.map d = la.parts then 1 else 0 := by
  classical
  have key (s : Sym σ n) (hs : (s : Multiset σ) = d.toMultiset) :
      (Nat.Partition.ofSym s).parts = d.support.val.map d := by
    obtain rfl : Multiset.toFinsupp (s : Multiset σ) = d := by simp [hs]
    rfl
  refine (coeff_sumX _ (Sym.coe_injective.comp Subtype.val_injective) d).trans <|
    if_congr ⟨fun ⟨s, hs⟩ => ?_, fun h => ?_⟩ rfl rfl
  · rw [← key s.1 hs, s.2]
  · have hn : Multiset.card d.toMultiset = n := by
      rw [Finsupp.card_toMultiset, ← la.parts_sum, ← h]; rfl
    exact ⟨⟨⟨_, hn⟩, Nat.Partition.ext ((key _ rfl).trans h)⟩, rfl⟩

lemma card_support_le (d : σ →₀ ℕ) : d.support.card ≤ d.degree := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)

lemma eh_identity (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range (k+1), (-1 : ℤ)^i • (esymm σ ℤ i * hsymm σ ℤ (k - i)) = 0 := by
  ext d
  have key : ∀ i ≤ k, coeff d (esymm σ ℤ i * hsymm σ ℤ (k - i)) =
      if d.degree = k then (d.support.card.choose i : ℤ) else 0 := by
    intro i hi
    have hle (t : Finset σ) : (∑ j ∈ t, Finsupp.single j 1) ≤ d ↔ t ⊆ d.support := by
      simp only [Finsupp.le_def, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq',
        subset_iff, Finsupp.mem_support_iff]
      exact forall_congr' fun j => by split_ifs <;> simp [*, Nat.one_le_iff_ne_zero]
    have hf : (powersetCard i univ).filter (· ⊆ d.support) = powersetCard i d.support := by
      ext; simp [and_comm]
    rw [esymm_eq_sum_monomial, sum_mul, coeff_sum]
    simp only [coeff_monomial_mul', coeff_hsymm, one_mul, hle]
    rw [← sum_filter, hf, sum_congr rfl (g := fun _ => if d.degree = k then (1:ℤ) else 0)
      fun t ht => ?_]
    · simp
    · rw [mem_powersetCard] at ht
      have : (d - ∑ j ∈ t, Finsupp.single j 1).degree + i = d.degree := by
        conv_rhs => rw [← tsub_add_cancel_of_le ((hle t).mpr ht.1), map_add]
        simp [ht.2]
      exact if_congr (by omega) rfl rfl
  rw [coeff_sum, coeff_zero,
    sum_congr rfl fun i hi => by rw [coeff_smul, key i (mem_range_succ_iff.mp hi)]]
  split_ifs with hd
  · have := card_support_le d
    rw [eventually_constant_sum (N := d.support.card + 1)
      (fun i hi => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp) (by omega)]
    apply Int.alternating_sum_range_choose_of_ne
    rw [Ne, card_eq_zero, Finsupp.support_eq_empty]
    rintro rfl
    simp at hd
    omega
  · simp

lemma esymm_mem_adjoin (k : ℕ) :
    esymm σ ℤ k ∈ Algebra.adjoin ℤ (Set.range (hsymm σ ℤ)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [one_mem]
  have h := eh_identity (σ := σ) k hk
  rw [sum_range_succ, Nat.sub_self, hsymm_zero, mul_one] at h
  have : (-1 : ℤ)^k • esymm σ ℤ k ∈ Algebra.adjoin ℤ (Set.range (hsymm σ ℤ)) := by
    rw [eq_neg_of_add_eq_zero_right h]
    exact neg_mem (sum_mem fun i hi => Subalgebra.smul_mem _
      (mul_mem (ih i (mem_range.mp hi)) (Algebra.subset_adjoin ⟨_, rfl⟩)) _)
  rcases neg_one_pow_eq_or ℤ k with e | e <;> simpa [e] using this

lemma isHom_prod (l : Multiset ℕ) : IsHomogeneous ((l.map (hsymm σ ℤ)).prod) l.sum := by
  induction l using Multiset.induction_on with
  | empty => simpa using isHomogeneous_C σ (1 : ℤ)
  | cons a s ih =>
    have : IsHomogeneous (hsymm σ ℤ a) a := fun d hd => by
      simp [coeff_hsymm] at hd
      rwa [Finsupp.degree_eq_weight_one] at hd
    simpa using this.mul ih

lemma isHom_msymm {k : ℕ} (μ : Nat.Partition k) : IsHomogeneous (msymm σ ℤ μ) k := fun d hd => by
  simp [coeff_msymm] at hd
  have : d.degree = k := by rw [← μ.parts_sum, ← hd]; rfl
  rwa [Finsupp.degree_eq_weight_one] at this

lemma base (n : ℕ) (la : Nat.Partition n) : ∃ c : Nat.Partition n →₀ ℤ,
    (c.sum fun μ a => a • hsymmPart (Fin n) ℤ μ) = msymm (Fin n) ℤ la := by
  rw [← Finsupp.mem_span_range_iff_exists_finsupp]
  obtain ⟨p, hp⟩ := esymmAlgHom_fin_surjective ℤ (le_refl n) ⟨_, msymm_isSymmetric (Fin n) ℤ la⟩
  have h1 : msymm (Fin n) ℤ la ∈ Algebra.adjoin ℤ (Set.range (hsymm (Fin n) ℤ)) := by
    refine Algebra.adjoin_le
      (Set.range_subset_iff.mpr fun i : Fin n => esymm_mem_adjoin (i+1)) ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, (esymmAlgHom_apply _).symm.trans (congrArg Subtype.val hp)⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at h1
  obtain ⟨q, hq : aeval _ q = _⟩ := h1
  rw [← homogeneousComponent_eq_self (isHom_msymm la), ← hq]
  clear hq
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial d a =>
    have e : d.prod (fun i k => hsymm (Fin n) ℤ i ^ k) =
        (d.toMultiset.map (hsymm (Fin n) ℤ)).prod := by
      rw [prod_multiset_map_count, Finsupp.toFinset_toMultiset]; simp [Finsupp.prod]
    simp only [aeval_monomial, e, algebraMap_eq, C_mul', map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [homogeneousComponent_of_mem (isHom_prod _)]
    split_ifs with h
    · refine Submodule.subset_span ⟨.ofSums n _ h.symm, ?_⟩
      change ((d.toMultiset.filter (· ≠ 0)).map _).prod = _
      conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) d.toMultiset]
      simp [Multiset.filter_eq']
    · exact zero_mem _

lemma killCompl_sum {f : σ → τ} (hf : Function.Injective f) {n : ℕ} (c : Nat.Partition n →₀ ℤ) :
    killCompl hf (c.sum fun μ a => a • hsymmPart τ ℤ μ) =
      c.sum fun μ a => a • hsymmPart σ ℤ μ := by
  have (k : ℕ) : killCompl hf (hsymm τ ℤ k) = hsymm σ ℤ k := by
    ext d
    rw [coeff_killCompl, coeff_hsymm, coeff_hsymm, Finsupp.degree_mapDomain]
  simp [map_finsuppSum, hsymmPart, map_multiset_prod, this]

lemma killCompl_msymm {f : σ → τ} (hf : Function.Injective f) {n : ℕ} (la : Nat.Partition n) :
    killCompl hf (msymm τ ℤ la) = msymm σ ℤ la := by
  ext d
  simp only [coeff_killCompl, coeff_msymm, Finsupp.mapDomain_support_of_injective hf,
    image_val_of_injOn hf.injOn, Multiset.map_map, Function.comp_def, Finsupp.mapDomain_apply hf]

lemma vanish {n A : ℕ} (h : n ≤ A) (p : MvPolynomial (Fin A) ℤ) (hs : p.IsSymmetric)
    (hh : p.IsHomogeneous n) (hk : killCompl (Fin.castLE_injective h) p = 0) : p = 0 := by
  ext d
  rw [coeff_zero]
  by_contra hd
  have hS := card_support_le d
  rw [Finsupp.degree_eq_weight_one] at hS
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := d.support) (β := Fin n)
    (by rw [Fintype.card_coe, Fintype.card_fin]; exact hS.trans_eq (hh hd))
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : d.support → Fin A)
    (Fin.castLE h ∘ g) Subtype.val_injective ((Fin.castLE_injective h).comp g.injective)
  have hsupp : ((d.mapDomain e).support : Set (Fin A)) ⊆ Set.range (Fin.castLE h) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (Finsupp.mapDomain_support hy)
    exact ⟨_, (he ⟨x, hx⟩).symm⟩
  apply hd
  rw [← coeff_rename_mapDomain e e.injective p d, hs e,
    ← Finsupp.mapDomain_comapDomain _ (Fin.castLE_injective h) _ hsupp,
    ← coeff_killCompl (Fin.castLE_injective h), hk, coeff_zero]

theorem mainH2 : ∀ (n : ℕ) (shape : Nat.Partition n), ∃ weights : Nat.Partition n →₀ ℤ,
    ∀ A : ℕ, MvPolynomial.msymm (Fin A) ℤ shape =
      weights.sum (fun part c => MvPolynomial.C c * MvPolynomial.hsymmPart (Fin A) ℤ part) := by
  intro n la
  obtain ⟨c, hc⟩ := base n la
  refine ⟨c, fun A => ?_⟩
  simp only [← smul_eq_C_mul]
  have key : msymm (Fin (A+n)) ℤ la = c.sum fun μ a => a • hsymmPart (Fin (A+n)) ℤ μ := by
    rw [← sub_eq_zero]
    apply vanish (Nat.le_add_left n A)
    · exact (symmetricSubalgebra _ ℤ).sub_mem (msymm_isSymmetric _ _ la) <| sum_mem fun μ _ =>
        Subalgebra.smul_mem _ (show (hsymmPart _ ℤ μ).IsSymmetric from fun e => by
          simp [hsymmPart, map_multiset_prod, rename_hsymm]) _
    · exact (homogeneousSubmodule _ ℤ n).sub_mem (isHom_msymm la) <| sum_mem fun μ _ =>
        Submodule.smul_mem _ _ <| by
        have := isHom_prod (σ := Fin (A+n)) μ.parts; rwa [μ.parts_sum] at this
    · rw [map_sub, killCompl_msymm, killCompl_sum, hc, sub_self]
  rw [← killCompl_msymm (Fin.castLE_injective (A.le_add_right n)), key, killCompl_sum]

end OMAH2

theorem OMA.solution : OMA.R_arxiv_2605_20131_R1.H2 := OMAH2.mainH2
