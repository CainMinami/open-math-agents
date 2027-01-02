import OMAStatements.S_mo_177243

section

open OMA.S_mo_177243
open scoped TensorProduct Pointwise
open MonoidAlgebra

namespace OMA.P_mo_177243

variable (k : Type*) [Field k]

lemma incl_single (u : BaseMonoid) (r : k) :
    baseIncl k (single u r) = single (baseMonomial u) r :=
  mapDomain_single

lemma word_single (w : List (Fin 3)) :
    wordProduct k w = single (normalWord w) 1 := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [wordProduct, normalWord, ih, single_mul_single]; rfl

noncomputable def qi (b : Bool) : OreRing k →ₗ[k] Induced k b :=
  ((TensorProduct.mk (BaseRing k) (BaseQuotient k b) (OreRing k))
    (Ideal.Quotient.mk (coordinateIdeal k b) 1)).restrictScalars k

lemma qi_zero (b : Bool) (a : OreRing k) :
    qi k b a = 0 ↔ ∃ z : OreRing k, baseIncl k (coordinate k b) * z = a := by
  change (Ideal.Quotient.mk _ 1 ⊗ₜ[BaseRing k] a) = 0 ↔ _
  rw [← (TensorProduct.quotTensorEquivQuotSMul (OreRing k) (coordinateIdeal k b)).map_eq_zero_iff,
    TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, Submodule.Quotient.mk_eq_zero,
    coordinateIdeal, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp; rfl

lemma qi_coeff (b : Bool) (e : Exponents) (he : visible b e)
    (a : OreRing k) (ha : qi k b a = 0) : a.coeff e = 0 := by
  obtain ⟨z,rfl⟩ := (qi_zero k b a).mp ha
  rw [coordinate, incl_single]
  apply coeff_single_mul_of_forall_mul_ne
  rintro d rfl
  cases b <;> change 1 + _ = 0 at he <;> omega

lemma qi_kill (e : Exponents) (he : ¬e.x = 0) : qi k true (single e 1) = 0 := by
  refine (qi_zero k true _).mpr ⟨single ⟨e.x-1,e.y,e.t⟩ 1, ?_⟩
  rw [coordinate, incl_single, single_mul_single, mul_one]
  congr 1
  change normalProduct ⟨1,0,0⟩ _ = _
  cases e; simp [normalProduct] at *; omega

lemma family_li {M V I : Type*} [AddCommGroup V] [Module k V] [Fintype I]
    (q : MonoidAlgebra k M →ₗ[k] V) (f : I → M) (hf : Function.Injective f)
    (h : ∀ i a, q a = 0 → a.coeff (f i) = 0) :
    LinearIndependent k (fun i => q (single (f i) 1)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have := h i (∑ j, c j • single (f j) 1) (by simpa only [map_sum, map_smul] using hc)
  simp [smul_single] at this
  simpa [Finsupp.single_apply, hf.eq_iff] using this

def bidx (b : Bool) (i : ℕ) : BaseMonoid :=
  Multiplicative.ofAdd (if b then (0,i) else (i,0))

lemma base_eq (b : Bool) (n : ℕ) : baseGrowth k b n = n+1 := by
  have hf : LinearIndependent k fun i : Fin (n+1) =>
      (Ideal.Quotient.mkₐ k (coordinateIdeal k b)).toLinearMap (single (bidx b i) 1) := by
    refine family_li k _ _ (fun i j h => Fin.ext (by cases b <;> simpa [bidx] using h)) fun i a ha => ?_
    obtain ⟨z,rfl⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp ha
    apply coeff_single_mul_of_forall_mul_ne
    intro d hd
    have : visible b (baseMonomial (coordinateMonomial b * d)) := by rw [hd]; cases b <;> rfl
    cases b <;> change 1 + _ = 0 at this <;> omega
  refine (congrArg (fun S : Submodule k (BaseQuotient k b) => Module.finrank k S)
    (le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_))).trans
      ((finrank_span_eq_card hf).trans (Fintype.card_fin _))
  · rintro _ ⟨u,hu : u.toAdd.1 + u.toAdd.2 ≤ n,rfl⟩
    by_cases hv : visible b (baseMonomial u)
    · refine Submodule.subset_span ⟨⟨_, Nat.lt_succ_of_le hu⟩,
        congrArg (fun u => Ideal.Quotient.mk (coordinateIdeal k b) (single u 1)) ?_⟩
      apply Multiplicative.toAdd.injective
      cases b
      exacts [Prod.ext (Nat.add_eq_left.mpr hv) hv.symm, Prod.ext hv.symm (Nat.add_eq_right.mpr hv)]
    · have : Ideal.Quotient.mk (coordinateIdeal k b) (single u 1) = 0 := by
        apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
        refine ⟨single (Multiplicative.ofAdd (u.toAdd - (coordinateMonomial b).toAdd)) 1, ?_⟩
        rw [coordinate, single_mul_single, mul_one]
        congr 1
        apply Multiplicative.toAdd.injective
        refine (add_tsub_cancel_of_le ?_).symm
        cases b
        exacts [⟨zero_le, Nat.pos_of_ne_zero hv⟩, ⟨Nat.pos_of_ne_zero hv, zero_le⟩]
      simp [this]
  · rintro _ ⟨i,rfl⟩
    exact ⟨bidx b i, by cases b <;> simpa [bidx] using i.is_le, rfl⟩

lemma word_bounds (w : List (Fin 3)) :
    (normalWord w).y ≤ w.length ∧ (normalWord w).t ≤ w.length := by
  induction w with
  | nil => simp [normalWord, identity]
  | cons g w ih =>
    fin_cases g <;> simp [normalWord, normalProduct, letter] at * <;> omega

lemma word_rectangle (a t : ℕ) :
    normalWord (List.replicate a 1 ++ List.replicate t 2) = ⟨0,a,t⟩ := by
  induction a <;> [induction t; skip] <;>
    simp_all [List.replicate_succ, normalWord, normalProduct, letter, identity] <;> omega

lemma word_binary (n x : ℕ) (hx : x < 2^n) :
    ∃ w : List (Fin 3), w.length ≤ 2*n ∧ normalWord w = ⟨x,0,n⟩ := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih (x/2) (by rw [pow_succ] at hx; omega)
    by_cases h : x % 2 = 0
    · exact ⟨2::w, by simp; omega, by simp [normalWord, normalProduct, letter, he]; omega⟩
    · exact ⟨0::2::w, by simp; omega, by simp [normalWord, normalProduct, letter, he]; omega⟩

lemma upper_true (n : ℕ) : inducedGrowth k true n ≤ (n+1)^2 := by
  let f (i : Fin (n+1) × Fin (n+1)) := qi k true (single ⟨0,i.1,i.2⟩ 1)
  have := FiniteDimensional.span_of_finite k (Set.finite_range f)
  refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans
    ((finrank_range_le_card f).trans (by simp [sq]))
  rintro _ ⟨w,hw : w.length ≤ n,rfl⟩
  change qi k true (wordProduct k w) ∈ _
  rw [word_single]
  by_cases he : (normalWord w).x = 0
  · have := word_bounds w
    refine Submodule.subset_span ⟨(⟨(normalWord w).y, by omega⟩,⟨(normalWord w).t, by omega⟩), ?_⟩
    simp only [f, ← he]
  · simp [qi_kill k _ he]

lemma lower (b : Bool) (n : ℕ) {I : Type} [Fintype I] (f : I → Exponents) (hf : Function.Injective f)
    (hv : ∀ i, visible b (f i)) (hw : ∀ i, ∃ w : List (Fin 3), w.length ≤ n ∧ normalWord w = f i) :
    Fintype.card I ≤ inducedGrowth k b n := by
  have := FiniteDimensional.span_of_finite k
    ((List.finite_length_le (Fin 3) n).image fun w =>
      Ideal.Quotient.mk (coordinateIdeal k b) 1 ⊗ₜ[BaseRing k] wordProduct k w)
  rw [← finrank_span_eq_card (family_li k (qi k b) f hf fun i => qi_coeff k b _ (hv i))]
  refine Submodule.finrank_mono (Submodule.span_mono (Set.range_subset_iff.mpr fun i => ?_))
  obtain ⟨w,hw,he⟩ := hw i
  exact ⟨w, hw, show qi k b (wordProduct k w) = _ by rw [word_single, he]⟩

end OMA.P_mo_177243

open OMA.P_mo_177243

theorem OMA.solution : type_of% @OMA.S_mo_177243.main := by
  intro k _
  refine ⟨⟨mapDomain_injective fun a b h => Multiplicative.toAdd.injective
      (Prod.ext (congrArg Exponents.x h) (congrArg Exponents.y h)),
    mapDomain_injective fun a b h => Multiplicative.toAdd.injective (Prod.ext
      (Nat.eq_of_mul_eq_mul_left two_pos (congrArg (fun u : BaseMonoid => u.toAdd.1) h :))
      (congrArg (fun u : BaseMonoid => u.toAdd.2) h :)), fun r => ?_, ?_⟩,
    fun n => ⟨base_eq k true n, base_eq k false n⟩, upper_true k, fun n => ?_, fun n => ?_⟩
  · induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [mul_add, add_mul, ha, hb]
    | single u c =>
      simp only [oreVariable, incl_single, twist, mapDomainRingHom_apply, mapDomain_single,
        single_mul_single, mul_one, one_mul]
      congr 1
      change normalProduct ⟨0,0,1⟩ ⟨u.toAdd.1,u.toAdd.2,0⟩ = normalProduct ⟨2*u.toAdd.1,u.toAdd.2,0⟩ ⟨0,0,1⟩
      simp [normalProduct]
  · have h (u : BaseMonoid) (n : ℕ) :
        baseMonomial u * (letter 2)^n = ⟨u.toAdd.1,u.toAdd.2,n⟩ := by
      induction n with
      | zero => simp; rfl
      | succ n ih => rw [pow_succ, ← mul_assoc, ih]; change normalProduct _ _ = _; simp [normalProduct, letter]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun e => (Multiplicative.ofAdd (e.x,e.y),e.t), fun p => by simp [h], fun e => h _ _⟩
  · have := lower k true (2*n) (fun i : Fin (n+1) × Fin (n+1) => ⟨0,i.1,i.2⟩)
      (fun a b h => Prod.ext (Fin.ext (congrArg Exponents.y h)) (Fin.ext (congrArg Exponents.t h)))
      (fun _ => rfl) (fun i => ⟨_, by simp; omega, word_rectangle i.1 i.2⟩)
    simpa [sq] using this
  · simpa using lower k false (2*n) (fun i : Fin (2^n) => ⟨i,0,n⟩)
      (fun a b h => Fin.ext (congrArg Exponents.x h)) (fun _ => rfl) (fun i => word_binary n i i.2)

end
