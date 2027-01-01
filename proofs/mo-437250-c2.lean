import OMAStatements.S_mo_437250_c2

open Filter
namespace Moore
variable {s : ℕ} (F : Type) [Field F] [Fintype F]
    {C : Type} [Field C] [Algebra F C] [IsAlgClosure F C]

omit [Fintype F] in
private theorem small (x : Fin s → C) :
    ∃ E : IntermediateField F C, FiniteDimensional F E ∧
      ∃ y : Fin s → E, ∀ i, (y i : C) = x i := by
  let E := IntermediateField.adjoin F (Set.range x)
  refine ⟨E, IntermediateField.finiteDimensional_adjoin fun z _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral,
    fun i => ⟨x i, IntermediateField.subset_adjoin F _ (Set.mem_range_self i)⟩, fun _ => rfl⟩

private theorem point (A : Type) [CommRing A] [Nontrivial A] [Algebra C A]
    [Algebra.FiniteType C A] [IsAlgClosed C] : Nonempty (A →ₐ[C] C) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing C (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[C] C).comp (Ideal.Quotient.mkₐ C m)⟩

variable (p f : ℕ) [Fact p.Prime] [CharP C p]

private theorem repeatValue {D : Type} [Finite D] {P : ℕ → Prop}
    (h : ∃ᶠ n in atTop, P n) (g : ℕ → D) :
    ∃ d, ∃ᶠ n in atTop, P n ∧ g n = d := by
  have t : ∃ᶠ n in atTop, ∃ d ∈ (Set.univ : Set D), P n ∧ g n = d :=
    h.mono fun n hn => ⟨g n, Set.mem_univ _, hn, rfl⟩
  obtain ⟨d, _, hd⟩ := (frequently_exists_finite (Set.finite_univ)).mp t
  exact ⟨d, hd⟩

include F in
private theorem specialize {A : Type} [CommRing A] [IsDomain A] [Algebra C A]
    [IsNoetherianRing A] [CharP A p] (hf : 0 < f)
    (φ : A →ₐ[C] C) (w b : Fin s → A) (a : Fin s → C) (L : A →ₗ[C] C)
    (h : ∃ᶠ n in atTop, (∑ i, b i * w i ^ (p ^ (f*n))) = 0 ∧
      ∀ i, a i ^ (p ^ (f*n)) = L (b i)) :
    ∑ i, a i * φ (w i) = 0 := by
  obtain ⟨E, hE, x, hx⟩ := small F (fun i => φ (w i))
  have : Finite E := Module.finite_of_finite F
  obtain ⟨y, hy⟩ := repeatValue h (fun n i => x i ^ (p ^ (f*n)))
  have eqn (n : ℕ) (hn : (fun i => x i ^ (p ^ (f*n))) = y) (i : Fin s) :
      (y i : C) = φ (w i) ^ (p ^ (f*n)) := by
    rw [← hn]
    simp [hx]
  -- 特化后的幂向量在无穷多个指数上恒为 y，故同一个和落在核的每次幂中。
  let I := RingHom.ker φ
  have hz : ∑ i, algebraMap C A (y i : C) * b i = 0 := by
    apply Ideal.mem_bot.mp
    rw [← Ideal.iInf_pow_eq_bot_of_isDomain I (RingHom.ker_ne_top φ), Ideal.mem_iInf]
    intro k
    obtain ⟨n, ⟨⟨hb, _⟩, hn⟩, hk⟩ := (hy.and_eventually (eventually_ge_atTop k)).exists
    rw [← sub_zero (∑ i, _), ← hb, ← Finset.sum_sub_distrib]
    apply Ideal.sum_mem
    intro i _
    rw [eqn n hn i, map_pow, mul_comm (b i), ← sub_mul, ← sub_pow_char_pow]
    apply Ideal.mul_mem_right
    apply Ideal.pow_le_pow_right (show k ≤ p ^ (f*n) from
      (hk.trans (Nat.le_mul_of_pos_left n hf)).trans (Nat.lt_pow_self
        (Fact.out : p.Prime).one_lt).le)
    apply Ideal.pow_mem_pow
    rw [RingHom.mem_ker, map_sub, φ.commutes, Algebra.algebraMap_self_apply, sub_self]
  obtain ⟨n, ⟨_, ha⟩, hn⟩ := hy.exists
  apply (iterateFrobenius C p (f*n)).injective
  rw [map_zero, map_sum]
  have ht := congrArg L hz
  rw [map_zero, map_sum] at ht
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
  rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, ha, ← eqn n hn i,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

include F in
private theorem descend {K : Type} [Field K] [Algebra C K] [CharP K p]
    (hf : 0 < f) (w b : Fin s → K) (a : Fin s → C) (L : K →ₗ[C] C)
    (h : ∃ᶠ n in atTop, (∑ i, b i * w i ^ (p ^ (f*n))) = 0 ∧
      ∀ i, a i ^ (p ^ (f*n)) = L (b i)) :
    ∑ i, algebraMap C K (a i) * w i = 0 := by
  classical
  by_contra hne
  let z := ∑ i, algebraMap C K (a i) * w i
  -- 加入 z 的逆元，保证特化不会把非零的 z 送到零。
  let S := insert z⁻¹ (Set.range w ∪ Set.range b)
  let A := Algebra.adjoin C S
  have : Algebra.FiniteType C A := A.fg_iff_finiteType.mp
    (Subalgebra.fg_def.mpr ⟨S, ((Set.finite_range w).union (Set.finite_range b)).insert _, rfl⟩)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing C A
  have : CharP A p := charP_of_injective_ringHom (algebraMap C A).injective p
  let W : Fin s → A := fun i => ⟨w i, Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Or.inl (Set.mem_range_self i)))⟩
  let B : Fin s → A := fun i => ⟨b i, Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Or.inr (Set.mem_range_self i)))⟩
  let u : A := ⟨z⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed F
  obtain ⟨φ⟩ := point (C := C) A
  have inj : Function.Injective A.val := fun _ _ hxy => Subtype.ext hxy
  have hv := specialize F p f hf φ W B a (L.comp A.val.toLinearMap) (h.mono fun n hn => by
    refine ⟨inj ?_, hn.2⟩
    simpa only [map_sum, map_mul, map_pow, map_zero] using
      (show ∑ i, A.val (B i) * A.val (W i) ^ (p ^ (f*n)) = 0 from hn.1))
  have hu : (∑ i, algebraMap C A (a i) * W i) * u = 1 := by
    apply inj
    simp only [map_mul, map_sum, AlgHom.commutes, map_one]
    exact mul_inv_cancel₀ (show z ≠ 0 from hne)
  apply zero_ne_one (α := C)
  simpa only [map_mul, map_sum, AlgHom.commutes, Algebra.algebraMap_self_apply, hv, zero_mul, map_one] using congrArg φ hu

end Moore

open Moore in
theorem OMA.solution : type_of% @OMA.S_mo_437250_c2.main := by
  intro p f hp hf F C K _ _ _ _ _ _ _ _ _ _ _ s w b hb h
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra! hz
    exact hb (funext hz)
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero C hj
  obtain ⟨E, hE, x, hx⟩ := small F (fun i => L (b i))
  have : Finite E := Module.finite_of_finite F
  have : CharP E p := charP_of_injective_ringHom (algebraMap F E).injective p
  -- 在有限域 E 中逐项取 Frobenius 逆像，再固定一个反复出现的向量。
  choose g hg using fun (n : ℕ) (i : Fin s) =>
    Finite.surjective_of_injective (iterateFrobenius E p (f*n)).injective (x i)
  have ht : ∃ᶠ n in atTop, ∑ i, b i * w i ^ (p ^ (f*n)) = 0 := by
    simp only [pow_mul]
    exact Nat.frequently_atTop_iff_infinite.mpr h
  obtain ⟨a, ha⟩ := repeatValue ht g
  have he (n : ℕ) (hn : g n = a) (i : Fin s) :
      (a i : C) ^ (p ^ (f*n)) = L (b i) := by
    rw [← hn, ← hx i]
    exact_mod_cast (show g n i ^ (p ^ (f*n)) = x i from hg n i)
  refine ⟨E, hE, a, ?_, descend F p f hf w b (fun i => (a i : C)) L
    (ha.mono fun n hn => ⟨hn.1, he n hn.2⟩)⟩
  obtain ⟨n, _, hn⟩ := ha.exists
  intro hz
  apply hL
  rw [← he n hn j, hz]
  simp [Nat.ne_of_gt (Fact.out : p.Prime).pos]
