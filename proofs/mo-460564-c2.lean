import OMAStatements.S_mo_460564_c2

open Cardinal MvPolynomial

namespace InfiniteAffine

variable {K σ : Type} [Field K] [IsAlgClosed K] [Infinite σ]

omit [IsAlgClosed K] in
private theorem origin (T : Finset (MvPolynomial σ K)) :
    zeroLocus K (Ideal.span (T : Set (MvPolynomial σ K))) ≠ {0} := by
  classical
  intro h
  rw [zeroLocus_span] at h
  obtain ⟨i, hi⟩ := (T.biUnion fun p => p.vars).exists_notMem
  let x : σ → K := fun j => if j = i then 1 else 0
  have hz : (0 : σ → K) ∈ ({0} : Set (σ → K)) := rfl
  rw [← h] at hz
  have hx : x ∈ ({0} : Set (σ → K)) := by
    rw [← h]
    intro p hp
    have he := hz p hp
    rw [aeval_eq_constantCoeff_of_vars (g := (0 : σ → K)) (p := p) (fun _ _ => rfl)] at he
    rw [aeval_eq_constantCoeff_of_vars]
    · exact he
    · intro j hj
      have hji : j ≠ i := by
        rintro rfl
        exact hi (Finset.mem_biUnion.mpr ⟨p, hp, hj⟩)
      simp [x, hji]
  have he := congrFun (Set.mem_singleton_iff.mp hx) i
  simp [x] at he

/- 若剩余域有超越元 z，则所有 (z - a)⁻¹ 线性无关，超出单项式基给出的维数上界。 -/
private theorem point (h : #σ < #K) (I : Ideal (MvPolynomial σ K)) (hI : I ≠ ⊤) :
    (zeroLocus K I).Nonempty := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  let L := MvPolynomial σ K ⧸ M
  let : Field L := Ideal.Quotient.field M
  let q : MvPolynomial σ K →ₐ[K] L := Ideal.Quotient.mkₐ K M
  have hr : Module.rank K L < #K := by
    refine lt_of_le_of_lt (q.toLinearMap.rank_le_of_surjective Ideal.Quotient.mk_surjective) ?_
    rwa [MvPolynomial.rank_eq, mk_finsupp_nat, max_eq_left (aleph0_le_mk σ)]
  have : Algebra.IsAlgebraic K L := by
    constructor
    intro z
    by_contra hz
    exact hr.not_ge (Transcendental.linearIndependent_sub_inv hz).cardinal_le_rank
  let φ : L →ₐ[K] K := IsAlgClosed.lift
  refine ⟨(φ.comp q) ∘ X, ?_⟩
  intro p hp
  rw [← aeval_unique (φ.comp q), AlgHom.comp_apply]
  have hq : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIM hp)
  rw [hq, map_zero]

/- 在素商的分式域中加入 f 的逆元，再把满足的全部多项式关系降到 K。 -/
private theorem strong (h : #σ < #K) (I : Ideal (MvPolynomial σ K)) :
    vanishingIdeal K (zeroLocus K I) = I.radical := by
  refine le_antisymm ?_ (radical_le_vanishingIdeal_zeroLocus _)
  intro f hf
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro P ⟨hIP, hP⟩
  by_contra hfp
  let A := MvPolynomial σ K ⧸ P
  let L := FractionRing A
  let q : MvPolynomial σ K →ₐ[K] L :=
    (IsScalarTower.toAlgHom K A L).comp (Ideal.Quotient.mkₐ K P)
  have hq (p) : q p = 0 ↔ p ∈ P := by
    change algebraMap A L (Ideal.Quotient.mk P p) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A L), Ideal.Quotient.eq_zero_iff_mem]
  let y : Option σ → L := fun i => Option.elim i (q f)⁻¹ (q ∘ X)
  let e : MvPolynomial (Option σ) K →ₐ[K] L := aeval y
  have er (p : MvPolynomial σ K) : e (rename some p) = q p := by
    change aeval y (rename some p) = _
    rw [aeval_rename]
    exact (DFunLike.congr_fun (aeval_unique q) p).symm
  have hc : #(Option σ) < #K := by rwa [mk_option, mk_add_one_eq]
  obtain ⟨x, hx⟩ := point hc (RingHom.ker e) (RingHom.ker_ne_top e)
  have hxI : x ∘ some ∈ zeroLocus K I := by
    intro p hp
    rw [← aeval_rename]
    apply hx
    rw [RingHom.mem_ker, er, hq]
    exact hIP hp
  have ht := hx (rename some f * X none - 1) (by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, er]
    change q f * aeval y (X none : MvPolynomial (Option σ) K) - 1 = 0
    rw [aeval_X]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (mt (hq f).mp hfp)))
  rw [map_sub, map_mul, map_one, aeval_rename, hf _ hxI, zero_mul] at ht
  exact zero_ne_one (sub_eq_zero.mp ht)

omit [IsAlgClosed K] [Infinite σ] in
private theorem compactness
    (hs : ∀ I : Ideal (MvPolynomial σ K), vanishingIdeal K (zeroLocus K I) = I.radical)
    (ι : Type) (P : ι → MvPolynomial σ K)
    (h : ∀ t : Finset ι, ∃ x : σ → K, ∀ i ∈ t, aeval x (P i) = 0) :
    ∃ x : σ → K, ∀ i, aeval x (P i) = 0 := by
  classical
  let I := Ideal.span (Set.range P)
  have hI : I ≠ ⊤ := by
    intro ht
    obtain ⟨t, htP, ht1⟩ := Submodule.mem_span_finite_of_mem_span
      ((Ideal.eq_top_iff_one I).mp ht)
    have hpre : ∀ p : ↥t, ∃ i, P i = p.val := fun p => htP p.property
    choose g hg using hpre
    obtain ⟨x, hx⟩ := h (Finset.univ.image g)
    have hx' : x ∈ zeroLocus K (Ideal.span (t : Set (MvPolynomial σ K))) := by
      rw [zeroLocus_span]
      intro p hp
      let u : ↥t := ⟨p, hp⟩
      have hu := hx (g u) (Finset.mem_image_of_mem g (Finset.mem_univ u))
      rw [hg u] at hu
      exact hu
    exact one_ne_zero ((map_one (aeval (R := K) x)).symm.trans (hx' 1 ht1))
  have hne : (zeroLocus K I).Nonempty := by
    by_contra hem
    apply hI
    rw [← Ideal.radical_eq_top, ← hs, Set.not_nonempty_iff_eq_empty.mp hem,
      vanishingIdeal_empty]
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, fun i => hx _ (Ideal.subset_span (Set.mem_range_self i))⟩

omit [Infinite σ] in
private theorem bound
    (hc : ∀ (ι : Type) (P : ι → MvPolynomial σ K),
      (∀ t : Finset ι, ∃ x : σ → K, ∀ i ∈ t, aeval x (P i) = 0) →
      ∃ x : σ → K, ∀ i, aeval x (P i) = 0) : #σ < #K := by
  classical
  by_contra! h
  have he : #(Option K) ≤ #σ := by rwa [mk_option, mk_add_one_eq]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
  let P : K → MvPolynomial σ K := fun a => (X (e none) - C a) * X (e (some a)) - 1
  have hf (t : Finset K) : ∃ x : σ → K, ∀ a ∈ t, aeval x (P a) = 0 := by
    obtain ⟨b, hb⟩ := t.exists_notMem
    let y : Option K → K := fun i => Option.elim i b (fun a => (b - a)⁻¹)
    refine ⟨Function.extend e y 0, ?_⟩
    intro a ha
    have hba : b ≠ a := fun h' => hb (h'.symm ▸ ha)
    simp only [P, map_sub, map_mul, map_one, aeval_X, aeval_C,
      Algebra.algebraMap_self_apply, e.injective.extend_apply]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (sub_ne_zero.mpr hba))
  obtain ⟨x, hx⟩ := hc K P hf
  have hbad := hx (x (e none))
  simp [P] at hbad

/- 给定末层一点，沿过渡映射逐层计算，解出任意有限段。 -/
omit [IsAlgClosed K] [Infinite σ] in
private theorem segment (I : ℕ → Ideal (MvPolynomial σ K)) (F : ℕ → σ → MvPolynomial σ K)
    (hm : ∀ n, ∀ y ∈ zeroLocus K (I (n + 1)),
      (fun i => aeval y (F n i)) ∈ zeroLocus K (I n))
    (N : ℕ) (y : σ → K) (hy : y ∈ zeroLocus K (I N)) :
    ∃ x : ℕ → σ → K, x N = y ∧ ∀ n < N, x n ∈ zeroLocus K (I n) ∧
      ∀ i, x n i = aeval (x (n + 1)) (F n i) := by
  induction N generalizing y with
  | zero => exact ⟨fun _ => y, rfl, by simp⟩
  | succ N ih =>
    obtain ⟨x, hx, he⟩ := ih _ (hm N y hy)
    refine ⟨fun j => if j = N + 1 then y else x j, if_pos rfl, ?_⟩
    intro n hn
    simp only [if_neg (ne_of_lt hn)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | rfl
    · simpa only [if_neg (show n + 1 ≠ N + 1 by omega)] using he n h
    · simp only [hx]
      exact ⟨hm _ _ hy, fun _ => rfl⟩

private theorem tower (h : #σ < #K)
    (I : ℕ → Ideal (MvPolynomial σ K)) (F : ℕ → σ → MvPolynomial σ K)
    (hne : ∀ n, (zeroLocus K (I n)).Nonempty)
    (hm : ∀ n, ∀ y ∈ zeroLocus K (I (n + 1)),
      (fun i => aeval y (F n i)) ∈ zeroLocus K (I n)) :
    ∃ x : ℕ → σ → K, ∀ n, x n ∈ zeroLocus K (I n) ∧
      ∀ i, x n i = aeval (x (n + 1)) (F n i) := by
  classical
  have hc : #(ℕ × σ) < #K := by
    simpa only [mk_prod, lift_id, mk_nat, aleph0_mul_mk_eq] using h
  let D := Σ n : ℕ, (↥(I n) ⊕ σ)
  let P : D → MvPolynomial (ℕ × σ) K := fun d =>
    Sum.elim (fun p : ↥(I d.1) => rename (Prod.mk d.1) p.val)
      (fun i => X (d.1, i) - rename (Prod.mk (d.1 + 1)) (F d.1 i)) d.2
  have ht (t : Finset D) : ∃ z : ℕ × σ → K, ∀ d ∈ t, aeval z (P d) = 0 := by
    let N := t.sup fun d => d.1
    obtain ⟨y, hy⟩ := hne (N + 1)
    obtain ⟨x, _, hx⟩ := segment I F hm (N + 1) y hy
    refine ⟨Function.uncurry x, ?_⟩
    intro d hd
    have hn : d.1 < N + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := fun d : D => d.1) hd)
    obtain ⟨hz, he⟩ := hx d.1 hn
    rcases d with ⟨n, p | i⟩
    · change aeval (Function.uncurry x) (rename (Prod.mk n) p.val) = 0
      rw [aeval_rename]
      exact hz _ p.property
    · change aeval (Function.uncurry x) (X (n, i) - rename (Prod.mk (n + 1)) (F n i)) = 0
      rw [map_sub, aeval_X, aeval_rename, sub_eq_zero]
      exact he i
  obtain ⟨z, hz⟩ := compactness (strong hc) D P ht
  refine ⟨fun n => z ∘ Prod.mk n, fun n => ⟨?_, ?_⟩⟩
  · intro p hp
    rw [← aeval_rename]
    exact hz ⟨n, .inl ⟨p, hp⟩⟩
  · intro i
    have he := hz ⟨n, .inr i⟩
    change aeval z (X (n, i) - rename (Prod.mk (n + 1)) (F n i)) = 0 at he
    rw [map_sub, aeval_X, aeval_rename, sub_eq_zero] at he
    exact he

end InfiniteAffine

open InfiniteAffine

theorem OMA.solution : type_of% @OMA.S_mo_460564_c2.main := by
  intro K σ _ _ _
  exact ⟨origin, ⟨fun hs => bound (compactness hs), strong⟩,
    ⟨bound, fun h => compactness (strong h)⟩, tower⟩
