import OMAStatements.S_mo_20106_c2

open MvPolynomial OMA.S_mo_20106_c2

namespace DiagonalCalculation

noncomputable section

variable {p k n : ℕ} [Fact p.Prime]

/- 群轨道多项式说明每个变量都在不变量环上整。
再用 Artin–Tate 引理得到有限生成性。 -/
private theorem finiteInvariants {G : Type} [Group G] [Finite G]
    (ρ : G → Pol p k n →ₐ[ZMod p] Pol p k n)
    (one : ∀ f, ρ 1 f = f) (mul : ∀ g h f, ρ (g * h) f = ρ g (ρ h f)) :
    (invariants ρ).FG := by
  let action : MulSemiringAction G (Pol p k n) := {
    smul := fun g f => ρ g f
    one_smul := one
    mul_smul := mul
    smul_zero g := map_zero (ρ g)
    smul_add g := map_add (ρ g)
    smul_one g := map_one (ρ g)
    smul_mul g := map_mul (ρ g) }
  let A := invariants ρ
  let _ : Algebra.IsInvariant A (Pol p k n) G :=
    ⟨fun f hf => ⟨⟨f, hf⟩, rfl⟩⟩
  let _ := Algebra.IsInvariant.isIntegral A (Pol p k n) G
  let _ := Algebra.FiniteType.of_restrictScalars_finiteType (ZMod p) A (Pol p k n)
  have hfin : Module.Finite A (Pol p k n) := Algebra.IsIntegral.finite
  exact A.fg_top.mp (fg_of_fg_of_fg (ZMod p) A (Pol p k n)
    (inferInstance : Algebra.FiniteType (ZMod p) (Pol p k n)).out
    hfin.1 Subtype.val_injective)

private theorem finitePerm (p k n : ℕ) [Fact p.Prime] :
    (invariants (permSub (n := n) p k)).FG := by
  apply finiteInvariants
  · intro f
    change rename id f = f
    rw [rename_id]
    rfl
  · intro g h f
    unfold permSub
    rw [rename_rename]
    rfl

private theorem finiteMatrix (p k n : ℕ) [Fact p.Prime] :
    (invariants (matrixSub (p := p) (n := n) k)).FG := by
  apply finiteInvariants
  · have h : matrixSub k (1 : MatGroup p n) = AlgHom.id (ZMod p) (Pol p k n) := by
      apply MvPolynomial.algHom_ext
      intro x
      simp [matrixSub, Matrix.one_apply, ite_mul]
    intro f
    rw [h]
    rfl
  · intro g h
    suffices he : matrixSub k (g * h) = (matrixSub k g).comp (matrixSub k h) by
      intro f
      rw [he]
      rfl
    apply MvPolynomial.algHom_ext
    intro x
    simp only [AlgHom.comp_apply, matrixSub, aeval_X, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.mul_apply, map_sum, map_mul, aeval_C, MvPolynomial.algebraMap_eq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

variable {A : Subalgebra (ZMod p) (Pol p k n)}
  {s t : Finset (Exps k n)} {v : Exps k n → Pol p k n}

private theorem stabilize (hg : A.FG) :
    ∃ s₀ : Finset (Exps k n), ∀ {s t : Finset (Exps k n)} {v : Exps k n → Pol p k n},
      Table A s t v → s₀ ⊆ s → Algebra.adjoin (ZMod p) (v '' (↑t : Set (Exps k n))) = A := by
  classical
  obtain ⟨u, hu⟩ := hg
  refine ⟨u.biUnion MvPolynomial.support, ?_⟩
  intro s t v ht hs
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i, hi, rfl⟩
    exact ht.1 i hi
  · rw [← hu]
    apply Algebra.adjoin_le
    intro f hf
    have hmem : f ∈ A := by
      rw [← hu]
      exact Algebra.subset_adjoin hf
    have hsup : f.support ⊆ s :=
      fun d hd => hs (Finset.mem_biUnion.mpr ⟨f, hf, hd⟩)
    rw [(ht.2.2.1 f hsup).mp hmem]
    apply sum_mem
    intro i hi
    apply Subalgebra.smul_mem
    exact Algebra.subset_adjoin ⟨i, hi, rfl⟩

private theorem makeTable
    (hmem : ∀ i ∈ t, v i ∈ A)
    (hcoeff : ∀ i ∈ t, ∀ j ∈ t, coeff j (v i) = if i = j then 1 else 0)
    (hexp : ∀ f : Pol p k n, f.support ⊆ s → f ∈ A →
      f = ∑ i ∈ t, coeff i f • v i) :
    Table A s t v := by
  refine ⟨hmem, hcoeff, ?_, ?_⟩
  · intro f hf
    refine ⟨hexp f hf, fun h => ?_⟩
    rw [h]
    exact sum_mem fun i hi => A.smul_mem (hmem i hi) _
  · intro f g hf hg hs
    simpa only [MvPolynomial.coeff_mul] using hexp (f * g) hs (A.mul_mem hf hg)


/- 即使特征整除 n!，不同的轨道仍然不交。 -/
private def move (g : Equiv.Perm (Fin n)) (d : Exps k n) : Exps k n :=
  Finsupp.mapDomain (fun x : Vars k n => (x.1, g x.2)) d

private theorem move_one (d : Exps k n) : move 1 d = d := by
  change Finsupp.mapDomain id d = d
  exact Finsupp.mapDomain_id

private theorem move_mul (g h : Equiv.Perm (Fin n)) (d : Exps k n) :
    move g (move h d) = move (g * h) d := by
  unfold move
  rw [← Finsupp.mapDomain_comp]
  rfl

private theorem orbit_move (g : Equiv.Perm (Fin n)) (d : Exps k n) :
    orbit (move g d) = orbit d := by
  ext e
  change e ∈ Finset.univ.image (fun h => move h (move g d)) ↔
    e ∈ Finset.univ.image (fun h => move h d)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, move_mul]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h * g⁻¹, by rw [inv_mul_cancel_right]⟩

private theorem mem_orbit_iff (d e : Exps k n) :
    e ∈ orbit d ↔ orbit d = orbit e := by
  constructor
  · intro he
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp he
    exact (orbit_move g d).symm
  · intro h
    rw [h]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, move_one e⟩

private theorem coeff_orbit (p : ℕ) (d e : Exps k n) :
    coeff e (orbitSum p d) = if orbit d = orbit e then 1 else 0 := by
  simp only [orbitSum, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_orbit_iff]

omit [Fact p.Prime] in
private theorem coeff_perm (g : Equiv.Perm (Fin n)) (f : Pol p k n) (d : Exps k n) :
    coeff (move g d) (permSub p k g f) = coeff d f := by
  apply MvPolynomial.coeff_rename_mapDomain
  exact (Equiv.prodCongr (Equiv.refl (Fin k)) g).injective

private theorem orbit_fixed (p : ℕ) [Fact p.Prime] (d : Exps k n) :
    orbitSum p d ∈ invariants (permSub p k) := by
  intro g
  ext e
  have he : move g (move g⁻¹ e) = e := by rw [move_mul, mul_inv_cancel, move_one]
  have h := coeff_perm g (orbitSum p d) (move g⁻¹ e)
  rw [he, coeff_orbit, orbit_move] at h
  rw [h, coeff_orbit]

private theorem permTable (p : ℕ) [Fact p.Prime] (hi : Set.InjOn orbit (↑t : Set (Exps k n)))
    (hc : t.image orbit = s.image orbit) :
    Table (invariants (permSub p k)) s t (orbitSum p) := by
  apply makeTable (fun i _ => orbit_fixed p i)
  · intro i hit j hjt
    simp only [coeff_orbit, hi.eq_iff hit hjt]
  intro f hs hf
  ext e
  rw [coeff_sum]
  by_cases he : orbit e ∈ t.image orbit
  · obtain ⟨i, hit, h⟩ := Finset.mem_image.mp he
    rw [Finset.sum_eq_single_of_mem i hit, coeff_smul, coeff_orbit, if_pos h, smul_eq_mul, mul_one]
    · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp ((mem_orbit_iff i e).mpr h)
      have hh := coeff_perm g f i
      rw [show permSub p k g f = f from hf g] at hh
      exact hh
    · intro j hj hji
      have hne : orbit j ≠ orbit e := fun h' => hji (hi hj hit (h'.trans h.symm))
      rw [coeff_smul, coeff_orbit, if_neg hne, smul_zero]
  · have he' : e ∉ f.support := by
      intro h
      apply he
      rw [hc]
      exact Finset.mem_image_of_mem orbit (hs h)
    rw [notMem_support_iff.mp he']
    symm
    apply Finset.sum_eq_zero
    intro i hit
    have hne : orbit i ≠ orbit e := fun h => he (Finset.mem_image.mpr ⟨i, hit, h⟩)
    rw [coeff_smul, coeff_orbit, if_neg hne, smul_zero]


/- 同时记录所有矩阵代换的差，无需对群取平均。 -/
private def diff (p k n : ℕ) [Fact p.Prime] :
    Pol p k n →ₗ[ZMod p] (MatGroup p n → Pol p k n) :=
  LinearMap.pi fun g => (matrixSub k g).toLinearMap - LinearMap.id

private theorem fixed_iff (f : Pol p k n) :
    f ∈ invariants (matrixSub k) ↔ diff p k n f = 0 := by
  change (∀ g : MatGroup p n, matrixSub k g f = f) ↔
    (fun g : MatGroup p n => matrixSub k g f - f) = 0
  rw [funext_iff]
  simp only [Pi.zero_apply, sub_eq_zero]

private theorem pivotsExist (p : ℕ) [Fact p.Prime] (s : Finset (Exps k n)) :
    ∃ (b : Finset (Exps k n)) (c : Exps k n → Exps k n → ZMod p), Pivots s b c := by
  classical
  obtain ⟨u, hus, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod p) (column (k := k) (n := n) p))
    (Set.empty_subset (↑s : Set (Exps k n)))
  let b := (s.finite_toSet.subset hus).toFinset
  have hb : (↑b : Set (Exps k n)) = u := Set.Finite.coe_toFinset _
  rw [← hb] at hus hspan hli
  have hc : ∀ i : Exps k n, ∃ a : Exps k n → ZMod p,
      i ∈ s → ∑ j ∈ b, a j • column p j = column p i := by
    intro i
    by_cases h : i ∈ s
    · obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (ZMod p)).mp
        (hspan (Set.mem_image_of_mem _ h))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose c h using hc
  exact ⟨b, c, hus, hli, h⟩


variable {b : Finset (Exps k n)} {c : Exps k n → Exps k n → ZMod p}

private theorem reduced_fixed (h : Pivots s b c) (i : Exps k n) (hi : i ∈ s) :
    reducedMonomial b c i ∈ invariants (matrixSub k) := by
  rw [fixed_iff, reducedMonomial, map_sub, map_sum, sub_eq_zero]
  simp only [map_smul]
  exact (h.2.2 i hi).symm

private theorem reduced_coeff (i j : Exps k n) (hj : j ∉ b) :
    coeff j (reducedMonomial b c i) = if i = j then 1 else 0 := by
  rw [reducedMonomial, coeff_sub, coeff_monomial, coeff_sum]
  have hz : ∑ l ∈ b, coeff j (c i l • monomial l (1 : ZMod p)) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hn : l ≠ j := fun e => hj (e ▸ hl)
    rw [coeff_smul, coeff_monomial, if_neg hn, smul_zero]
  rw [hz, sub_zero]

private theorem pivot_vanish (h : Pivots s b c) (f : Pol p k n)
    (hf : f ∈ invariants (matrixSub k)) (hb : f.support ⊆ b) : f = 0 := by
  have hs : (∑ i ∈ b, coeff i f • monomial i 1) = f := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
    refine Eq.trans (Finset.sum_subset hb ?_).symm (support_sum_monomial_coeff f)
    intro i _ hi
    rw [notMem_support_iff.mp hi, map_zero]
  have hz : ∑ i ∈ b, coeff i f • column p i = 0 := by
    have he := congrArg (diff p k n) hs
    rw [map_sum, (fixed_iff f).mp hf] at he
    simp only [map_smul] at he
    exact he
  have hc := linearIndepOn_finset_iff.mp h.2.1 (fun i => coeff i f) hz
  exact hs.symm.trans (Finset.sum_eq_zero fun i hi => by rw [hc i hi, zero_smul])


private theorem matrixTable (h : Pivots s b c) :
    Table (invariants (matrixSub k)) s (s \ b) (reducedMonomial b c) := by
  have hmem : ∀ i ∈ s \ b, reducedMonomial b c i ∈ invariants (matrixSub k) :=
    fun i hi => reduced_fixed h i (Finset.mem_sdiff.mp hi).1
  apply makeTable hmem
  · exact fun i _ j hj => reduced_coeff i j (Finset.mem_sdiff.mp hj).2
  intro f hs hf
  apply sub_eq_zero.mp
  apply pivot_vanish h
  · apply Subalgebra.sub_mem _ hf
    exact sum_mem fun i hi => Subalgebra.smul_mem _ (hmem i hi) _
  intro j hj
  by_contra hjb
  apply (notMem_support_iff.mpr ?_) hj
  rw [coeff_sub, coeff_sum]
  simp only [coeff_smul, reduced_coeff (c := c) _ j hjb, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  by_cases hjs : j ∈ s
  · rw [if_pos (Finset.mem_sdiff.mpr ⟨hjs, hjb⟩), sub_self]
  · have hz := notMem_support_iff.mp (show j ∉ f.support from fun he => hjs (hs he))
    rw [hz, if_neg (show j ∉ s \ b from fun he => hjs (Finset.mem_sdiff.mp he).1), sub_zero]

end

end DiagonalCalculation

open DiagonalCalculation

theorem OMA.solution : type_of% @OMA.S_mo_20106_c2.main := by
  intro p hp k n
  constructor
  · obtain ⟨s₀, h₀⟩ := stabilize (finitePerm p k n)
    refine ⟨s₀, fun s => ?_⟩
    have hsur : Set.SurjOn orbit (↑s : Set (Exps k n)) (↑(s.image orbit) : Set _) := by
      intro o ho
      exact Finset.mem_image.mp ho
    obtain ⟨t, ht, hi, hc⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsur
    have htab := permTable p hi hc
    exact ⟨t, ht, hi, hc, htab, h₀ htab⟩
  · obtain ⟨s₀, h₀⟩ := stabilize (finiteMatrix p k n)
    refine ⟨s₀, fun s => ?_⟩
    obtain ⟨b, c, h⟩ := pivotsExist p s
    have htab := matrixTable h
    exact ⟨b, c, h, htab, h₀ htab⟩
