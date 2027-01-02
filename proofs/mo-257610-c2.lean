import OMAStatements.S_mo_257610_c2
open MvPolynomial OMA.S_mo_257610_c2
noncomputable section
variable {l : ℕ}

private theorem fixed (g : Torus l) (v : LieT l) : adjoint g v = v := by
  funext i
  change (g i : ℂ) * v i * (↑((g i)⁻¹) : ℂ) = v i
  rw [mul_comm _ (v i), mul_assoc, Units.mul_inv, mul_one]

private def coords (i : Fin l) : cartan l :=
  ⟨fun v => v i, Algebra.subset_adjoin ⟨LinearMap.proj i, rfl⟩,
    fun g v => by rw [fixed]⟩

private def phi (l : ℕ) : R l →ₐ[ℂ] cartan l := aeval coords

private theorem value (p : R l) (v : LieT l) : (phi l p).val v = aeval v p := by
  let f := (Pi.evalAlgHom ℂ (fun _ : LieT l => ℂ) v).comp
    ((cartan l).val.comp (phi l))
  have h : f = aeval v := by
    ext i
    change ((aeval coords (X i) : cartan l).val v) = _
    rw [aeval_X, aeval_X]
    rfl
  exact DFunLike.congr_fun h p

private theorem bij (l : ℕ) : Function.Bijective (phi l) := by
  constructor
  · intro p q h
    apply MvPolynomial.funext
    intro v
    have he := congrArg (fun f : cartan l => f.val v) h
    change (phi l p).val v = (phi l q).val v at he
    rwa [value, value, aeval_eq_eval] at he
  · intro f
    let F := (cartan l).val.comp (phi l)
    have h : Algebra.adjoin ℂ
        (Set.range (fun L : LieT l →ₗ[ℂ] ℂ => (L : LieT l → ℂ))) ≤ F.range := by
      apply Algebra.adjoin_le
      rintro _ ⟨L, rfl⟩
      let b := Pi.basisFun ℂ (Fin l)
      refine ⟨∑ i, X i * C (L (b i)), ?_⟩
      funext v
      change (phi l _).val v = L v
      rw [value]
      simp only [map_sum, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self_apply]
      have hv := b.sum_repr v
      rw [← show (∑ i, v i • b i) = v by simpa [b] using hv]
      simp [map_sum, Pi.basisFun_apply, Pi.single_apply, b]
    obtain ⟨p, hp⟩ := h f.property.1
    exact ⟨p, Subtype.ext hp⟩

private theorem differential (a : Fin l → ℤ) (v : LieT l) :
    HasDerivAt (fun z => (character a (expLine v z) : ℂ))
      (aeval v (weight a)) 0 := by
  let s := ∑ i, (a i : ℂ) * v i
  have h : (fun z => (character a (expLine v z) : ℂ)) =
      fun z => Complex.exp (z * s) := by
    funext z
    change (Units.coeHom ℂ) (∏ i, (expLine v z i) ^ a i) = _
    rw [map_prod, show z * s = ∑ i, (a i : ℂ) * (z * v i) by
      simp only [s, Finset.mul_sum, mul_left_comm z], Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [Complex.exp_int_mul]
    exact Units.val_zpow_eq_zpow_val _ _
  rw [h]
  simpa [s, weight] using ((hasDerivAt_id' (0 : ℂ)).mul_const s).cexp

private theorem closedPt (v : LieT l) :
    IsClosed ({point v} : Set (PrimeSpectrum (R l))) := by
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  apply RingHom.ker_isMaximal_of_surjective
  intro z
  exact ⟨C z, by simp⟩

private theorem existsPt (p : PrimeSpectrum (R l)) (hp : IsClosed {p}) :
    ∃ v, point v = p := by
  have hn : (zeroLocus ℂ p.asIdeal).Nonempty := by
    by_contra h
    have h1 : (1 : R l) ∈ vanishingIdeal ℂ (zeroLocus ℂ p.asIdeal) :=
      mem_vanishingIdeal_iff.mpr fun v hv => (h ⟨v, hv⟩).elim
    rw [vanishingIdeal_zeroLocus_eq_radical, p.isPrime.radical] at h1
    exact (Ideal.ne_top_iff_one _).mp p.isPrime.ne_top h1
  obtain ⟨v, hv⟩ := hn
  refine ⟨v, PrimeSpectrum.ext ?_⟩
  exact ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p |>.mp hp).eq_of_le
    (point v).isPrime.ne_top (fun q hq => mem_zeroLocus_iff.mp hv q hq)).symm

private theorem memPt (v : LieT l) (i : Fin l) :
    X i - C (v i) ∈ (point v).asIdeal := by
  change aeval v (X i - C (v i)) = 0
  simp

theorem OMA.solution : type_of% @OMA.S_mo_257610_c2.main := by
  intro l hl
  refine ⟨?_, ⟨AlgEquiv.ofBijective (phi l) (bij l), value, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v w
    change v * w - w * v = 0
    rw [mul_comm, sub_self]
  · intro i v
    exact (value (X i) v).trans (aeval_X v i)
  · intro i v
    change HasDerivAt (fun z => Complex.exp (z * v i)) ((phi l (X i)).val v) 0
    rw [value, aeval_X]
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).cexp
  · intro a v
    change HasDerivAt _ ((phi l (weight a)).val v) _
    rw [value]
    exact differential a v
  · intro M _ _
    refine ⟨fun v hv => ⟨Module.mem_support_iff.mpr hv, closedPt v⟩, ?_, ?_⟩
    · intro v _ w _ h
      funext i
      have hm := memPt v i
      rw [h] at hm
      change aeval w (X i - C (v i)) = 0 at hm
      exact (sub_eq_zero.mp (by simpa using hm : w i - v i = 0)).symm
    · intro p hp
      obtain ⟨v, rfl⟩ := existsPt p hp.2
      exact ⟨v, Module.mem_support_iff.mp hp.1, rfl⟩
  · refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_, ?_⟩
    · rw [Module.support_eq_zeroLocus, Module.annihilator_eq_bot.mpr (by infer_instance),
        PrimeSpectrum.mem_zeroLocus]
    · intro v h
      let i : Fin l := ⟨0, hl⟩
      have hm := memPt v i
      rw [← h] at hm
      change X i - C (v i) = (0 : R l) at hm
      have absurdEq := congrArg (aeval (fun _ : Fin l => v i + 1)) hm
      simp at absurdEq

end
