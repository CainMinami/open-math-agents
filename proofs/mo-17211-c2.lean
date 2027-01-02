import OMAStatements.S_mo_17211_c2

open WittVector PrimeSpectrum TopologicalSpace

namespace OMA.S_mo_17211_c2

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

private lemma memH {P : Ideal R} {x : WittVector p R} :
    x ∈ horizontal p P ↔ ∀ i, x.coeff i ∈ P := by
  rw [horizontal, RingHom.mem_ker]
  constructor
  · intro h i
    simpa only [map_coeff, zero_coeff, Ideal.Quotient.eq_zero_iff_mem] using
      congrArg (fun z => WittVector.coeff z i) h
  · intro h
    ext i
    rw [map_coeff, zero_coeff, Ideal.Quotient.eq_zero_iff_mem]
    exact h i

private lemma teichH {P : Ideal R} {a : R} :
    teichmuller p a ∈ horizontal p P ↔ a ∈ P := by
  refine ⟨fun h => (memH.mp h) 0, fun h => ?_⟩
  rw [horizontal, RingHom.mem_ker, map_teichmuller, Ideal.Quotient.eq_zero_iff_mem.mpr h,
    teichmuller_zero]

private lemma memV {P : Ideal R} {x : WittVector p R} :
    x ∈ vertical p P ↔ x.coeff 0 ∈ P := Iff.rfl

variable [CharP R p]

private lemma quotChar (P : Ideal R) [P.IsPrime] : CharP (R ⧸ P) p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  rw [← map_natCast (Ideal.Quotient.mk P), CharP.cast_eq_zero, map_zero]

private lemma p_memV (Q : Ideal R) : (p : WittVector p R) ∈ vertical p Q := by
  rw [memV, coeff_p_zero]
  exact Q.zero_mem

private lemma rel_coeff (a : R) (n : ℕ) :
    constantCoeff (teichmuller p a - (p : WittVector p R) ^ (n + 1)) = a := by
  rw [map_sub, map_pow, constantCoeff_apply, teichmuller_coeff_zero,
    constantCoeff_apply, coeff_p_zero, zero_pow (Nat.succ_ne_zero _), sub_zero]

variable [PerfectRing R p]

omit [CharP R p] in
private lemma quotPerfect (P : Ideal R) [P.IsPrime] [CharP (R ⧸ P) p] :
    PerfectRing (R ⧸ P) p := by
  apply PerfectRing.ofSurjective
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk P ((powMulEquiv R p).symm x), ?_⟩
  rw [frobenius_def, ← map_pow, powMulEquiv_symm_pow_p]

/- 在整环上，第零坐标非零的向量生成的主理想对 p 饱和。 -/
private lemma cancel_p [IsDomain R] {x y : WittVector p R} (hx : constantCoeff x ≠ 0)
    (k : ℕ) (h : x ∣ y * (p : WittVector p R) ^ k) : x ∣ y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at h
    obtain ⟨z, hz⟩ := h
    have hz0 := congrArg (constantCoeff : WittVector p R →+* R) hz
    rw [map_mul, map_mul _ x z, show constantCoeff (p : WittVector p R) = 0 from coeff_p_zero p R,
      mul_zero] at hz0
    have hz' : z.coeff 0 = 0 := (mul_eq_zero.mp hz0.symm).resolve_left hx
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp
      ((mem_span_p_iff_coeff_zero_eq_zero z).mpr hz')
    apply ih
    refine ⟨t, mul_right_cancel₀ (p_nonzero p R) ?_⟩
    rw [hz, ht, mul_comm (p : WittVector p R), mul_assoc]

/- 对下端 P 取商，再消去 p 的幂。剩余的因子必在上端 Q 的逆像内。 -/
private lemma build_one (P Q : Ideal R) [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q)
    (a : R) (ha : a ∈ Q) (ha' : a ∉ P) (n : ℕ) :
    ∃ I : Ideal (WittVector p R), I.IsPrime ∧ horizontal p P ≤ I ∧ I ≤ vertical p Q ∧
      (p : WittVector p R) ∉ I ∧ teichmuller p a - (p : WittVector p R) ^ (n + 1) ∈ I := by
  have : CharP (R ⧸ P) p := quotChar P
  have : PerfectRing (R ⧸ P) p := quotPerfect P
  let x : WittVector p R := teichmuller p a - (p : WittVector p R) ^ (n + 1)
  let J := horizontal p P ⊔ Ideal.span {x}
  have : (vertical p Q).IsPrime := Ideal.comap_isPrime _ _
  let S := (vertical p Q).primeCompl ⊔ Submonoid.powers (p : WittVector p R)
  have hd : Disjoint (J : Set (WittVector p R)) (S : Set (WittVector p R)) := by
    apply Set.disjoint_left.mpr
    intro w hw hs
    obtain ⟨y, hy, u, hu, rfl⟩ := Submonoid.mem_sup.mp hs
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hu
    obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.mp hw
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hc
    let f := WittVector.map (p := p) (Ideal.Quotient.mk P)
    have hb0 : f b = 0 := RingHom.mem_ker.mp hb
    have he := congrArg f e
    rw [map_add, hb0, zero_add, map_mul, map_mul, map_pow, map_natCast] at he
    have hx : constantCoeff (f x) ≠ 0 := by
      rw [constantCoeff_apply, map_coeff, ← constantCoeff_apply, rel_coeff]
      exact mt Ideal.Quotient.eq_zero_iff_mem.mp ha'
    obtain ⟨z, hz⟩ := cancel_p hx k ⟨f t, he.symm⟩
    obtain ⟨v, rfl⟩ := WittVector.map_surjective _ Ideal.Quotient.mk_surjective z
    have hmem : y - x * v ∈ horizontal p P := by
      change f (y - x * v) = 0
      rw [map_sub, map_mul, hz, sub_self]
    have hxQ : x ∈ vertical p Q := by
      change constantCoeff x ∈ Q
      rwa [rel_coeff]
    apply (Ideal.mem_primeCompl_iff.mp hy)
    have hsub : y - x * v ∈ vertical p Q := memV.mpr (hPQ (memH.mp hmem 0))
    simpa only [sub_add_cancel] using
      (vertical p Q).add_mem hsub ((vertical p Q).mul_mem_right v hxQ)
  obtain ⟨I, hi, hJI, hIS⟩ := Ideal.exists_le_prime_disjoint J S hd
  refine ⟨I, hi, le_sup_left.trans hJI, ?_, ?_, hJI ((show Ideal.span {x} ≤ J from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton x)))⟩
  · intro y hy
    by_contra hy'
    exact Set.disjoint_left.mp hIS hy
      ((show (vertical p Q).primeCompl ≤ S from le_sup_left) (Ideal.mem_primeCompl_iff.mpr hy'))
  · intro h
    exact Set.disjoint_left.mp hIS h
      ((show Submonoid.powers (p : WittVector p R) ≤ S from le_sup_right) (Submonoid.mem_powers _))

private lemma family (P Q : Ideal R) [P.IsPrime] [hQ : Q.IsPrime] (hPQ : P ≤ Q)
    (a : R) (ha : a ∈ Q) (ha' : a ∉ P) :
    ∃ F : ℕ → Ideal (WittVector p R),
      (∀ n, Extra p (F n) ∧ horizontal p P < F n ∧ F n < vertical p Q ∧
        teichmuller p a - (p : WittVector p R) ^ (n + 1) ∈ F n) ∧
      ∀ m n, m ≠ n → ¬ F m ≤ F n := by
  choose F hF hlow hupp hnot hrel using build_one (p := p) P Q hPQ a ha ha'
  have hnh (n : ℕ) (T : Ideal R) (he : F n = horizontal p T) : False := by
    have ht := hrel n
    rw [he] at ht
    have hat : a ∈ T := by
      rw [← rel_coeff (p := p) a n]
      exact memH.mp ht 0
    have hh : teichmuller p a ∈ F n := he.symm ▸ teichH.mpr hat
    exact hnot n ((hF n).mem_of_pow_mem (n+1) (by
      simpa only [sub_sub_cancel] using (F n).sub_mem hh (hrel n)))
  refine ⟨F, fun n => ⟨⟨hF n, fun T _ => ⟨hnh n T, fun e => hnot n (e.symm ▸ p_memV T)⟩⟩,
    lt_of_le_of_ne (hlow n) (Ne.symm (hnh n P)),
    lt_of_le_of_ne (hupp n) (fun e => hnot n (e.symm ▸ p_memV Q)), hrel n⟩, ?_⟩
  have sep (i j n : ℕ) (hij : i < j)
      (hi : teichmuller p a - (p : WittVector p R) ^ (i + 1) ∈ F n)
      (hj : teichmuller p a - (p : WittVector p R) ^ (j + 1) ∈ F n) : False := by
    have hmul : (p : WittVector p R) ^ (i+1) * (1 - (p : WittVector p R) ^ (j-i)) ∈ F n := by
      rw [mul_sub, mul_one, ← pow_add, show i+1+(j-i) = j+1 by omega]
      simpa only [sub_sub_sub_cancel_left] using (F n).sub_mem hj hi
    have h1 := (hF n).mem_or_mem hmul |>.resolve_left
      (fun e => hnot n ((hF n).mem_of_pow_mem _ e))
    have h2 := (vertical p Q).pow_mem_of_mem (p_memV Q) (j-i) (by omega)
    have h3 := (vertical p Q).add_mem (hupp n h1) h2
    rw [sub_add_cancel] at h3
    exact hQ.one_notMem (by simpa only [memV, one_coeff_zero] using h3)
  intro m n hmn hle
  rcases lt_or_gt_of_ne hmn with h | h
  · exact sep m n n h (hle (hrel m)) (hrel n)
  · exact sep n m n h (hrel n) (hle (hrel m))

/- 若没有额外素理想，则递增开集链必须稳定。否则把每一步新分离出的
元素写入一个 Witt 向量。其幂落在某一固定步的核中会产生矛盾。 -/
omit [PerfectRing R p] in
private lemma noeth (h : ¬ ∃ I : Ideal (WittVector p R), Extra p I) :
    NoetherianSpace (PrimeSpectrum R) := by
  apply wellFoundedGT_iff_monotone_chain_condition.mpr
  intro U
  by_contra! hchain
  let C (n : ℕ) := (↑(U n) : Set (PrimeSpectrum R))ᶜ
  have hC (n : ℕ) : IsClosed (C n) := (U n).isOpen.isClosed_compl
  let A (n : ℕ) := vanishingIdeal (C n)
  have hA : Monotone A := fun i j hij =>
    vanishingIdeal_anti_mono (Set.compl_subset_compl.mpr (U.monotone hij))
  have step (n : ℕ) : ∃ a : R, (∃ m, a ∈ A m) ∧ a ∉ A n := by
    obtain ⟨m, hm, hne⟩ := hchain n
    have hlt : A n < A m := by
      refine lt_of_le_not_ge (hA hm) fun hle => hne (le_antisymm (U.monotone hm) ?_)
      have hc : C n ⊆ C m := (vanishingIdeal_anti_mono_iff (hC m)).mpr hle
      exact Set.compl_subset_compl.mp hc
    obtain ⟨a, ham, han⟩ := SetLike.exists_of_lt hlt
    exact ⟨a, ⟨m, ham⟩, han⟩
  choose a hm hn using step
  let x := WittVector.mk p a
  let B (n : ℕ) := horizontal p (A n)
  have hB : Monotone B := fun _ _ hij _ hw => memH.mpr fun i => hA hij (memH.mp hw i)
  have hr : x ∈ (⨆ n, B n).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro I ⟨hle, hI⟩
    have ha (n : ℕ) : teichmuller p (a n) ∈ I := by
      obtain ⟨m, ham⟩ := hm n
      exact ((le_iSup B m).trans hle) (teichH.mpr ham)
    by_contra hx
    apply h
    refine ⟨I, hI, fun T _ => ⟨fun he => hx ?_, fun he => hx ?_⟩⟩
    · rw [he]
      exact memH.mpr fun n => teichH.mp (he ▸ ha n)
    · rw [he]
      exact memV.mpr (memV.mp (he ▸ ha 0 : teichmuller p (a 0) ∈ vertical p T))
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hr
  obtain ⟨n, hnk⟩ := (Submodule.mem_iSup_of_directed B hB.directed_le).mp hk
  apply hn n
  apply (mem_vanishingIdeal _ _).mpr
  intro P hP
  have : CharP (R ⧸ P.asIdeal) p := quotChar P.asIdeal
  have hz : x ^ k ∈ horizontal p P.asIdeal := memH.mpr fun i =>
    (mem_vanishingIdeal _ _).mp (memH.mp hnk i) P hP
  rw [horizontal, RingHom.mem_ker, map_pow] at hz
  have hx : x ∈ horizontal p P.asIdeal := RingHom.mem_ker.mpr (eq_zero_of_pow_eq_zero hz)
  exact memH.mp hx n

private lemma discrete (h : ¬ ∃ I : Ideal (WittVector p R), Extra p I) :
    DiscreteTopology (PrimeSpectrum R) := by
  have : Ring.KrullDimLE 0 R := by
    apply Ring.krullDimLE_zero_iff.mpr
    intro P hP
    obtain ⟨Q, hQ, hPQ⟩ := Ideal.exists_le_maximal P hP.ne_top
    by_cases he : P = Q
    · exact he.symm ▸ hQ
    obtain ⟨a, ha, ha'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hPQ he)
    obtain ⟨F, hF, _⟩ := family (p := p) P Q hPQ a ha ha'
    exact (h ⟨F 0, (hF 0).1⟩).elim
  have : NoetherianSpace (PrimeSpectrum R) := noeth h
  have hmin : (minimalPrimes R).Finite := by
    rw [← vanishingIdeal_irreducibleComponents]
    exact NoetherianSpace.finite_irreducibleComponents.image _
  apply discreteTopology_iff_finite_and_krullDimLE_zero.mpr
  refine ⟨?_, inferInstance⟩
  have : Finite (minimalPrimes R) := hmin.to_subtype
  exact Finite.of_injective
    (fun P : PrimeSpectrum R => (⟨P.asIdeal, P.asIdeal.mem_minimalPrimes_of_krullDimLE_zero⟩ :
      minimalPrimes R)) (fun _ _ he => PrimeSpectrum.ext (congrArg Subtype.val he))

/- 含 p 的素理想恰由第零坐标拉回。 -/
private lemma avoid_p {I : Ideal (WittVector p R)} (hI : Extra p I) : (p : WittVector p R) ∉ I := by
  intro hi
  have : I.IsPrime := hI.1
  let f : WittVector p R →+* R := constantCoeff
  have hs : Function.Surjective f := constantCoeff_surjective p
  have hker : RingHom.ker f ≤ I := by
    rw [ker_constantCoeff, Ideal.span_singleton_le_iff_mem]
    exact hi
  apply (hI.2 (Ideal.map f I) (Ideal.map_isPrime_of_surjective hs hker)).2
  change I = Ideal.comap f (Ideal.map f I)
  rw [Ideal.comap_map_of_surjective f hs, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]

/- 在极大理想对应的 Witt 商环中，每个非零元素都是 p 的幂乘以单位。 -/
private lemma no_over_max {I : Ideal (WittVector p R)} (hI : Extra p I)
    (P : Ideal R) [hP : P.IsMaximal] (hle : horizontal p P ≤ I) : False := by
  let _ := Ideal.Quotient.field P
  have : CharP (R ⧸ P) p := quotChar P
  have : PerfectRing (R ⧸ P) p := quotPerfect P
  have : I.IsPrime := hI.1
  let f := WittVector.map (p := p) (Ideal.Quotient.mk P)
  have hs : Function.Surjective f := WittVector.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f ≤ I := hle
  have hcom : Ideal.comap f (Ideal.map f I) = I := by
    rw [Ideal.comap_map_of_surjective f hs, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
  have hJ := Ideal.map_isPrime_of_surjective hs hker
  apply (hI.2 P hP.isPrime).1
  refine le_antisymm (fun x hx => ?_) hle
  change f x = 0
  by_contra hne
  obtain ⟨n, u, he⟩ := exists_eq_pow_p_mul' (f x) hne
  have hm : f x ∈ Ideal.map f I := Ideal.mem_map_of_mem f hx
  rw [he] at hm
  have hu : (u : WittVector p (R ⧸ P)) ∉ Ideal.map f I :=
    fun hh => hJ.ne_top ((Ideal.map f I).eq_top_of_isUnit_mem hh u.isUnit)
  apply avoid_p hI
  rw [← hcom, Ideal.mem_comap, map_natCast]
  exact hJ.mem_of_pow_mem n ((hJ.mem_or_mem hm).resolve_right hu)

private lemma exhaustive (hd : DiscreteTopology (PrimeSpectrum R)) :
    ¬ ∃ I : Ideal (WittVector p R), Extra p I := by
  rintro ⟨I, hI⟩
  obtain ⟨hf, hdim⟩ := discreteTopology_iff_finite_and_krullDimLE_zero.mp hd
  let _ := Fintype.ofFinite (PrimeSpectrum R)
  have : IsReduced R := by
    constructor
    rintro x ⟨n, hn⟩
    apply (powMulEquiv R (p^n)).injective
    change x ^ (p^n) = (0 : R) ^ (p^n)
    rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]
    exact pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hn
  let H (P : PrimeSpectrum R) := horizontal p P.asIdeal
  have hle : Finset.univ.inf H ≤ I := by
    rw [Finset.inf_univ_eq_iInf]
    intro x hx
    have hx0 : x = 0 := by
      ext i
      rw [zero_coeff]
      have hi : x.coeff i ∈ vanishingIdeal (Set.univ : Set (PrimeSpectrum R)) :=
        (mem_vanishingIdeal _ _).mpr fun P _ => memH.mp ((iInf_le H P) hx) i
      rw [vanishingIdeal_univ, nilradical_eq_zero] at hi
      exact hi
    exact hx0.symm ▸ I.zero_mem
  obtain ⟨P, _, hP⟩ := hI.1.inf_le'.mp hle
  exact no_over_max hI P.asIdeal hP

end OMA.S_mo_17211_c2

open OMA.S_mo_17211_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_17211_c2.main := by
  intro p hp R hR hc hperf
  refine ⟨⟨discrete, exhaustive⟩, ?_⟩
  intro P Q hP hQ hPQ a ha ha'
  exact family P Q hPQ.le a ha ha'
