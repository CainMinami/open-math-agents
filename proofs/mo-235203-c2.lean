import OMAStatements.S_mo_235203_c2

/-!
令 A = ℂ[s,t] 在原点的局部环，K 为它的分式域，在 K[X] 内取
B = A[X/s, (1-X)/t]。等式 s·(X/s) + t·((1-X)/t) = 1 给出覆盖，
从而可以在局部化后验证 Jacobson 性。另一方面，B 的每个单位都是
同时属于 A[1/s] 和 A[1/t] 的常数，因此来自 A。所求的见证元就是 s。
-/

namespace RelativeRadical
open Ideal IsLocalRing Polynomial Submonoid
open scoped Polynomial

/- 若 Noetherian 整环的非零素理想有公共非零元，则每个非零素理想都是极大理想。 -/
private theorem maximal_of_common {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (w : R) (hw : w ≠ 0)
    (hall : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → w ∈ p)
    (p : Ideal R) (hp : p.IsPrime) (hne : p ≠ ⊥) : p.IsMaximal := by
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  let I := Ideal.span {w}
  have hI : 1 ≤ I.height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hw)
  have hmI : m ∈ I.minimalPrimes := by
    apply (Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite
      (I.finite_minimalPrimes_of_isNoetherianRing R) m m
      (fun _ h _ _ => h.isPrime) hm.ne_top hm.ne_top).mp
    intro z hz
    by_cases hz0 : z = 0
    · obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le
        (show I ≤ m from (Ideal.span_singleton_le_iff_mem _).mpr (hpm (hall p hp hne)))
      exact Set.mem_iUnion₂.mpr ⟨q, hq, hz0.symm ▸ q.zero_mem⟩
    obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le
      (show Ideal.span {z} ≤ m from (Ideal.span_singleton_le_iff_mem _).mpr hz)
    have hq' := hq.isPrime
    have hzq : z ∈ q := (Ideal.span_singleton_le_iff_mem _).mp hq.1.2
    have hq0 : q ≠ ⊥ := fun e => hz0 (Ideal.mem_bot.mp (e ▸ hzq))
    have hle := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq
    exact Set.mem_iUnion₂.mpr ⟨q, Ideal.mem_minimalPrimes_of_height_le
      ((Ideal.span_singleton_le_iff_mem _).mpr (hall q hq' hq0)) (hle.trans hI), hzq⟩
  have he := hmI.2 (show p.IsPrime ∧ I ≤ p from
    ⟨hp, (Ideal.span_singleton_le_iff_mem _).mpr (hall p hp hne)⟩) hpm
  exact (le_antisymm he hpm) ▸ hm

private theorem maximal_above {R : Type} [CommRing R] [IsNoetherianRing R]
    (P : Ideal R) (hP : P.IsPrime) (w : R) (hw : w ∉ P)
    (hall : ∀ Q : Ideal R, Q.IsPrime → P < Q → w ∈ Q)
    (Q : Ideal R) (hQ : Q.IsPrime) (hlt : P < Q) : Q.IsMaximal := by
  let f := Ideal.Quotient.mk P
  have hker : Ideal.comap f ⊥ = P := by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hc : Ideal.comap f (Q.map f) = Q := Ideal.comap_map_mk hlt.le
  have hne : Q.map f ≠ ⊥ := by
    intro e
    rw [e, hker] at hc
    exact hlt.ne hc
  have h : (Q.map f).IsMaximal := by
    refine maximal_of_common (f w) (fun e => hw (Ideal.Quotient.eq_zero_iff_mem.mp e))
      ?_ _ (Ideal.isPrime_map_quotientMk_of_isPrime hlt.le) hne
    intro J hJ hJ0
    apply hall (J.comap f) (Ideal.comap_isPrime f J)
    refine lt_of_eq_of_lt hker.symm ?_
    exact lt_of_le_not_ge (Ideal.comap_mono bot_le) fun h =>
      hJ0 (le_bot_iff.mp ((Ideal.comap_le_comap_iff_of_surjective f
        Ideal.Quotient.mk_surjective J ⊥).mp h))
  exact hc ▸ (Ideal.comap_isMaximal_of_surjective f Ideal.Quotient.mk_surjective
    (K := Q.map f))

/- 在 Noetherian 局部环中将极大理想的一个元素 r 变为可逆元，所得环是 Jacobson 环。
   对避开 r·x 的素理想取极大者 q。严格包含 q 的素理想只能是原环的极大理想，
   而它包含 r，故 q 在局部化后就成为避开 x 的极大理想。 -/
private theorem away_jacobson {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (r : R) (hr : r ∈ maximalIdeal R) : IsJacobsonRing (Localization.Away r) := by
  let S := Localization.Away r
  let f := algebraMap R S
  have avoid (J : Ideal S) (hJ : J.IsPrime) : r ∉ J.under R :=
    Set.disjoint_left.mp ((IsLocalization.isPrime_iff_isPrime_disjoint (powers r) S J).mp
      hJ).2 (Submonoid.mem_powers r)
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  refine le_antisymm ((IsLocalization.map_under (powers r) S P.jacobson).ge.trans
    ((Ideal.map_mono ?_).trans (IsLocalization.map_under (powers r) S P).le)) Ideal.le_jacobson
  intro x hx
  by_contra hxp
  let D : Set (Ideal R) := {q | P.under R ≤ q ∧ q.IsPrime ∧ r * x ∉ q}
  have hu : (P.under R).IsPrime := Ideal.comap_isPrime f P
  have hd : D.Nonempty := ⟨P.under R, le_rfl, hu, hu.mul_notMem (avoid P hP) hxp⟩
  obtain ⟨q, ⟨hpq, hq, hqx⟩, hmax⟩ := (IsNoetherian.wf
    (inferInstance : IsNoetherian R R)).has_min D hd
  have hqr : r ∉ q := fun h => hqx (Ideal.mul_mem_right x q h)
  have dis := (Ideal.disjoint_powers_iff_notMem_of_isPrime (I := q) r).mpr hqr
  have hmap := IsLocalization.isPrime_of_isPrime_disjoint (powers r) S q hq dis
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hmap.ne_top
  have hqM : q ≤ M.under R := Ideal.map_le_iff_le_comap.mp hle
  have hEq : q = M.under R := by
    apply eq_of_le_of_not_lt hqM
    intro hlt
    have hm := maximal_above q hq (r * x) hqx (fun Q hQ hlt' => Classical.byContradiction fun hnot =>
      hmax Q ⟨hpq.trans hlt'.le, hQ, hnot⟩ hlt') (M.under R) (Ideal.comap_isPrime f M) hlt
    exact avoid M hM.isPrime ((IsLocalRing.eq_maximalIdeal hm).symm ▸ hr)
  have hPM : P ≤ M := (IsLocalization.map_under (powers r) S P).ge.trans
    ((Ideal.map_mono hpq).trans hle)
  have hxM : x ∈ M.under R := (Ideal.mem_sInf.mp
    (show f x ∈ P.jacobson from hx)) ⟨hPM, hM⟩
  exact hqx (Ideal.mul_mem_left q r (hEq.symm ▸ hxM))

private theorem covered {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra.FiniteType A B]
    (s t : A) (hs : s ∈ maximalIdeal A) (ht : t ∈ maximalIdeal A)
    (u v : B) (h : algebraMap A B s * u + algebraMap A B t * v = 1) :
    IsJacobsonRing B := by
  let g : ↥(maximalIdeal A) → B := fun i => algebraMap A B i.val
  have cov : TopologicalSpace.IsOpenCover (fun i => PrimeSpectrum.basicOpen (g i)) := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← h]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span
      (Set.mem_range_self (f := g) ⟨s, hs⟩))) (Ideal.mul_mem_right _ _ (Ideal.subset_span
      (Set.mem_range_self (f := g) ⟨t, ht⟩)))
  apply PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mpr
  apply cov.jacobsonSpace_iff.mpr
  intro i
  have := away_jacobson i.val i.property
  let T := Localization.Away (g i)
  have : IsJacobsonRing T := (RingHom.localization_away_map_finiteType A B
    (Localization.Away i.val) T (algebraMap A B) i.val
    (RingHom.finiteType_algebraMap.mpr inferInstance)).isJacobsonRing
  change JacobsonSpace ↥(PrimeSpectrum.basicOpen (g i) : Set (PrimeSpectrum B))
  rw [← PrimeSpectrum.localization_away_comap_range T (g i)]
  exact JacobsonSpace.of_isOpenEmbedding
    (PrimeSpectrum.localization_away_isOpenEmbedding T (g i)).toIsEmbedding.toHomeomorph.symm.isOpenEmbedding

section Denominators
variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

private def Clears (s : A) (z : K) : Prop :=
  ∃ (n : ℕ) (a : A), algebraMap A K s ^ n * z = algebraMap A K a

omit [IsDomain A] [IsFractionRing A K] in
private theorem eval_clears {s : A} {x : K} {G : Set K[X]}
    (h : ∀ g ∈ G, Clears s (eval x g)) (p : K[X]) (hp : p ∈ Algebra.adjoin A G) :
    Clears s (eval x p) := by
  induction hp using Algebra.adjoin_induction with
  | mem g hg => exact h g hg
  | algebraMap a => exact ⟨0, a, by simp [Polynomial.algebraMap_apply]⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, c, hc⟩ := ha
    obtain ⟨m, d, hd⟩ := hb
    refine ⟨n+m, s^m*c + s^n*d, ?_⟩
    rw [eval_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hc, ← hd, pow_add]
    ring
  | mul a b _ _ ha hb =>
    obtain ⟨n, c, hc⟩ := ha
    obtain ⟨m, d, hd⟩ := hb
    refine ⟨n+m, c*d, ?_⟩
    rw [eval_mul, map_mul, ← hc, ← hd, pow_add]
    ring

private theorem cancel_denominators {s t : A} (hs : Prime s) (hst : ¬s ∣ t)
    {z : K} (h : Clears s z) (h' : Clears t z) : ∃ a : A, algebraMap A K a = z := by
  obtain ⟨n, a, ha⟩ := h
  obtain ⟨m, b, hb⟩ := h'
  have eq : t^m * a = s^n * b := by
    apply IsFractionRing.injective A K
    rw [map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
    ring
  have hd := hs.pow_dvd_of_dvd_mul_left n
    (show ¬s ∣ t^m from fun h => hst (hs.dvd_of_dvd_pow h))
    (show s^n ∣ t^m * a from ⟨b, eq⟩)
  obtain ⟨c, rfl⟩ := hd
  rw [map_mul, map_pow] at ha
  exact ⟨c, mul_left_cancel₀ (pow_ne_zero n
    ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hs.ne_zero)) ha.symm⟩

end Denominators

private theorem outside {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsDomain B] [IsJacobsonRing B] (hi : Function.Injective (algebraMap A B))
    {s : A} (hs : s ≠ 0) : algebraMap A B s ∉ Ideal.jacobson (⊥ : Ideal B) := by
  rw [← Ideal.radical_eq_jacobson (⊥ : Ideal B), Ideal.radical_bot_of_isReduced]
  exact fun h => hs (hi ((Ideal.mem_bot.mp h).trans (map_zero _).symm))

private theorem relative_of_units {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] (s : A) (hs : s ∈ maximalIdeal A)
    (hu : ∀ u : B, IsUnit u → ∃ c : A, algebraMap A B c = u)
    (a : A) (u : B) (h : IsUnit u) :
    IsUnit (u + algebraMap A B a * algebraMap A B s) := by
  obtain ⟨v, rfl⟩ := h
  obtain ⟨c, hc⟩ := hu (↑(v⁻¹)) (v⁻¹).isUnit
  have hj : s ∈ Ideal.jacobson (⊥ : Ideal A) := by
    rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  have hp := (Ideal.mem_jacobson_bot.mp hj (c*a)).map (algebraMap A B)
  rw [map_add, map_one, map_mul, map_mul, hc] at hp
  convert v.isUnit.mul hp using 1
  rw [mul_add, mul_one, add_comm]
  congr 1
  calc
    _ = (↑v * (↑(v⁻¹) : B)) * (algebraMap A B a * algebraMap A B s) := by
      rw [Units.mul_inv, one_mul]
    _ = _ := by ring

/- 在 K[X] 中取两个生成元，使得 s 和 t 生成单位理想。
   在 1 和 0 处求值分别只引入 s 和 t 的幂作为分母。 -/
private theorem build {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    (s t : A) (hs : s ∈ maximalIdeal A) (ht : t ∈ maximalIdeal A)
    (hs' : Prime s) (hst : ¬s ∣ t) :
    ∃ B : Subalgebra A (FractionRing A)[X], Function.Injective (algebraMap A B) ∧
      Algebra.FiniteType A B ∧ IsJacobsonRing B ∧
      ∃ b : B, (∀ (a : A) (u : B), IsUnit u → IsUnit (u + algebraMap A B a * b)) ∧
        b ∉ Ideal.jacobson (⊥ : Ideal B) := by
  let K := FractionRing A
  let f := algebraMap A K
  have inj : Function.Injective f := IsFractionRing.injective A K
  have hs0 : f s ≠ 0 := (map_ne_zero_iff f inj).mpr hs'.ne_zero
  have ht0 : f t ≠ 0 := (map_ne_zero_iff f inj).mpr (fun e => hst (e.symm ▸ dvd_zero _))
  let u : K[X] := C (f s)⁻¹ * X
  let v : K[X] := C (f t)⁻¹ * (1-X)
  let G : Set K[X] := {u, v}
  let B := Algebra.adjoin A G
  have hB : Algebra.FiniteType A B :=
    Algebra.FiniteType.adjoin_of_finite (Set.Finite.insert u (Set.finite_singleton v))
  have hinj : Function.Injective (algebraMap A B) := by
    intro a b hab
    have he : algebraMap A K[X] a = algebraMap A K[X] b := congrArg B.val hab
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply] at he
    exact inj (Polynomial.C_injective he)
  have hu : u ∈ B := Algebra.subset_adjoin (show u ∈ G by simp [G])
  have hv : v ∈ B := Algebra.subset_adjoin (show v ∈ G by simp [G])
  have hJ : IsJacobsonRing B := by
    apply covered s t hs ht (⟨u, hu⟩ : B) (⟨v, hv⟩ : B)
    apply Subtype.ext
    change algebraMap A K[X] s * u + algebraMap A K[X] t * v = 1
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
    change C (f s) * (C (f s)⁻¹ * X) + C (f t) * (C (f t)⁻¹ * (1-X)) = 1
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hs0, map_one, one_mul,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht0, map_one, one_mul, add_sub_cancel]
  refine ⟨B, hinj, hB, hJ, algebraMap A B s, relative_of_units (B := B) s hs ?_, ?_⟩
  · intro p hp
    obtain ⟨z, -, hz⟩ := Polynomial.isUnit_iff.mp (hp.map B.val)
    have hzB : C z ∈ Algebra.adjoin A G := hz.symm ▸ p.property
    have h₁ : Clears s z := by
      rw [← eval_C (x := (1 : K)) (a := z)]
      apply eval_clears _ _ hzB
      intro g hg
      rcases (show g = u ∨ g = v by simpa [G] using hg) with rfl | rfl
      · exact ⟨1, 1, by simp [u, ← show f = algebraMap A K from rfl, hs0]⟩
      · exact ⟨0, 0, by simp [v]⟩
    have h₀ : Clears t z := by
      rw [← eval_C (x := (0 : K)) (a := z)]
      apply eval_clears _ _ hzB
      intro g hg
      rcases (show g = u ∨ g = v by simpa [G] using hg) with rfl | rfl
      · exact ⟨0, 0, by simp [u]⟩
      · exact ⟨1, 1, by simp [v, ← show f = algebraMap A K from rfl, ht0]⟩
    obtain ⟨c, hc⟩ := cancel_denominators hs' hst h₁ h₀
    refine ⟨c, Subtype.ext ?_⟩
    change algebraMap A K[X] c = B.val p
    rw [Polynomial.algebraMap_apply, hc, hz]
  · exact outside (B := B) hinj hs'.ne_zero

private theorem at_origin {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (m : Ideal R) [m.IsPrime] (x y : R) (hx : Prime x) (hxy : ¬ x ∣ y)
    (hxm : x ∈ m) (hym : y ∈ m) :
    ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : Algebra R A) (_ : Algebra A B),
      IsLocalization m.primeCompl A ∧ Function.Injective (algebraMap A B) ∧
      Algebra.FiniteType A B ∧ IsJacobsonRing B ∧
      ∃ b : B, (∀ (a : A) (u : B), IsUnit u → IsUnit (u + algebraMap A B a * b)) ∧
        b ∉ Ideal.jacobson (⊥ : Ideal B) := by
  let A := Localization.AtPrime m
  let f := algebraMap R A
  have inj : Function.Injective f := IsLocalization.injective A m.primeCompl_le_nonZeroDivisors
  have hx0 : f x ≠ 0 := (map_ne_zero_iff f inj).mpr hx.ne_zero
  have hp : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime hx.ne_zero).mpr hx
  have hle := (Ideal.span_singleton_le_iff_mem m).mpr hxm
  have he : (Ideal.span {x}).map f = Ideal.span {f x} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hs : Prime (f x) := by
    rw [← Ideal.span_singleton_prime hx0, ← he]
    exact Ideal.isPrime_map_of_isLocalizationAtPrime m hle
  have hst : ¬ f x ∣ f y := by
    intro hd
    have h : y ∈ ((Ideal.span {x}).map f).under R := by
      rw [he]
      exact Ideal.mem_span_singleton.mpr hd
    rw [Ideal.under_map_of_isLocalizationAtPrime (S := A) m hle] at h
    exact hxy (Ideal.mem_span_singleton.mp h)
  obtain ⟨B, hB⟩ := build (f x) (f y)
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff A m x).mpr hxm)
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff A m y).mpr hym) hs hst
  exact ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hB⟩

end RelativeRadical

open Polynomial RelativeRadical
open scoped Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_235203_c2.main := by
  let R := ℂ[X][X]
  let ev : R →+* ℂ := (evalRingHom (0 : ℂ)).comp (evalRingHom (0 : ℂ[X]))
  let m := RingHom.ker ev
  have hm : m.IsPrime := RingHom.ker_isPrime ev
  have hx : (X : R) ∈ m := by
    change eval (0 : ℂ) (eval (0 : ℂ[X]) X) = 0
    simp
  have hy : (C X : R) ∈ m := by
    change eval (0 : ℂ) (eval (0 : ℂ[X]) (C X)) = 0
    simp
  have hxy : ¬ (X : R) ∣ C X := by simp [Polynomial.X_dvd_iff]
  obtain ⟨A, B, cA, cB, aA, aB, h⟩ :=
    at_origin m X (C X) Polynomial.prime_X hxy hx hy
  exact ⟨R, A, B, inferInstance, cA, cB, inferInstance, aA, aB, m.primeCompl, inferInstance, h⟩
