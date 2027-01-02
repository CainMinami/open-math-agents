import OMAStatements.S_mo_492198_c2
import Mathlib

/-!
四次反例。令 u 为 g 的根，θ = -2u³ - u² + 15u - 3。
g 有四个实根且常数项为 -1，所以 u 是范数为 -1 的单位。
θ 满足 f(T) = T⁴ - 8T³ + 18T² - 10T + 1 = 0，故是全正单位。
g(X+1) 和 f((X+1)²) 在 2 处满足 Eisenstein 判别法，后者排除了 θ 在 K 中为平方。
在 L = K(√(-θ)) 中，若 √(-θ) 是单位根乘以 K 的单位，则 θ 在 K 中为平方。

二次扩张与单位分解部分改编自 DanielZagaynov 的三次域证明
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-492198.lean
（Apache-2.0）。此处替换了基域、范数见证和非平方性的证明。
-/

open Polynomial NumberField
namespace OMA.Quartic

private lemma eisensteinTwo (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
    (h : ∀ i < p.natDegree, (2 : ℤ) ∣ p.coeff i) (h0 : ¬ (4 : ℤ) ∣ p.coeff 0) :
    Irreducible (p.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive).mp
  have h2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).mpr (by norm_num)
  apply irreducible_of_eisenstein_criterion h2 _ _ (natDegree_pos_iff_degree_pos.mp hd) _ hp.isPrimitive
  · rw [hp.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [Ideal.mem_span_singleton]
    exact h n (coe_lt_degree.mp hn)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num
    exact h0

noncomputable def g : ℚ[X] := X ^ 4 - 8 * X ^ 2 + 6 * X - 1

lemma gMonic : g.Monic := by unfold g; monicity!
lemma gDeg : g.natDegree = 4 := by unfold g; compute_degree!

lemma gIrred : Irreducible g := by
  let p : ℤ[X] := X ^ 4 + 4 * X ^ 3 - 2 * X ^ 2 - 6 * X - 2
  have hd : p.natDegree = 4 := by unfold p; compute_degree!
  have hir : Irreducible (p.map (Int.castRingHom ℚ)) := by
    apply eisensteinTwo p (by unfold p; monicity!) (by omega)
    · rw [hd]
      intro i hi
      interval_cases i <;> norm_num [p, coeff_X_pow, coeff_X]
    · norm_num [p, coeff_X_pow, coeff_X]
  apply (MulEquiv.irreducible_iff (taylorEquiv (1 : ℚ))).mp
  have he : taylorEquiv (1 : ℚ) g = p.map (Int.castRingHom ℚ) := by
    have ht : taylorEquiv (1 : ℚ) X = X + 1 := by
      change taylor (1 : ℚ) X = X + 1
      simp [taylor_apply]
    simp [g, p, ht, map_ofNat]
    ring
  rwa [he]

noncomputable def octic : ℚ[X] :=
  X ^ 8 + 8 * X ^ 7 + 20 * X ^ 6 + 8 * X ^ 5 - 32 * X ^ 4 - 32 * X ^ 3 + 6 * X ^ 2 + 12 * X + 2

lemma octicIrred : Irreducible octic := by
  let p : ℤ[X] :=
    X ^ 8 + 8 * X ^ 7 + 20 * X ^ 6 + 8 * X ^ 5 - 32 * X ^ 4 - 32 * X ^ 3 + 6 * X ^ 2 + 12 * X + 2
  have hd : p.natDegree = 8 := by unfold p; compute_degree!
  have hir : Irreducible (p.map (Int.castRingHom ℚ)) := by
    apply eisensteinTwo p (by unfold p; monicity!) (by omega)
    · rw [hd]
      intro i hi
      interval_cases i <;> norm_num [p, coeff_X_pow, coeff_X]
    · norm_num [p, coeff_X_pow, coeff_X]
  simpa [p, octic] using hir

instance : Fact (Irreducible g) := ⟨gIrred⟩
abbrev K : Type := AdjoinRoot g
noncomputable def u : K := AdjoinRoot.root g

lemma rankK : Module.finrank ℚ K = 4 := by
  rw [(AdjoinRoot.powerBasis gMonic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, gDeg]

lemma uRel : u ^ 4 - 8 * u ^ 2 + 6 * u - 1 = 0 := by
  have h := AdjoinRoot.eval₂_root g
  unfold g at h
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one] at h
  exact h

lemma normU : Algebra.norm ℚ u = -1 := by
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis gMonic.ne_zero)
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic gMonic, AdjoinRoot.powerBasis_dim, gDeg] at h
  have hc : g.coeff 0 = -1 := by norm_num [g, coeff_X_pow, coeff_X]
  rw [hc] at h
  norm_num at h
  exact h

noncomputable def θ : K := -2 * u ^ 3 - u ^ 2 + 15 * u - 3

lemma thetaRel : θ ^ 4 - 8 * θ ^ 3 + 18 * θ ^ 2 - 10 * θ + 1 = 0 := by
  unfold θ
  linear_combination (16*u^8 + 32*u^7 - 328*u^6 - 392*u^5 + 2481*u^4 +
    724*u^3 - 6782*u^2 + 3690*u - 490) * uRel

lemma notSquare (v : K) : v ^ 2 ≠ θ := by
  intro hv
  have h := thetaRel
  rw [← hv] at h
  have he : aeval (v - 1) octic = 0 := by
    simp [octic, map_ofNat]
    linear_combination h
  have hm := minpoly.eq_of_irreducible_of_monic octicIrred he (by unfold octic; monicity!)
  have hd := minpoly.natDegree_le (A := ℚ) (v - 1)
  rw [← hm, rankK] at hd
  have : octic.natDegree = 8 := by unfold octic; compute_degree!
  omega

lemma uIntegral : IsIntegral ℤ u := by
  refine ⟨X ^ 4 - 8 * X ^ 2 + 6 * X - 1, by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one]
  exact uRel

lemma intNat (n : ℕ) : IsIntegral ℤ (n : K) := by
  simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := (n : ℤ))

lemma unitWitness : ∃ a : (𝓞 K)ˣ, Algebra.norm ℚ ((a : 𝓞 K) : K) = -1 := by
  have hi : IsIntegral ℤ (u ^ 3 - 8 * u + 6) :=
    ((uIntegral.pow 3).sub ((intNat 8).mul uIntegral)).add (intNat 6)
  have hm : u * (u ^ 3 - 8 * u + 6) = 1 := by linear_combination uRel
  exact ⟨Units.mkOfMulEqOne (⟨u, uIntegral⟩ : 𝓞 K) (⟨_, hi⟩ : 𝓞 K)
    (RingOfIntegers.ext hm), normU⟩

noncomputable def G (x : ℝ) : ℝ := x ^ 4 - 8 * x ^ 2 + 6 * x - 1

lemma realRoots : ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧
    G a = 0 ∧ G b = 0 ∧ G c = 0 ∧ G d = 0 := by
  have hc : Continuous G := by unfold G; fun_prop
  obtain ⟨a, ⟨ha, ha'⟩, ea⟩ := intermediate_value_Icc' (show (-4 : ℝ) ≤ -3 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (G (-3)) (G (-4)) by norm_num [G])
  obtain ⟨b, ⟨hb, hb'⟩, eb⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1/3 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (G 0) (G (1/3)) by norm_num [G])
  obtain ⟨c, ⟨hc0, hc'⟩, ec⟩ := intermediate_value_Icc' (show (1/2 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (G 1) (G (1/2)) by norm_num [G])
  obtain ⟨d, ⟨hd, hd'⟩, ed⟩ := intermediate_value_Icc (show (2 : ℝ) ≤ 3 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (G 2) (G 3) by norm_num [G])
  exact ⟨a, b, c, d, by linarith, by linarith, by linarith, ea, eb, ec, ed⟩

noncomputable def rho (r : ℝ) (hr : G r = 0) : K →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) r (by
    unfold g
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one]
    exact hr)

noncomputable def emb (r : ℝ) (hr : G r = 0) : K →+* ℂ :=
  Complex.ofRealHom.comp (rho r hr)

lemma embNe {x y : ℝ} {hx : G x = 0} {hy : G y = 0} (h : x < y) :
    emb x hx ≠ emb y hy := by
  intro he
  have h1 : rho x hx u = x := AdjoinRoot.lift_root _
  have h2 : rho y hy u = y := AdjoinRoot.lift_root _
  have h3 : (rho x hx u : ℂ) = rho y hy u := DFunLike.congr_fun he u
  rw [h1, h2] at h3
  exact h.ne (Complex.ofReal_injective h3)

lemma embReal (r : ℝ) (hr : G r = 0) : ComplexEmbedding.IsReal (emb r hr) := by
  rw [ComplexEmbedding.isReal_iff]
  refine RingHom.ext fun x => ?_
  rw [ComplexEmbedding.conjugate_coe_eq]
  simp [emb]

lemma realK : IsTotallyReal K := by
  classical
  obtain ⟨a,b,c,d,hab,hbc,hcd,ha,hb,hc,hd⟩ := realRoots
  let s : Finset (K →+* ℂ) := {emb a ha, emb b hb, emb c hc, emb d hd}
  have hs : s.card = 4 := by
    have h1 : emb a ha ∉ ({emb b hb, emb c hc, emb d hd} : Finset (K →+* ℂ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨embNe hab, embNe (hab.trans hbc), embNe (hab.trans (hbc.trans hcd))⟩
    have h2 : emb b hb ∉ ({emb c hc, emb d hd} : Finset (K →+* ℂ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨embNe hbc, embNe (hbc.trans hcd)⟩
    have h3 : emb c hc ∉ ({emb d hd} : Finset (K →+* ℂ)) :=
      fun he => embNe hcd (Finset.mem_singleton.mp he)
    unfold s
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hall : s = Finset.univ := Finset.eq_univ_of_card s (by rw [hs, Embeddings.card, rankK])
  have hreal (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
    have hm : φ ∈ s := hall.symm ▸ Finset.mem_univ φ
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact embReal _ _
  exact ⟨fun _ => InfinitePlace.isReal_iff.mpr (hreal _)⟩

lemma thetaPos (φ : K →+* ℝ) : 0 < φ θ := by
  have h := congrArg φ thetaRel
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero] at h
  by_contra! hn
  nlinarith [sq_nonneg (φ θ), sq_nonneg (φ θ ^ 2),
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (φ θ)) hn]

lemma existsReal : Nonempty (K →+* ℝ) := by
  obtain ⟨a, _, _, _, _, _, _, ha, _⟩ := realRoots
  exact ⟨rho a ha⟩

noncomputable def cg : K[X] := X ^ 2 + C θ

lemma cg_monic : cg.Monic := by unfold cg; monicity!

lemma cg_natDegree : cg.natDegree = 2 := by unfold cg; compute_degree!

lemma cg_irred : Irreducible cg := by
  rw [cg_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [cg_natDegree]) (by rw [cg_natDegree]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem (fun t ht => ?_)
  rw [mem_roots cg_monic.ne_zero, IsRoot.def] at ht
  have ht' : t ^ 2 + θ = 0 := by simpa [cg] using ht
  obtain ⟨φ⟩ := existsReal
  have h := congrArg φ ht'
  rw [map_add, map_pow, map_zero] at h
  nlinarith [sq_nonneg (φ t), thetaPos φ]

instance cg_fact : Fact (Irreducible cg) := ⟨cg_irred⟩

/-- 全虚二次扩张 K(√(-θ))。 -/
abbrev L : Type := AdjoinRoot cg

instance cl_finite : Module.Finite K L :=
  (AdjoinRoot.powerBasis cg_monic.ne_zero).finite

instance cl_numberField : NumberField L := NumberField.of_module_finite K L

lemma cl_finrank : Module.finrank K L = 2 := by
  rw [(AdjoinRoot.powerBasis cg_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    cg_natDegree]

lemma eps_rel : (AdjoinRoot.root cg) ^ 2
    + algebraMap K L θ = 0 := by
  have h' : eval₂ (AdjoinRoot.of cg) (AdjoinRoot.root cg)
      (X ^ 2 + C θ) = 0 := AdjoinRoot.eval₂_root cg
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at h'
  rw [AdjoinRoot.algebraMap_eq]
  exact h'

lemma cl_embedding_not_real (ψ : L →+* ℂ) : ¬ ComplexEmbedding.IsReal ψ := by
  intro hψ
  rw [ComplexEmbedding.isReal_iff] at hψ
  have hconj : ∀ x, (starRingEnd ℂ) (ψ x) = ψ x := fun x => by
    rw [← ComplexEmbedding.conjugate_coe_eq, hψ]
  have him : (ψ (AdjoinRoot.root cg)).im = 0 := Complex.conj_eq_iff_im.mp (hconj _)
  have h1 : (ψ (AdjoinRoot.root cg)) ^ 2
      + ψ (algebraMap K L θ) = 0 := by
    have h := congrArg ψ eps_rel
    rwa [map_add, map_pow, map_zero] at h
  have h2 := congrArg (ψ.comp (algebraMap K L)) thetaRel
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero,
    RingHom.comp_apply] at h2
  generalize ψ (algebraMap K L θ) = z at h1 h2
  generalize ψ (AdjoinRoot.root cg) = e at him h1
  have he' : e = (e.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hz' : z = ((-(e.re ^ 2) : ℝ) : ℂ) := by
    have hz0 : z = -e ^ 2 := by linear_combination h1
    rw [hz0]
    push_cast
    rw [← he']
  rw [hz'] at h2
  have h3 : (-(e.re ^ 2)) ^ 4 - 8 * (-(e.re ^ 2)) ^ 3 + 18 * (-(e.re ^ 2)) ^ 2
      - 10 * (-(e.re ^ 2)) + 1 = (0 : ℝ) := by exact_mod_cast h2
  nlinarith [sq_nonneg e.re, sq_nonneg (e.re ^ 2), sq_nonneg (e.re ^ 3), sq_nonneg (e.re ^ 4)]

lemma cl_totallyComplex : IsTotallyComplex L :=
  ⟨fun _ => InfinitePlace.isComplex_iff.mpr (cl_embedding_not_real _)⟩

lemma theta_integral : IsIntegral ℤ θ := by
  refine ⟨X ^ 4 - 8 * X ^ 3 + 18 * X ^ 2 - 10 * X + 1, by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one]
  exact thetaRel

lemma eps_integral : IsIntegral ℤ (AdjoinRoot.root cg : L) := by
  apply IsIntegral.of_pow (n := 2) (by norm_num)
  have h : (AdjoinRoot.root cg : L) ^ 2
      = -algebraMap K L θ := by
    linear_combination eps_rel
  rw [h]
  exact (theta_integral.algebraMap).neg

noncomputable def thetaInv : K := 10 - 18 * θ + 8 * θ ^ 2 - θ ^ 3

lemma theta_mul_inv : θ * thetaInv = 1 := by
  unfold thetaInv
  linear_combination (-1 : K) * thetaRel

noncomputable def epsInv : L :=
  -(AdjoinRoot.root cg) * algebraMap K L thetaInv

lemma eps_mul_inv : (AdjoinRoot.root cg : L) * epsInv = 1 := by
  unfold epsInv
  have h2 := congrArg (algebraMap K L) theta_mul_inv
  rw [map_mul, map_one] at h2
  linear_combination (-(algebraMap K L thetaInv)) * eps_rel + h2

lemma epsInv_integral : IsIntegral ℤ epsInv := by
  have hi : IsIntegral ℤ thetaInv :=
    (((intNat 10).sub ((intNat 18).mul theta_integral)).add
      ((intNat 8).mul (theta_integral.pow 2))).sub (theta_integral.pow 3)
  exact eps_integral.neg.mul hi.algebraMap

noncomputable def epsU : (𝓞 L)ˣ :=
  Units.mkOfMulEqOne (⟨AdjoinRoot.root cg, eps_integral⟩ : 𝓞 L)
    (⟨epsInv, epsInv_integral⟩ : 𝓞 L)
    (RingOfIntegers.ext eps_mul_inv)

lemma indexNe : (S_mo_492198_c2.muTimesUnits K L).index ≠ 1 := by
  intro hidx
  rw [Subgroup.index_eq_one] at hidx
  have hmem : epsU ∈ S_mo_492198_c2.muTimesUnits K L := by
    rw [hidx]; exact Subgroup.mem_top _
  unfold S_mo_492198_c2.muTimesUnits at hmem
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hmem
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hy
  obtain ⟨n, hn, hyn⟩ := hy
  obtain ⟨v0, rfl⟩ := MonoidHom.mem_range.mp hz
  have hc : ((v0 : 𝓞 K) : K) * (((v0⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    have h : (v0 : 𝓞 K) * ((v0⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := Units.mul_inv v0
    have h' := congrArg (algebraMap (𝓞 K) K) h
    rw [map_mul, map_one] at h'
    exact h'
  have hL : ((y : 𝓞 L) : L) * algebraMap K L ((v0 : 𝓞 K) : K)
      = AdjoinRoot.root cg := by
    have h := congrArg (fun u : (𝓞 L)ˣ => ((u : 𝓞 L) : L)) hyz
    simp at h
    exact h
  have hY : ((y : 𝓞 L) : L) ^ n = 1 := by
    have h := congrArg (fun u : (𝓞 L)ˣ => ((u : 𝓞 L) : L)) hyn
    simp at h
    exact h
  generalize ((y : 𝓞 L) : L) = Y at hL hY
  generalize ((v0 : 𝓞 K) : K) = c at hc hL
  generalize (((v0⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = d at hc
  -- Y 的平方来自全实子域。
  have hY2 : Y ^ 2 = algebraMap K L (-θ * d ^ 2) := by
    have hAc : algebraMap K L c * algebraMap K L d = 1 := by
      rw [← map_mul, hc, map_one]
    have hYe : Y = AdjoinRoot.root cg * algebraMap K L d := by
      calc Y = Y * (algebraMap K L c * algebraMap K L d) := by
            rw [hAc, mul_one]
        _ = (Y * algebraMap K L c) * algebraMap K L d := by ring
        _ = AdjoinRoot.root cg * algebraMap K L d := by rw [hL]
    rw [hYe, map_mul, map_neg, map_pow]
    linear_combination (algebraMap K L d) ^ 2 * eps_rel
  -- 用实嵌入确定这个单位根的值。
  have hw : (-θ * d ^ 2) ^ n = 1 := by
    apply (algebraMap K L).injective
    rw [map_pow, ← hY2, map_one, ← pow_mul, mul_comm, pow_mul, hY, one_pow]
  obtain ⟨φ⟩ := existsReal
  have h0 := thetaPos φ
  have hwr : (φ (-θ * d ^ 2)) ^ n = 1 := by
    rw [← map_pow, hw, map_one]
  have hrw : φ (-θ * d ^ 2)
      = -((φ θ) * (φ d) ^ 2) := by
    rw [map_mul, map_neg, map_pow]
    ring
  rw [hrw] at hwr
  have hx : (φ θ) * (φ d) ^ 2 = 1 := by
    have hnn : 0 ≤ (φ θ) * (φ d) ^ 2 := mul_nonneg h0.le (sq_nonneg _)
    have habs : |-((φ θ) * (φ d) ^ 2)| ^ n = 1 := by rw [← abs_pow, hwr, abs_one]
    rw [abs_neg, abs_of_nonneg hnn] at habs
    exact (pow_eq_one_iff_of_nonneg hnn hn.ne').mp habs
  have hθd : θ * d ^ 2 = 1 := by
    apply φ.injective
    rw [map_mul, map_pow, map_one, hx]
  have hsq : c ^ 2 = θ := by
    linear_combination (-(c ^ 2)) * hθd + θ * (c * d + 1) * hc
  exact notSquare c hsq

/-- 同一反例也否定原题的字面版本，此处不限制次数，也不要求见证是整单位。 -/
theorem sourceDisproof : ¬ (∀ (F E : Type) [Field F] [Field E] [NumberField F]
    [NumberField E] [Algebra F E], IsTotallyReal F → IsTotallyComplex E →
    Module.finrank F E = 2 → (∃ x : F, Algebra.norm ℚ x = -1) →
    (S_mo_492198_c2.muTimesUnits F E).index = 1) := by
  intro h
  exact indexNe (h K L realK cl_totallyComplex cl_finrank ⟨u, normU⟩)

end OMA.Quartic

open OMA.Quartic in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492198_c2.main) := by
  intro h
  exact indexNe (h K L realK cl_totallyComplex cl_finrank (by rw [rankK]; exact ⟨2, rfl⟩)
    unitWitness)
