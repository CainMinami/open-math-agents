import FormalConjectures.OEIS.«38552»

-- Reduction OeisA38552.isA038552_eq_largestNegFundDisc.R2 of Conjectures associated with A038552 — isA038552 eq largestNegFundDisc
-- Credit: @MonMothma1ABY
/-!
The first input is the classical reduced form correspondence at a single
squarefree radicand. The second is a local question about a finite sum of
integers. Its search interval is a sufficient bound, possibly stronger
than necessary. It is needed only when the value does not repeat among
even discriminants in that interval. Neither input assumes existence of
any maximum.

We count the signed forms, exhibit independent ramified ideal classes,
certify the small matches by computation, then apply the interval argument
at the greatest even competitor. The previous reduction R1 of this problem
is the source of the integral model and the scaling argument, adapted here.
-/

namespace OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R2

open OeisA38552 NumberField Polynomial
open scoped nonZeroDivisors

/- Count reduced forms by the leading coefficient and the absolute value of
the middle coefficient. The two signs agree at zero, and negative signs
are excluded on the reduction boundary. -/
set_option maxHeartbeats 800000 in
private theorem count_forms (D : ℕ) (hD : 0 < D) :
    Nat.card {t : ℕ × ℤ × ℕ //
      let a := t.1
      let b := t.2.1
      let c := t.2.2
      0 < a ∧ b.natAbs ≤ a ∧ a ≤ c ∧
      (b.natAbs = a ∨ a = c → 0 ≤ b) ∧ D + b.natAbs*b.natAbs = 4*a*c} =
      (fun D : ℕ =>
        ∑ a ∈ Finset.range ((D / 3).sqrt + 1), ∑ b ∈ Finset.range (a+1),
          if 4*a ∣ D + b*b ∧ 4*a*a ≤ D + b*b then
            if b = 0 ∨ b = a ∨ 4*a*a = D + b*b then 1 else 2
          else 0) D := by
  classical
  let W := fun a b : ℕ =>
    if 4*a ∣ D + b*b ∧ 4*a*a ≤ D + b*b then
      if b = 0 ∨ b = a ∨ 4*a*a = D + b*b then 1 else 2
    else 0
  let T := {t : ℕ × ℤ × ℕ //
      let a := t.1
      let b := t.2.1
      let c := t.2.2
      0 < a ∧ b.natAbs ≤ a ∧ a ≤ c ∧
      (b.natAbs = a ∨ a = c → 0 ≤ b) ∧ D + b.natAbs*b.natAbs = 4*a*c}
  let S := Σ a : Fin ((D / 3).sqrt + 1), Σ b : Fin (a.val + 1), Fin (W a.val b.val)
  let sgn := fun b j : ℕ => if j = 0 then (b : ℤ) else -(b : ℤ)
  have ab (b j : ℕ) : (sgn b j).natAbs = b := by simp [sgn, apply_ite Int.natAbs]
  have valid {a b j : ℕ} (hj : j < W a b) :
      4*a ∣ D+b*b ∧ 4*a*a ≤ D+b*b ∧ j < 2 ∧
        (b = 0 ∨ b = a ∨ 4*a*a = D+b*b → j = 0) := by
    unfold W at hj
    split_ifs at hj <;> grind
  let f : S → T := fun ⟨⟨a,_⟩, ⟨b,hb⟩, ⟨j,hj⟩⟩ =>
    ⟨⟨a, sgn b j, (D+b*b)/(4*a)⟩, by
      change b < a+1 at hb
      change j < W a b at hj
      obtain ⟨hd,hl,_,hj0⟩ := valid hj
      have ha : 0 < a := by
        by_contra! he
        have : a = 0 := by omega
        rw [this, mul_zero, zero_dvd_iff] at hd
        omega
      have he := Nat.mul_div_cancel' hd
      dsimp only
      rw [ab]
      refine ⟨ha, by omega, (Nat.le_div_iff_mul_le (by positivity : 0 < 4*a)).mpr
        (by rwa [Nat.mul_comm]), ?_, he.symm⟩
      intro h
      have hz := hj0 (by
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by exact (congrArg (fun x => 4*a*x) h).trans he)))
      simp [sgn,hz]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨j,hj⟩⟩ ⟨⟨a',ha'⟩,⟨b',hb'⟩,⟨j',hj'⟩⟩ he
      have e := congrArg Subtype.val he
      change (a, sgn b j, (D+b*b)/(4*a)) = (a', sgn b' j', (D+b'*b')/(4*a')) at e
      obtain ⟨rfl,es,_⟩ := (show a = a' ∧ sgn b j = sgn b' j' ∧
        (D+b*b)/(4*a) = (D+b'*b')/(4*a') by simpa only [Prod.mk.injEq] using e)
      have eb := congrArg Int.natAbs es
      rw [ab,ab] at eb
      subst b'
      change j < W a b at hj
      change j' < W a b at hj'
      have hv := valid hj
      have hv' := valid hj'
      have ej : j = j' := by
        by_cases hz : b = 0
        · rw [hv.2.2.2 (Or.inl hz),hv'.2.2.2 (Or.inl hz)]
        · unfold sgn at es
          split_ifs at es <;> omega
      subst j'
      rfl
    · rintro ⟨⟨a,b,c⟩,ha,hb,hc,hsg,hd⟩
      dsimp only at ha hb hc hsg hd
      have ha' : a < (D/3).sqrt+1 := by
        apply Nat.lt_succ_of_le
        rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by decide : 0 < 3)]
        nlinarith [Nat.mul_le_mul hb hb, Nat.mul_le_mul_left a hc]
      have hj : (if b < 0 then 1 else 0) < W a b.natAbs := by
        have hdv : 4*a ∣ D+b.natAbs*b.natAbs := ⟨c,hd⟩
        have hl : 4*a*a ≤ D+b.natAbs*b.natAbs := by rw [hd]; gcongr
        unfold W
        rw [if_pos (And.intro hdv hl)]
        have he : 4*a*a = D+b.natAbs*b.natAbs → a = c := by
          rw [hd]
          exact Nat.eq_of_mul_eq_mul_left (by positivity)
        by_cases hn : b < 0
        · have hno : ¬ (b.natAbs = 0 ∨ b.natAbs = a ∨ 4*a*a = D+b.natAbs*b.natAbs) := by
            rintro (h | h | h)
            · omega
            · exact hn.not_ge (hsg (Or.inl h))
            · exact hn.not_ge (hsg (Or.inr (he h)))
          rw [if_neg hno,if_pos hn]
          decide
        · rw [if_neg hn]
          split <;> decide
      refine ⟨⟨⟨a,ha'⟩, ⟨b.natAbs, Nat.lt_succ_of_le hb⟩, ⟨_,hj⟩⟩, Subtype.ext ?_⟩
      change (a, sgn b.natAbs (if b < 0 then 1 else 0), (D+b.natAbs*b.natAbs)/(4*a)) =
        (a,b,c)
      have hs : sgn b.natAbs (if b < 0 then 1 else 0) = b := by
        by_cases hn : b < 0
        · simp [sgn,hn,Int.ofNat_natAbs_of_nonpos hn.le]
        · simp [sgn,hn,Int.natAbs_of_nonneg (le_of_not_gt hn)]
      rw [hs,hd,Nat.mul_div_cancel_left _ (by positivity)]
  change Nat.card T = ∑ a ∈ Finset.range ((D/3).sqrt+1), ∑ b ∈ Finset.range (a+1), W a b
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
  simp only [S,Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range (a+1), W a b) _

private theorem two_power_dvd {ι G : Type*} [Fintype ι] [CommGroup G] [Fintype G]
    (g : ι → G) (hs : ∀ i, g i ^ 2 = 1)
    (hi : ∀ t : Finset ι, (∏ i ∈ t, g i) = 1 → ∀ i, i ∉ t) :
    2 ^ Fintype.card ι ∣ Fintype.card G := by
  classical
  let F : Multiplicative (ι → ZMod 2) →* G :=
    { toFun := fun v => ∏ i, if v.toAdd i ≠ 0 then g i else 1
      map_one' := by simp
      map_mul' := by
        intro v w
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        change (if v.toAdd i + w.toAdd i ≠ 0 then g i else 1) = _
        have tab (a b : ZMod 2) :
            (if a + b ≠ 0 then g i else 1) =
            (if a ≠ 0 then g i else 1) * (if b ≠ 0 then g i else 1) := by
          have e : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases e a with rfl | rfl <;> rcases e b with rfl | rfl <;>
            simp [show (1 : ZMod 2) + 1 = 0 by decide, ← pow_two, hs i]
        exact tab _ _ }
  have hf : Function.Injective F := by
    apply (injective_iff_map_eq_one F).mpr
    intro v hv
    change (∏ i, if v.toAdd i ≠ 0 then g i else 1) = 1 at hv
    rw [← Finset.prod_filter] at hv
    apply Multiplicative.toAdd.injective
    funext i
    by_contra h
    exact hi _ hv i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  have h := F.range.card_subgroup_dvd_card
  rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv] at h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fun,
    ZMod.card] using h

/- Integral model from the filed A038552 comparison R1. The ramification
portion there credits @desenyon (modulo-24 reduction, blob
67f64df2c5e567f2861a8d24bfefaa2028d4c7c1). -/
private theorem integral_coordinate {k : ℕ} (hk : Squarefree k) {u : ℚ} {z : ℤ}
    (h : k * (u * u) = (z : ℚ)) : ∃ t : ℤ, (t : ℚ) = u := by
  have hk0 : k ≠ 0 := hk.ne_zero
  have hdiv : Rat.divInt z (k : ℤ) = u * u := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_iff (by exact_mod_cast hk0)]
    linarith only [h]
  have hd := Rat.den_dvd z (k : ℤ)
  rw [hdiv, Rat.mul_self_den] at hd
  have hunit := hk u.den (Int.natCast_dvd_natCast.mp hd)
  exact ⟨u.num, (Rat.den_eq_one_iff _).mp (Nat.isUnit_iff.mp hunit)⟩


private theorem even_integral_coordinates {k : ℕ} (hs : Squarefree k) (hk : k % 4 ≠ 3)
    (liftSq : ∀ {u : ℚ} {w : ℤ}, k * (u * u) = (w : ℚ) → ∃ v : ℤ, (v : ℚ) = u)
    (z : QuadraticAlgebra ℚ (-(k : ℚ)) 0) (hz : IsIntegral ℤ z) :
    ∃ a b : ℤ, (a : ℚ) = z.re ∧ (b : ℚ) = z.im := by
  let B := QuadraticAlgebra ℚ (-(k : ℚ)) 0
  have hstar : IsIntegral ℤ (star z) := hz.map (starRingEnd B).toIntAlgHom
  have intVal {q : ℚ} (hq : IsIntegral ℤ (algebraMap ℚ B q)) : ∃ t : ℤ, (t : ℚ) = q :=
    IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ B)).mp hq)
  obtain ⟨t, ht⟩ := intVal (QuadraticAlgebra.algebraMap_trace_eq_add_star z ▸ hz.add hstar)
  obtain ⟨m, hm⟩ := intVal (QuadraticAlgebra.algebraMap_norm_eq_mul_star z ▸ hz.mul hstar)
  simp only [QuadraticAlgebra.trace_def, zero_mul, add_zero] at ht
  rw [QuadraticAlgebra.norm_def] at hm
  obtain ⟨v, hv⟩ := liftSq (u := 2 * z.im) (w := 4*m - t^2) (by
    push_cast
    rw [hm, ht]
    ring)
  have hd : t ^ 2 + (k : ℤ) * v ^ 2 = 4 * m := by
    have h : (t : ℚ)^2 + (k : ℚ)*(v : ℚ)^2 = 4*(m : ℚ) := by
      rw [ht, hm, hv]
      ring
    exact_mod_cast h
  have hnot4 : ¬4 ∣ k := by
    intro h
    have := hs 2 h
    norm_num at this
  have sqMod (v : ℤ) : v ^ 2 % 4 = v % 2 := by
    obtain ⟨j, hj⟩ | h := Int.even_or_odd v
    · subst v
      rw [show (j+j)^2 = 4*j^2 by ring, Int.mul_emod_right, show j+j=2*j by ring,
        Int.mul_emod_right]
    · rw [Int.sq_mod_four_eq_one_of_odd h, Int.odd_iff.mp h]
  have hres : ((t % 2) + ((k : ℤ) % 4) * (v % 2)) % 4 = 0 := by
    calc
      _ = (t ^ 2 + (k : ℤ)*v^2) % 4 := by
        rw [Int.add_emod (t^2), Int.mul_emod (k : ℤ), ← sqMod v, ← sqMod t]
        omega
      _ = 0 := by rw [hd, Int.mul_emod_right]
  have hv2 : v % 2 = 0 := by
    have hk0 : k % 4 ≠ 0 := fun h => hnot4 (Nat.dvd_of_mod_eq_zero h)
    have htCases := Int.emod_two_eq_zero_or_one t
    have hvCases := Int.emod_two_eq_zero_or_one v
    have hkCases : (k : ℤ) % 4 = 1 ∨ (k : ℤ) % 4 = 2 := by omega
    rcases hkCases with h | h <;> rw [h] at hres <;> omega
  have ht2 : t % 2 = 0 := by rw [hv2, mul_zero, add_zero] at hres; omega
  obtain ⟨a, ha⟩ := (Int.dvd_iff_emod_eq_zero.mpr ht2 : (2 : ℤ) ∣ t)
  obtain ⟨b, hb⟩ := (Int.dvd_iff_emod_eq_zero.mpr hv2 : (2 : ℤ) ∣ v)
  have haQ : (t : ℚ) = 2 * (a : ℚ) := by exact_mod_cast ha
  have hbQ : (v : ℚ) = 2 * (b : ℚ) := by exact_mod_cast hb
  exact ⟨a,b, by linarith, by linarith⟩

private theorem integral_order_model {k : ℕ} {a b : ℤ} {aq bq : ℚ}
    (ha : (a : ℚ) = aq) (hb : (b : ℚ) = bq)
    [Fact (Irreducible (X ^ 2 + C (k : ℚ)))]
    [Fact (∀ r : ℚ, r ^ 2 ≠ aq + bq * r)]
    (root : QuadraticAlgebra ℚ aq bq)
    (heval : (X ^ 2 + C (k : ℚ)).eval₂ (algebraMap ℚ _) root = 0)
    (coords : ∀ z : QuadraticAlgebra ℚ aq bq, IsIntegral ℤ z →
      ∃ x y : ℤ, (x : ℚ) = z.re ∧ (y : ℚ) = z.im) :
    Nonempty (𝓞 (AdjoinRoot (X ^ 2 + C (k : ℚ))) ≃ₐ[ℤ] QuadraticAlgebra ℤ a b) := by
  let A := QuadraticAlgebra ℤ a b
  let B := QuadraticAlgebra ℚ aq bq
  let F := AdjoinRoot (X ^ 2 + C (k : ℚ))
  let f : F →ₐ[ℚ] B := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ B) root heval
  have dim : Module.finrank ℚ F = Module.finrank ℚ B := by
    have hf : X ^ 2 + C (k : ℚ) ≠ 0 := (Fact.out : Irreducible _).ne_zero
    exact ((AdjoinRoot.powerBasis hf).finrank.trans (AdjoinRoot.powerBasis_dim hf)).trans
      (natDegree_X_pow_add_C.trans (QuadraticAlgebra.finrank_eq_two _ _).symm)
  let e := AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) dim).mp f.injective⟩
  let castCoeffs : A →+* B :=
    { toFun := fun w => ⟨(w.re : ℚ), (w.im : ℚ)⟩
      map_zero' := by apply QuadraticAlgebra.ext <;> exact Int.cast_zero
      map_one' := QuadraticAlgebra.ext Int.cast_one Int.cast_zero
      map_add' := by intro u v; apply QuadraticAlgebra.ext <;> simp [A, B]
      map_mul' := by intro u v; apply QuadraticAlgebra.ext <;> simp [A, B, ha, hb] }
  let inc := castCoeffs.toIntAlgHom
  have inc_re (w : A) : (inc w).re = (w.re : ℚ) := rfl
  have inc_im (w : A) : (inc w).im = (w.im : ℚ) := rfl
  let j : A →ₐ[ℤ] 𝓞 B := inc.codRestrict (integralClosure ℤ B)
    (fun a => (Algebra.IsIntegral.isIntegral (R := ℤ) a).map inc)
  have jbij : Function.Bijective j := by
    constructor
    · intro x y h
      have hh : inc x = inc y := congrArg Subtype.val h
      ext
      · exact_mod_cast (by simpa only [inc_re] using congrArg QuadraticAlgebra.re hh : (x.re : ℚ) = y.re)
      · exact_mod_cast (by simpa only [inc_im] using congrArg QuadraticAlgebra.im hh : (x.im : ℚ) = y.im)
    · intro z
      obtain ⟨a, b, ha, hb⟩ := coords z z.property
      refine ⟨⟨a,b⟩, Subtype.ext ?_⟩
      change inc ⟨a,b⟩ = z.val
      exact QuadraticAlgebra.ext (by simpa only [inc_re] using ha) (by simpa only [inc_im] using hb)
  exact ⟨(RingOfIntegers.mapRingEquiv e.toRingEquiv).toIntAlgEquiv.trans
    (AlgEquiv.ofBijective j jbij).symm⟩


private theorem even_order_model {k : ℕ} (hk : 0 < k)
    [Fact (Irreducible (X ^ 2 + C (k : ℚ)))]
    (coords : ∀ z : QuadraticAlgebra ℚ (-(k : ℚ)) 0, IsIntegral ℤ z →
      ∃ x y : ℤ, (x : ℚ) = z.re ∧ (y : ℚ) = z.im) :
    Nonempty (𝓞 (AdjoinRoot (X ^ 2 + C (k : ℚ))) ≃ₐ[ℤ] QuadraticAlgebra ℤ (-(k : ℤ)) 0) := by
  have hneg : ∀ r : ℚ, r^2 ≠ -(k : ℚ) + 0*r := by
    intro r hr
    simp only [zero_mul, add_zero] at hr
    have : (0 : ℚ) < k := by exact_mod_cast hk
    nlinarith [sq_nonneg r]
  let _ := Fact.mk hneg
  apply integral_order_model (k := k) (aq := -(k : ℚ)) (bq := 0) (by norm_cast) Int.cast_zero (root := ⟨0,1⟩)
  · rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, pow_two]
    apply QuadraticAlgebra.ext
    · change 0 * 0 + -(k : ℚ) * 1 * 1 + k = 0
      ring
    · change (0 : ℚ)*1 + 1*0 + ((0 : ℤ) : ℚ)*1*1 + 0 = 0
      norm_num
  · exact coords
/- The kernel construction adapts the ramification lemma of the filed R1,
originally from @desenyon. Keep the ideal itself for use in products. -/
private theorem ramified_class {K : Type*} [Field K] [NumberField K]
    {p : ℕ} {a b : ℤ} (hp : p.Prime)
    (r : ZMod p) (ha : (a : ZMod p) = -r^2) (hb : (b : ZMod p) = 2*r)
    (e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ a b) :
    ∃ I : (Ideal (𝓞 K))⁰, (I : Ideal (𝓞 K)).absNorm = p ∧
      ClassGroup.mk0 I ^ 2 = 1 := by
  classical
  let f : 𝓞 K →+* ZMod p := (QuadraticAlgebra.lift (a := a) (b := b)
    ⟨r, by simp only [zsmul_eq_mul, mul_one, ha, hb]; ring⟩).toRingHom.comp e.toRingEquiv.toRingHom
  have fv (z : 𝓞 K) : f z = ((e z).re : ZMod p) + ((e z).im : ZMod p) * r := by
    change (e z).re • (1 : ZMod p) + (e z).im • r = _
    simp [zsmul_eq_mul]
  let I := RingHom.ker f
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(t : 𝓞 K), map_intCast f t⟩
  have normI : I.absNorm = p := (Nat.card_congr
    (RingHom.quotientKerEquivOfSurjective surj).toEquiv).trans (Nat.card_zmod p)
  let P := Ideal.span {(p : 𝓞 K)}
  have det (w : QuadraticAlgebra ℤ a b) : Algebra.norm ℤ w = w.norm :=
    QuadraticAlgebra.det_toLinearMap_eq_norm _
  have normP : P.absNorm = p^2 := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.norm_eq_of_algEquiv e, map_natCast, det,
      QuadraticAlgebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast]
  have sq_le : I ^ 2 ≤ P := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun z hz w hw => Ideal.mem_span_singleton.mpr ?_
    change f z = 0 at hz
    change f w = 0 at hw
    rw [fv, add_eq_zero_iff_eq_neg] at hz hw
    have hdiv : (algebraMap ℤ _ (p : ℤ)) ∣ (e (z * w)) := by
      rw [QuadraticAlgebra.algebraMap_dvd_iff, map_mul]
      constructor
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        simp only [QuadraticAlgebra.re_mul, Int.cast_add, Int.cast_mul, hz, hw, ha]
        ring
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        simp only [QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul, hz, hw, hb]
        ring
    obtain ⟨v, hv⟩ := hdiv
    refine ⟨e.symm v, e.injective ?_⟩
    rw [map_mul e (p : 𝓞 K), map_natCast, e.apply_symm_apply]
    exact hv
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr sq_le
  have eqP : I ^ 2 = P := by
    have hj := congrArg Ideal.absNorm hJ
    rw [map_pow, normI, map_mul, normP] at hj
    have hj1 : J.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      (by simpa using hj.symm : p^2 * J.absNorm = p^2 * 1)
    simpa [Ideal.absNorm_eq_one_iff.mp hj1] using hJ
  have prin2 : (I ^ 2).IsPrincipal := eqP ▸ inferInstanceAs P.IsPrincipal
  have hI : I ∈ (Ideal (𝓞 K))⁰ := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h
    exact hp.ne_zero (normI.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h))
  refine ⟨⟨I,hI⟩, normI, ?_⟩
  rw [← map_pow]
  exact (ClassGroup.mk0_eq_one_iff _).mpr prin2

private theorem principal_small {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (-(m : ℤ)) 0)
    {I : (Ideal (𝓞 K))⁰} (hc : ClassGroup.mk0 I = 1)
    (hs : Squarefree (I : Ideal (𝓞 K)).absNorm)
    (hl : (I : Ideal (𝓞 K)).absNorm < m) :
    (I : Ideal (𝓞 K)).absNorm = 1 := by
  obtain ⟨z, hz⟩ := ((ClassGroup.mk0_eq_one_iff I.property).mp hc).principal
  change (I : Ideal (𝓞 K)) = Ideal.span {z} at hz
  have hN : (I : Ideal (𝓞 K)).absNorm =
      (e z).re.natAbs ^ 2 + m * (e z).im.natAbs ^ 2 := by
    have det : Algebra.norm ℤ (e z) = (e z).norm :=
      QuadraticAlgebra.det_toLinearMap_eq_norm _
    rw [hz, Ideal.absNorm_span_singleton, ← Algebra.norm_eq_of_algEquiv e,
      det, QuadraticAlgebra.norm_def]
    zify
    simp only [sq_abs]
    rw [abs_of_nonneg (by nlinarith [mul_nonneg (Int.natCast_nonneg m) (sq_nonneg (e z).im)])]
    ring
  rw [hN] at hl hs ⊢
  have hy : (e z).im.natAbs = 0 := by
    by_contra hn
    have : 1 ≤ (e z).im.natAbs ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have := Nat.mul_le_mul_left m this
    omega
  simp only [hy, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, pow_two] at hs ⊢
  have ha := Nat.isUnit_iff.mp (hs _ dvd_rfl)
  rw [ha, one_mul]

set_option maxHeartbeats 800000 in
private theorem ramified_family {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (-(m : ℤ)) 0)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime ∧ (p = 2 ∨ p ∣ m))
    (hs : Squarefree (∏ p ∈ s, p)) (hl : (∏ p ∈ s, p) < m) :
    2 ^ s.card ∣ classNumber K := by
  classical
  have ex (p : ℕ) (h : p ∈ s) :
      ∃ I : (Ideal (𝓞 K))⁰, (I : Ideal (𝓞 K)).absNorm = p ∧
        ClassGroup.mk0 I ^ 2 = 1 := by
    obtain ⟨hpr, hcase⟩ := hp p h
    rcases hcase with rfl | hd
    · apply ramified_class hpr (m : ZMod 2) _ _ e
      · push_cast
        have sq : ∀ u : ZMod 2, u ^ 2 = u := by decide
        rw [sq]
      · simp [show (2 : ZMod 2) = 0 by decide]
    · apply ramified_class hpr 0 _ _ e
      · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (show (p : ℤ) ∣ -(m : ℤ) from
          dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hd))]
        simp
      · simp
  choose I hI hsq using fun i : ↥s => ex i.val i.property
  rw [← Fintype.card_coe]
  refine two_power_dvd (G := ClassGroup (𝓞 K)) (fun i => ClassGroup.mk0 (I i)) hsq ?_
  intro t ht i hi
  let J := ∏ j ∈ t, I j
  have hJ : ClassGroup.mk0 J = 1 := by simpa [J, map_prod] using ht
  have hN : (J : Ideal (𝓞 K)).absNorm = ∏ j ∈ t, j.val := by
    change Ideal.absNorm ((Ideal (𝓞 K))⁰.subtype J) = _
    unfold J
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun j _ => hI j
  have hd : (J : Ideal (𝓞 K)).absNorm ∣ ∏ p ∈ s, p := by
    rw [hN, ← s.prod_attach (fun p => p), Finset.attach_eq_univ]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have h1 := principal_small e hJ (hs.squarefree_of_dvd hd)
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd).trans_lt hl)
  apply (hp _ i.property).1.not_dvd_one
  rw [← h1, hN]
  exact Finset.dvd_prod_of_mem (fun j : ↥s => j.val) hi

private theorem ramified_basis {m : ℕ} (hs : Squarefree m) (hm : 2 < m) :
    ∃ s : Finset ℕ, s.card = (m.primeFactors.erase 2).card ∧
      (∀ p ∈ s, p.Prime ∧ (p = 2 ∨ p ∣ m)) ∧
      Squarefree (∏ p ∈ s, p) ∧ (∏ p ∈ s, p) < m := by
  classical
  have hm0 := hs.ne_zero
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  by_cases h : 2 ∈ m.primeFactors
  · refine ⟨m.primeFactors.erase 2, rfl, ?_, ?_⟩
    · intro p hp
      obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)
      exact ⟨hpp, Or.inr hpd⟩
    · have he := (m.primeFactors.prod_erase_mul (fun i => i) h).trans hprod
      exact ⟨hs.squarefree_of_dvd ⟨2, he.symm⟩, by omega⟩
  · have hne : m.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Nat.primeFactors_eq_empty]
      omega
    obtain ⟨q,hq⟩ := hne
    have hpr := (Nat.mem_primeFactors.mp hq).1
    have hq2 : 2 < q := lt_of_le_of_ne hpr.two_le (by rintro rfl; contradiction)
    let t := m.primeFactors.erase q
    have ht : 2 ∉ t := fun hh => h (Finset.mem_of_mem_erase hh)
    have htq : (∏ i ∈ t, i) * q = m :=
      (m.primeFactors.prod_erase_mul (fun i => i) hq).trans hprod
    have ht0 : 0 < ∏ i ∈ t, i := Nat.pos_of_ne_zero (by intro hz; rw [hz, zero_mul] at htq; omega)
    refine ⟨insert 2 t, ?_, ?_, ?_⟩
    · rw [Finset.erase_eq_of_notMem h, Finset.card_insert_of_notMem ht,
        show t.card = _ from Finset.card_erase_of_mem hq]
      have := Finset.card_pos.mpr (show m.primeFactors.Nonempty from ⟨_, hq⟩)
      omega
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨Nat.prime_two, Or.inl rfl⟩
      obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)
      exact ⟨hpp, Or.inr hpd⟩
    · rw [Finset.prod_insert ht]
      have hc : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun hd => h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hm0⟩))
      have sf := Nat.squarefree_mul_iff.mpr ⟨hc, Nat.prime_two.squarefree, hs⟩
      refine ⟨sf.squarefree_of_dvd (Nat.mul_dvd_mul_left 2 ⟨q,htq.symm⟩), ?_⟩
      nlinarith [Nat.mul_lt_mul_of_pos_left hq2 ht0]

/-- The number of distinct odd prime factors of the radicand bounds how
many factors of two its class number must have. -/
theorem even_disc_divisibility {m n : ℕ} (hs : Squarefree m) (hm : 2 < m)
    (hr : m % 4 ≠ 3) (hc : HasClassNumber m n) :
    2 ^ (m.primeFactors.erase 2).card ∣ n := by
  obtain ⟨hi, hclass⟩ := hc
  let _ := Fact.mk hi
  obtain ⟨e⟩ := even_order_model (Nat.pos_of_ne_zero hs.ne_zero)
    (even_integral_coordinates hs hr (integral_coordinate hs))
  obtain ⟨s, he, hp, hf, hl⟩ := ramified_basis hs hm
  rw [← hclass, ← he]
  exact ramified_family e s hp hf hl

private theorem remove_two {m : ℕ} (hs : Squarefree m) :
    m = (∏ p ∈ m.primeFactors.erase 2, p) ∨
      m = 2 * (∏ p ∈ m.primeFactors.erase 2, p) := by
  have he := Nat.prod_primeFactors_of_squarefree hs
  by_cases h : 2 ∈ m.primeFactors
  · right
    rw [mul_comm]
    exact ((m.primeFactors.prod_erase_mul (fun i => i) h).trans he).symm
  · left
    rw [Finset.erase_eq_of_notMem h, he]

theorem even_disc_prime_shape {m n : ℕ} (hs : Squarefree m) (hm : 2 < m)
    (hr : m % 4 ≠ 3) (hc : HasClassNumber m n) (hn : ¬ 4 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (m = p ∨ m = 2*p) := by
  have hd := even_disc_divisibility hs hm hr hc
  have ht := remove_two hs
  have hcard : (m.primeFactors.erase 2).card = 1 := by
    have hl : (m.primeFactors.erase 2).card ≠ 0 := by
      intro hz
      rw [Finset.card_eq_zero.mp hz, Finset.prod_empty] at ht
      omega
    by_contra h
    exact hn (dvd_trans (show 2 ^ 2 ∣ 2 ^ (m.primeFactors.erase 2).card from
      pow_dvd_pow 2 (by omega)) hd)
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hcard
  have hmem : p ∈ m.primeFactors.erase 2 := by simp [hp]
  obtain ⟨hp2,hpm⟩ := Finset.mem_erase.mp hmem
  rw [hp,Finset.prod_singleton] at ht
  exact ⟨p,(Nat.mem_primeFactors.mp hpm).1,hp2,ht⟩

/- Adapted from the scaling argument in the filed R1. No hypotheses of R1
are used. -/
private theorem class_rad_iff {k n : ℕ} (hk : k ≠ 0) :
    HasClassNumber k n ↔ classNumberOfDiscriminant (-(k : ℤ)) = n := by
  have hi := irreducible_X_sq_add_C_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk) : (0 : ℚ) < k)
  let H := fun p : ℚ[X] =>
    haveI := Classical.dec (Irreducible p)
    if hp : Irreducible p then
      haveI := Fact.mk hp
      NumberField.classNumber (AdjoinRoot p)
    else 0
  change HasClassNumber k n ↔ H (X^2 - C ((-(k : ℤ) : ℤ) : ℚ)) = n
  have eq : X ^ 2 - C ((-(k : ℤ) : ℤ) : ℚ) = X ^ 2 + C (k : ℚ) := by
    simp [sub_neg_eq_add]
  rw [eq]
  have he : (letI := Fact.mk hi
             H (X^2 + C (k : ℚ)) = classNumber (AdjoinRoot (X^2 + C (k : ℚ)))) :=
    dif_pos hi
  rw [he]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩

private theorem four_class {m n : ℕ} (hm : m ≠ 0) (h : HasClassNumber (4*m) n) :
    HasClassNumber m n := by
  obtain ⟨h₄,hn⟩ := h
  let a := (m : ℚ)
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  let quadratic := fun t : ℚ => X ^ 2 + C t
  have hi : Irreducible (quadratic a) := irreducible_X_sq_add_C_of_pos ha
  refine ⟨hi, ?_⟩
  have hj : Irreducible (quadratic (4 * a)) := irreducible_X_sq_add_C_of_pos (by positivity)
  let _ := Fact.mk hi
  let _ := Fact.mk hj
  let Q := fun b : ℚ => ∃ h : Irreducible (quadratic b),
    letI := Fact.mk h
    classNumber (AdjoinRoot (quadratic b)) = n
  have hd : Q ((4*m : ℕ) : ℚ) := ⟨h₄, hn⟩
  rw [Nat.cast_mul, Nat.cast_ofNat] at hd
  obtain ⟨_,hn'⟩ := hd
  have quadratic_degree (b : ℚ) : (quadratic b).natDegree = 2 := by simp [quadratic]
  have he : Nonempty (AdjoinRoot (quadratic (4*a)) ≃ₐ[ℚ] AdjoinRoot (quadratic a)) := by
    let old := AdjoinRoot.root (quadratic a)
    have hold := AdjoinRoot.eval₂_root (quadratic a)
    change (X ^ 2 + C a).eval₂ (AdjoinRoot.of (quadratic a)) old = 0 at hold
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at hold
    have hnew : (quadratic (4 * a)).eval₂ (Algebra.ofId ℚ (AdjoinRoot (quadratic a))) (2 * old) = 0 := by
      change (X ^ 2 + C (4 * a)).eval₂ (AdjoinRoot.of (quadratic a)) (2 * old) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        map_mul]
      norm_num
      linear_combination 4 * hold
    let hom := AdjoinRoot.liftAlgHom (quadratic (4 * a)) (Algebra.ofId ℚ _) (2 * old) hnew
    refine ⟨AlgEquiv.ofBijective hom ⟨hom.injective, ?_⟩⟩
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := hom.toLinearMap) ?_).mp hom.injective
    change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {quadratic (4 * a)}) =
      Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {quadratic a})
    rw [finrank_quotient_span_eq_natDegree, finrank_quotient_span_eq_natDegree,
      quadratic_degree, quadratic_degree]
  obtain ⟨e⟩ := he
  exact (Fintype.card_congr (ClassGroup.mulEquiv
    (RingOfIntegers.mapRingEquiv e.toRingEquiv.symm)).toEquiv).trans hn'

private theorem rad_le {n k m : ℕ} (h : IsA038552 n k) (hs : Squarefree m)
    (hc : HasClassNumber m n) : m ≤ k := by
  rcases le_total m k with hmk | hkm
  · exact hmk
  · exact h.2 ⟨hs, hc⟩ hkm

private theorem dominance {n k : ℕ} (h : IsA038552 n k)
    (jump : ∀ m : ℕ, Squarefree m → HasClassNumber m n → m % 4 ≠ 3 →
      ∃ u : ℕ, Squarefree u ∧ HasClassNumber u n ∧ 4 * m ≤ u) :
    k % 4 = 3 ∧ ∀ m : ℕ, Squarefree m → HasClassNumber m n → m % 4 ≠ 3 → 4 * m ≤ k := by
  have ub : ∀ m : ℕ, Squarefree m → HasClassNumber m n → m % 4 ≠ 3 → 4 * m ≤ k := by
    intro m hs hc hm
    obtain ⟨u, hu, hv, he⟩ := jump m hs hc hm
    exact he.trans (rad_le h hu hv)
  refine ⟨?_, ub⟩
  by_contra hc
  have hle := ub k h.1.1 h.1.2 hc
  have hne := h.1.1.ne_zero
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
private theorem small_witness :
    let R : ℕ → ℕ := fun D : ℕ =>
      ∑ a ∈ Finset.range ((D / 3).sqrt + 1), ∑ b ∈ Finset.range (a+1),
        if 4*a ∣ D + b*b ∧ 4*a*a ≤ D + b*b then
          if b = 0 ∨ b = a ∨ 4*a*a = D + b*b then 1 else 2
        else 0
    ∀ m : ℕ, m ≤ 256 → Squarefree m → m % 4 ≠ 3 →
      ∃ d : ℕ, Squarefree d ∧ d % 4 = 3 ∧ 4 * m < d ∧ R d = R (4*m) := by
  intro R
  have tab : ∀ i : Fin 257, Squarefree i.val → i.val % 4 ≠ 3 →
      (i.val ≤ 2 ∧ R (4*i.val) = 1) ∨
      (i.val ≤ 58 ∧ R (4*i.val) = 2) ∨
      (i.val ≤ 253 ∧ R (4*i.val) = 4) ∨
      (i.val ≤ 214 ∧ R (4*i.val) = 6) ∨
      (i.val ≤ 238 ∧ R (4*i.val) = 8) ∨
      (i.val ≤ 229 ∧ R (4*i.val) = 10) ∨
      (i.val ≤ 249 ∧ R (4*i.val) = 12) ∨
      (i.val ≤ 173 ∧ R (4*i.val) = 14) ∨
      (i.val ≤ 254 ∧ R (4*i.val) = 16) ∨
      (i.val ≤ 230 ∧ R (4*i.val) = 20) := by
    unfold R
    decide +kernel
  intro m hm hs hr
  have ht := tab ⟨m,by omega⟩ hs hr
  simp only at ht
  rcases ht with ⟨hb,he⟩ | ⟨hb,he⟩ | ⟨hb,he⟩ | ⟨hb,he⟩ | ⟨hb,he⟩ | ⟨hb,he⟩ | ⟨hb,he⟩ | ⟨hb,he⟩ | ⟨hb,he⟩ | ⟨hb,he⟩
  · refine ⟨11, by decide +kernel, by decide, by omega, ?_⟩
    rw [he]
    unfold R
    decide +kernel
  · refine ⟨235, by decide +kernel, by decide, by omega, ?_⟩
    rw [he]
    unfold R
    decide +kernel
  · refine ⟨1027, by decide +kernel, by decide, by omega, ?_⟩
    rw [he]
    unfold R
    decide +kernel
  · refine ⟨1059, by decide +kernel, by decide, by omega, ?_⟩
    rw [he]
    unfold R
    decide +kernel
  · refine ⟨979, by decide +kernel, by decide, by omega, ?_⟩
    rw [he]
    unfold R
    decide +kernel
  · refine ⟨923, by decide +kernel, by decide, by omega, ?_⟩
    rw [he]
    unfold R
    decide +kernel
  · refine ⟨1011, by decide +kernel, by decide, by omega, ?_⟩
    rw [he]
    unfold R
    decide +kernel
  · refine ⟨703, by decide +kernel, by decide, by omega, ?_⟩
    rw [he]
    unfold R
    decide +kernel
  · refine ⟨1023, by decide +kernel, by decide, by omega, ?_⟩
    rw [he]
    unfold R
    decide +kernel
  · refine ⟨1263, by decide +kernel, by decide, by omega, ?_⟩
    rw [he]
    unfold R
    decide +kernel

private theorem finish {n k : ℕ} (hk : IsA038552 n k)
    (jump : ∀ m : ℕ, Squarefree m → HasClassNumber m n → m % 4 ≠ 3 →
      ∃ u : ℕ, Squarefree u ∧ HasClassNumber u n ∧ 4 * m ≤ u) :
    IsLargestNegFundDiscrForClassNumber (n := n) k := by
  obtain ⟨hk3, hle⟩ := dominance hk jump
  refine ⟨⟨?_, (class_rad_iff hk.1.1.ne_zero).mp hk.1.2⟩, ?_⟩
  · rw [isFundamentalDiscr_iff]
    refine Or.inr ⟨by omega, by omega, Int.squarefree_natAbs.mp ?_⟩
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hk.1.1
  · rintro d ⟨hf, hc⟩
    rw [isFundamentalDiscr_iff] at hf
    rcases hf with ⟨z, he, hz, hs⟩ | ⟨_, _, hs⟩
    · have hab : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (by omega)
      have he' : d = 4 * z.natAbs := by omega
      have hsf := Int.squarefree_natAbs.mpr hs
      subst d
      exact hle _ hsf (four_class hsf.ne_zero ((class_rad_iff (by omega)).mpr hc)) (by omega)
    · have hsf : Squarefree d := by
        simpa only [Int.natAbs_neg, Int.natAbs_natCast] using Int.squarefree_natAbs.mpr hs
      exact rad_le hk hsf ((class_rad_iff hsf.ne_zero).mpr hc)

private theorem unique_class {m n r : ℕ} (h : HasClassNumber m n)
    (h' : HasClassNumber m r) : n = r := by
  obtain ⟨_, hn⟩ := h
  obtain ⟨_, hr⟩ := h'
  exact hn.symm.trans hr

/-- Gauss's correspondence for the maximal order. Triples below have
positive leading coefficient and discriminant -D. Both boundary equalities
select the nonnegative sign. For fundamental discriminants primitivity
is automatic. -/
def H1 : Prop :=
  ∀ m : ℕ, Squarefree m →
    let D := if m % 4 = 3 then m else 4*m
    HasClassNumber m (Nat.card {t : ℕ × ℤ × ℕ //
      let a := t.1
      let b := t.2.1
      let c := t.2.2
      0 < a ∧ b.natAbs ≤ a ∧ a ≤ c ∧
      (b.natAbs = a ∨ a = c → 0 ≤ b) ∧ D + b.natAbs*b.natAbs = 4*a*c})

/-- A finite divisor-sum question for each m. Only test a value if it has
no repeat among the even discriminants in the next interval. Seek a squarefree
odd match there. This bounded form is sufficient for the comparison. -/
def H2 : Prop :=
  let R : ℕ → ℕ := fun D : ℕ =>
    ∑ a ∈ Finset.range ((D / 3).sqrt + 1), ∑ b ∈ Finset.range (a+1),
      if 4*a ∣ D + b*b ∧ 4*a*a ≤ D + b*b then
        if b = 0 ∨ b = a ∨ 4*a*a = D + b*b then 1 else 2
      else 0
  ∀ m : ℕ, 256 < m → Squarefree m → m % 4 ≠ 3 →
    2 ^ (m.primeFactors.erase 2).card ∣ R (4*m) →
    (∀ u ∈ Finset.Ioc m (2*m), Squarefree u → u % 4 ≠ 3 → R (4*u) ≠ R (4*m)) →
    ∃ d ∈ Finset.Ioc (4*m) (8*m), Squarefree d ∧ d % 4 = 3 ∧ R d = R (4*m)

/- Take the greatest even candidate using only the given bound on
radicands. A repeat in the finite window would contradict its maximality.
A new odd hit bounds every even candidate simultaneously. -/
theorem main : H1 → H2 → type_of% @OeisA38552.isA038552_eq_largestNegFundDisc := by
  classical
  intro hc hr
  let R : ℕ → ℕ := fun D : ℕ =>
    ∑ a ∈ Finset.range ((D / 3).sqrt + 1), ∑ b ∈ Finset.range (a+1),
      if 4*a ∣ D + b*b ∧ 4*a*a ≤ D + b*b then
        if b = 0 ∨ b = a ∨ 4*a*a = D + b*b then 1 else 2
      else 0
  have formula (m : ℕ) (hs : Squarefree m) :
      HasClassNumber m (R (if m % 4 = 3 then m else 4*m)) := by
    have h := hc m hs
    have hm := hs.ne_zero
    have hD : 0 < (if m % 4 = 3 then m else 4*m) := by split <;> omega
    dsimp only at h
    rw [count_forms _ hD] at h
    exact h
  intro n k hk
  apply finish hk
  intro m hs hn hm
  let E := (Finset.range (k+1)).filter (fun u => Squarefree u ∧ HasClassNumber u n ∧ u % 4 ≠ 3)
  have mem {u : ℕ} (hu : Squarefree u) (hv : HasClassNumber u n) (hw : u % 4 ≠ 3) :
      u ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (rad_le hk hu hv)), hu,hv,hw⟩
  have hne : E.Nonempty := ⟨m,mem hs hn hm⟩
  let M := E.max' hne
  have hmax : ∀ u ∈ E, u ≤ M := fun u hu => Finset.le_max' E u hu
  obtain ⟨hM,hcM,hM4⟩ := (Finset.mem_filter.mp (show M ∈ E from E.max'_mem hne)).2
  have hval : R (4*M) = n := by
    have h := formula M hM
    rw [if_neg hM4] at h
    exact unique_class h hcM
  have hit : ∃ d : ℕ, Squarefree d ∧ d % 4 = 3 ∧ 4*M < d ∧ R d = R (4*M) := by
    by_cases h : M ≤ 256
    · exact small_witness M h hM hM4
    have hdiv : 2 ^ (M.primeFactors.erase 2).card ∣ R (4*M) := by
      rw [hval]
      exact even_disc_divisibility hM (by omega) hM4 hcM
    have gap : ∀ u ∈ Finset.Ioc M (2*M), Squarefree u → u % 4 ≠ 3 → R (4*u) ≠ R (4*M) := by
      intro u hu huS hu4 he
      have huC := formula u huS
      rw [if_neg hu4, he, hval] at huC
      exact (Finset.mem_Ioc.mp hu).1.not_ge (hmax u (mem huS huC hu4))
    obtain ⟨d, hd, hf, hd4, he⟩ := hr M (by omega) hM hM4 hdiv gap
    exact ⟨d, hf, hd4, (Finset.mem_Ioc.mp hd).1, he⟩
  obtain ⟨d,hd,hd4,hle,he⟩ := hit
  have hdc := formula d hd
  rw [if_pos hd4, he, hval] at hdc
  have hmM := hmax m (mem hs hn hm)
  exact ⟨d,hd,hdc, by omega⟩

end OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R2
