import OMAStatements.S_arxiv_2401_00066_c2
import Mathlib
-- ID: arxiv-2401.00066-c2
-- UTC: 2027-01-02T10:29:00Z
-- SHA: 5285e7f1093ea155c07991113288201504bb2c34
-- Model: GPT-6

open OMA.S_arxiv_2401_00066_c2 MvPowerSeries
set_option maxHeartbeats 60000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00066_c2.main := by
  have products :
      (OMA.S_arxiv_2401_00066_c2.star 0 (T 0) = T 1 - (half * f) • T 2 ∧
        OMA.S_arxiv_2401_00066_c2.star 0 (T 1) = (q₂ * q₄ * (1 + f)) • T 0 - (half * f) • T 3 ∧
        OMA.S_arxiv_2401_00066_c2.star 0 (T 2) = (-2 * q₂ * q₄ * (1 + f)) • T 0 + (1 + f) • T 3 ∧
        OMA.S_arxiv_2401_00066_c2.star 0 (T 3) = (q₂ * q₄ * (1 + f)) • T 2 ∧
        OMA.S_arxiv_2401_00066_c2.star 1 (T 0) = (1 + f) • T 2 ∧
        OMA.S_arxiv_2401_00066_c2.star 1 (T 1) = -(half * q₂ * f) • T 0 + (1 + f) • T 3 ∧
        OMA.S_arxiv_2401_00066_c2.star 1 (T 2) = (q₂ * (1 + f)) • T 0 - (2 * (1 + f)) • T 3 ∧
        OMA.S_arxiv_2401_00066_c2.star 1 (T 3) = q₂ • T 1 - (half * q₂ * f) • T 2) := by
    have cf (b : Fin 2 →₀ ℕ) : coeff b f = if b 0 = 0 ∧ 1 ≤ b 1 then (Nat.centralBinom (b 1) : ℂ) else 0 := rfl
    have cl (b : Fin 2 →₀ ℕ) (k j i) : coeff b (lightSeries k j i) = lightInvariant k (b 0) (b 1) j i := rfl
    have cz (b : Fin 2 →₀ ℕ) : b = 0 ↔ b 0 = 0 ∧ b 1 = 0 := by
      constructor
      · rintro rfl; simp
      · rintro ⟨h,g⟩; ext i; fin_cases i <;> assumption
    have cx (b : Fin 2 →₀ ℕ) (i : Fin 2) (p : Coeffs) :
        coeff b (X i * p) = if 1 ≤ b i then coeff (b - Finsupp.single i 1) p else 0 := by
      simp [X, coeff_monomial_mul, Finsupp.single_le_iff]
    have cq : q₂ = X 0 * (1 : Coeffs) := (mul_one _).symm
    have ct : (2 : Coeffs) = C 2 := by rw [← one_add_one_eq_two, ← (one_add_one_eq_two (R := ℂ)), map_add, map_one]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals funext i; fin_cases i <;> simp [OMA.S_arxiv_2401_00066_c2.star, T, Fin.sum_univ_succ, Pi.single_apply, dualBasis]
    all_goals
        apply MvPowerSeries.ext
        intro b
        simp only [ct, half, mul_assoc, coeff_mul_C, coeff_C_mul, map_add, map_neg, map_zero,
          cl, cq, one_mul, q₄, cx, cf, coeff_one, cz, Finsupp.tsub_apply, Finsupp.single_apply]
        generalize b 0 = a, b 1 = d
        rcases a with _|_|a <;> cases d <;>
          simp +decide [Matrix.cons_val, lightInvariant, pairing, twoPointed, withOne, withPoint, Nat.centralBinom,
            Nat.succ_ne_zero, Nat.succ_sub_one, Nat.succ_le_succ_iff]
    all_goals
        rename_i n
        have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hm : 2 * ((n : ℂ) + 1) - 1 ≠ 0 := by
          rw [show 2 * ((n : ℂ) + 1) - 1 = 2 * n + 1 by ring]
          exact_mod_cast Nat.succ_ne_zero (2*n)
        have hs : (if n = 0 then (1 : ℂ) else 0) + (if 1 ≤ n then ((2*n).choose n : ℂ) else 0) =
            ((2*n).choose n : ℂ) := by cases n <;> simp
        try rw [hs]
        have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.succ_mul_centralBinom_succ n)
        simp only [Nat.centralBinom, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
        try rw [show 2 * ((n : ℂ) + 1) - 1 = 2 * n + 1 by ring] at *
        have hi := mul_inv_cancel₀ hm
        field_simp [hm, hn] <;> first | ring1 | linear_combination h | linear_combination -h | linear_combination (2 * (n : ℂ) + 1)⁻¹ * h + ((2*n).choose n : ℂ) * hi | linear_combination -(2 * (n : ℂ) + 1)⁻¹ * h - 2 * ((2*n).choose n : ℂ) * hi | (rw [mul_comm (n : ℂ) 2, div_eq_iff hm]; linear_combination h)
  have series (g : MvPowerSeries (Fin 2) ℂ)
      (hg : ∀ b, coeff b g = if b 0 = 0 then (Nat.centralBinom (b 1) : ℂ) else 0) :
      (1 - 4 * X 1) * g^2 = 1 := by
    have h0 : pderiv ℂ 0 g = 0 := by
      ext b
      simp [coeff_pderiv, hg]
    have h1 : (1 - 4 * X 1) * pderiv ℂ 1 g = 2 * g := by
      rw [sub_mul, one_mul, mul_assoc]
      have cx (b : Fin 2 →₀ ℕ) (p : MvPowerSeries (Fin 2) ℂ) :
          coeff b (X 1 * p) = if 1 ≤ b 1 then coeff (b - Finsupp.single 1 1) p else 0 := by
        simp [X, coeff_monomial_mul, Finsupp.single_le_iff]
      ext b
      rw [show (4 : MvPowerSeries (Fin 2) ℂ) = C 4 by rw [map_ofNat],
          show (2 : MvPowerSeries (Fin 2) ℂ) = C 2 by rw [map_ofNat], map_sub, coeff_C_mul, coeff_C_mul, cx]
      simp [coeff_pderiv, hg, Finsupp.tsub_apply]
      have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.succ_mul_centralBinom_succ (b 1))
      push_cast at h
      by_cases hz : b 0 = 0
      · simp [hz]
        generalize b 1 = n at *
        cases n with
        | zero => norm_num [Nat.centralBinom]
        | succ n => simp at *; linear_combination h
      · simp [hz]
    apply pderiv.ext
    · intro i
      have dh (j : Fin 2) : pderiv ℂ j 4 = 0 := by rw [← map_ofNat (C (σ := Fin 2) (R := ℂ)) 4, pderiv_C]
      fin_cases i
      · simp [Derivation.leibniz, dh, h0, pow_two]
      · simp [Derivation.leibniz, dh, pow_two]
        linear_combination 2 * g * h1
    · have hc : constantCoeff g = 1 := by rw [← coeff_zero_eq_constantCoeff, hg]; simp
      simp [hc]
  refine ⟨products, ?_⟩
  let A := OMA.S_arxiv_2401_00066_c2.star 0
  let B := OMA.S_arxiv_2401_00066_c2.star 1
  let h := half * f
  have hh : 2 * h = f := by
    unfold h half
    rw [← mul_assoc, ← map_ofNat (C (σ := Fin 2) (R := ℂ)) 2, ← map_mul]
    norm_num
  have hg := series (1+f) (by
    intro b
    have cf : coeff b f = if b 0 = 0 ∧ 1 ≤ b 1 then (Nat.centralBinom (b 1) : ℂ) else 0 := rfl
    have cz : b = 0 ↔ b 0 = 0 ∧ b 1 = 0 := by
      constructor
      · rintro rfl; simp
      · rintro ⟨a,c⟩; ext i; fin_cases i <;> assumption
    simp only [map_add, cf, coeff_one, cz]
    by_cases hz : b 0 = 0 <;> cases b 1 <;> simp [hz])
  have rel : q₄ * (1+2*h)^2 - h - h^2 = 0 := by
    rw [← hh] at hg
    unfold q₄
    apply mul_left_cancel₀ (show (4 : Coeffs) ≠ 0 by intro he; have ht := congrArg (constantCoeff (σ := Fin 2) (R := ℂ)) he; rw [map_ofNat,map_zero] at ht; norm_num at ht)
    linear_combination -hg
  have ex (D E : Module.End Coeffs Cohomology) (he : ∀ i, D (T i) = E (T i)) : D = E := by
    apply LinearMap.ext
    intro v
    have hv : v = ∑ i, v i • T i := by ext j; simp [T, Pi.single_apply, ite_mul, mul_ite]
    rw [hv, map_sum, map_sum]
    simp only [map_smul, he]
  obtain ⟨a,b,c,d,e,l,m,n⟩ := products
  have hf : half * q₂ * f = q₂ * h := by unfold h; ring
  have four (p : Fin 4 → Prop) (a : p 0) (b : p 1) (c : p 2) (d : p 3) : ∀ i, p i := by intro i; fin_cases i <;> assumption
  have laws : A * B = B * A ∧ A^2 = q₄ • (B^2) ∧ (A+A+B)*B = q₂ • (1 : Module.End Coeffs Cohomology) := by
    refine ⟨?_,?_,?_⟩ <;> apply ex <;> apply four <;>
      simp only [A,B,pow_two,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
        Module.End.one_apply, a,b,c,d,e,l,m,n,map_add,map_sub,map_smul,hf] <;>
      (try simp only [show half * f = h from rfl]) <;> (try simp only [← hh]) <;>
      funext j <;> fin_cases j <;> simp [-mul_eq_zero,T, Pi.single_apply] <;>
      first | ring1 | linear_combination -2*q₂*rel | linear_combination 2*q₂*rel |
        linear_combination -2*q₂^2*q₄*rel | linear_combination 2*rel |
        linear_combination -4*q₂*rel | linear_combination 2*q₂^2*rel
  let S := Algebra.adjoin Coeffs ({A,B} : Set (Module.End Coeffs Cohomology))
  letI : CommRing S := Algebra.adjoinCommRingOfComm Coeffs (s := {A,B}) (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl|rfl) _ (rfl|rfl)
    · rfl
    · exact laws.1
    · exact laws.1.symm
    · rfl)
  let x : S := ⟨A, Algebra.subset_adjoin (by simp)⟩
  let y : S := ⟨B, Algebra.subset_adjoin (by simp)⟩
  let F : MvPolynomial (Fin 4) Coeffs →ₐ[Coeffs] S := MvPolynomial.aeval ![x,x,x+x+y,y]
  have hk : batyrevIdeal ≤ RingHom.ker F := by
    apply Ideal.span_le.mpr
    rintro _ (⟨r,rfl⟩|rfl|h')
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [F,Fin.sum_univ_succ,ray,Matrix.cons_val]
      ring
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [F,map_sub,map_mul,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero]
      exact Subtype.ext laws.2.1
    · have h'' := Set.mem_singleton_iff.mp h'
      rw [h'', SetLike.mem_coe, RingHom.mem_ker]
      simp only [F,map_sub,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero]
      exact Subtype.ext laws.2.2
  let G := S.val.comp (Ideal.Quotient.liftₐ batyrevIdeal F (fun a ha => hk ha))
  let X' (i : Fin 4) := Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X i)
  have GX (i : Fin 4) : G (X' i) = (![x,x,x+x+y,y] i).val := by
    change (F (MvPolynomial.X i)).val = _
    simp [F]
  let P : BatyrevRing →ₗ[Coeffs] Cohomology :=
    { toFun := fun z => G z (T 0), map_add' := by intros; rw [map_add]; rfl, map_smul' := by intros; rw [map_smul]; rfl }
  have P1 : P 1 = T 0 := by change G 1 (T 0) = _; rw [map_one]; rfl
  have hu : IsUnit (1+f) := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    have hc : constantCoeff f = 0 := rfl
    simp [hc]
  have sur : Function.Surjective P := by
    have p0 : T 0 ∈ LinearMap.range P := ⟨1,P1⟩
    have p2 : T 2 ∈ LinearMap.range P := by
      obtain ⟨r,hr⟩ := hu.exists_left_inv
      refine ⟨r • X' 3, ?_⟩
      rw [map_smul]
      change r • G (X' 3) (T 0) = _
      rw [GX]
      change r • B (T 0) = _
      rw [show B (T 0) = _ from e,smul_smul,hr,one_smul]
    have p1 : T 1 ∈ LinearMap.range P := by
      rw [← sub_add_cancel (T 1) ((half*f) • T 2), ← a]
      refine Submodule.add_mem _ ⟨X' 1, ?_⟩ (Submodule.smul_mem _ _ p2)
      change G (X' 1) (T 0) = _
      rw [GX]; rfl
    have p3 : T 3 ∈ LinearMap.range P := by
      obtain ⟨r,hr⟩ := hu.exists_left_inv
      obtain ⟨w,hw⟩ := p2
      have hw' : P (X' 1 * w) = A (T 2) := by
        change G (X' 1 * w) (T 0) = _
        rw [map_mul,GX, Module.End.mul_apply]
        exact congrArg A hw
      rw [← one_smul Coeffs (T 3), ← hr, mul_smul]
      apply Submodule.smul_mem
      rw [eq_sub_of_add_eq' c.symm]
      exact Submodule.sub_mem _ ⟨_,hw'⟩ (Submodule.smul_mem _ _ p0)
    intro v
    change v ∈ LinearMap.range P
    have hv : v = ∑ i, v i • T i := by ext j; simp [T, Pi.single_apply, ite_mul, mul_ite]
    rw [hv]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    fin_cases i <;> assumption
  let u := X' 1
  let v := X' 3
  let K := algebraMap Coeffs BatyrevRing
  let π := Ideal.Quotient.mkₐ Coeffs batyrevIdeal
  have lin (r : Fin 2 → ℤ) :
      K (-(r 0 : Coeffs) + 2 * (r 1 : Coeffs)) * X' 0 + (K (r 0) * u +
      (K (-(r 1 : Coeffs)) * X' 2 + K (r 1) * v)) = 0 := by
    have H : π (∑ i, MvPolynomial.C (((∑ j, r j * ray i j : ℤ) : Coeffs)) * MvPolynomial.X i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨r,rfl⟩))
    simp [Fin.sum_univ_succ,ray,Matrix.cons_val] at H
    rw [map_ofNat π 2] at H
    norm_num at H
    simp only [map_add, map_neg, map_mul, map_intCast, map_ofNat]
    unfold u v X'
    unfold π at H
    simp only [Ideal.Quotient.mkₐ_eq_mk] at H
    linear_combination H
  have xu : X' 0 = u := by
    have H := lin ![1,0]
    simp [Matrix.cons_val] at H
    linear_combination -H
  have xv : X' 2 = u+u+v := by
    have H := lin ![0,1]
    simp [Matrix.cons_val,xu,map_ofNat] at H
    linear_combination -H
  have ru : u*u = K q₄ * v^2 := by
    have H : π (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C q₄ * MvPolynomial.X 3 ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Or.inl rfl)))
    rw [map_sub,map_mul,map_mul,map_pow,MvPolynomial.C_eq_algebraMap,AlgHom.commutes,sub_eq_zero] at H
    change X' 0 * u = K q₄ * v^2 at H
    rwa [xu] at H
  have rv : (u+u+v)*v = K q₂ := by
    have H : π (MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.C q₂) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Or.inr rfl)))
    rw [map_sub,map_mul,MvPolynomial.C_eq_algebraMap,AlgHom.commutes,sub_eq_zero] at H
    change X' 2 * v = K q₂ at H
    rwa [xv] at H
  let W : Cohomology →ₗ[Coeffs] BatyrevRing :=
    (LinearMap.proj 0).smulRight 1 + (LinearMap.proj 1).smulRight u +
    (LinearMap.proj 2).smulRight v + (LinearMap.proj 3).smulRight (u*v)
  let N := LinearMap.range W
  have w0 : 1 ∈ N := ⟨T 0, by simp [W,T,Pi.single_apply]⟩
  have w1 : u ∈ N := ⟨T 1, by simp [W,T,Pi.single_apply]⟩
  have w2 : v ∈ N := ⟨T 2, by simp [W,T,Pi.single_apply]⟩
  have w3 : u*v ∈ N := ⟨T 3, by simp [W,T,Pi.single_apply]⟩
  have sc (r : Coeffs) {z} (hz : z ∈ N) : K r * z ∈ N := by
    exact (Algebra.smul_def r z) ▸ N.smul_mem r hz
  have vv : v*v ∈ N := by
    rw [show v*v = K q₂ * 1 - (u*v+u*v) by linear_combination rv]
    exact N.sub_mem (sc _ w0) (N.add_mem w3 w3)
  have uu : u*u ∈ N := by rw [ru,pow_two]; exact sc _ vv
  have uvv : u*v*v ∈ N := by
    have unit : IsUnit (1 - 4 * q₄) := by
      apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
      simp [q₄]
    obtain ⟨r,hr⟩ := unit.exists_left_inv
    rw [← one_mul (u*v*v), ← map_one K, ← hr,map_mul,mul_assoc]
    apply sc
    rw [map_sub,map_one,map_mul,map_ofNat]
    rw [show (1-4*K q₄)*(u*v*v) = K q₂*u - (K q₄*(K q₂*v)+K q₄*(K q₂*v)) by
      linear_combination (u-2*K q₄*v)*rv - 2*v*ru]
    exact N.sub_mem (sc _ w1) (N.add_mem (sc _ (sc _ w2)) (sc _ (sc _ w2)))
  have uvu : u*v*u ∈ N := by
    rw [show u*v*u = K q₄*(K q₂*v-(u*v*v+u*v*v)) by linear_combination v*ru + K q₄*v*rv]
    exact sc _ (N.sub_mem (sc _ w2) (N.add_mem uvv uvv))
  have sw : Function.Surjective W := by
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    change π p ∈ N
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes]
      simpa [K] using sc r w0
    | add p q hp hq => rw [map_add]; exact N.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      change π p * X' i ∈ N
      obtain ⟨w,hw⟩ := hp
      rw [← hw]
      have cl (t : BatyrevRing) (ht : t ∈ N) (hut : u*t ∈ N) (hvt : v*t ∈ N)
          (huvt : u*v*t ∈ N) : W w * t ∈ N := by
        simp only [W, LinearMap.add_apply, LinearMap.smulRight_apply, add_mul, smul_mul_assoc, one_mul]
        exact N.add_mem (N.add_mem (N.add_mem (N.smul_mem _ ht) (N.smul_mem _ hut))
          (N.smul_mem _ hvt)) (N.smul_mem _ huvt)
      have cu := cl u w1 uu (by simpa only [mul_comm v u] using w3) uvu
      have cv := cl v w2 w3 vv uvv
      fin_cases i
      · change W w * X' 0 ∈ N; rw [xu]; exact cu
      · exact cu
      · change W w * X' 2 ∈ N; rw [xv,mul_add,mul_add]; exact N.add_mem (N.add_mem cu cu) cv
      · exact cv
  have inj := OrzechProperty.injective_of_surjective_endomorphism (P.comp W) (sur.comp sw)
  have ip : Function.Injective P := by
    intro r s
    obtain ⟨a,rfl⟩ := sw r
    obtain ⟨b,rfl⟩ := sw s
    exact fun eq => congrArg W (inj eq)
  refine ⟨(G.restrictScalars ℂ).comp batyrevMap, ?_, LinearEquiv.ofBijective P ⟨ip,sur⟩, P1, ?_⟩
  · intro k
    simp only [AlgHom.comp_apply,AlgHom.restrictScalars_apply,batyrevMap,MvPolynomial.aeval_X]
    fin_cases k
    · exact GX 1
    · exact GX 3
  · intro ξ z
    change G (batyrevMap ξ * z) (T 0) = G (batyrevMap ξ) (G z (T 0))
    rw [map_mul]; rfl

